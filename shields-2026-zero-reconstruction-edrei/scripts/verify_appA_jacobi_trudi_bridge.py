r"""Paper appendix A, eq:Schur-mu and lem:app-skew-Schur -- the Jacobi--Trudi bridge.

The Lean module EdreiRecon/SchurBridge.lean carries the Jacobi--Trudi identity of
eq:Schur-mu as a hypothesis, IsJacobiTrudi, because no proof of it is in Mathlib.
A hypothesis that is false makes everything standing on it vacuous, so the exact
statement transcribed there -- padding convention, index convention, quantifier
over the padding length -- is checked here against brute-force tableau sums.

Checks:

  (1) eq:Schur-mu, IsJacobiTrudi.  For each of the 15 shapes with h11 <= 4 (the
      family of prop:app-finite-depth at N = 5), each variable count n = 1..4 and
      each padding length p from l(lam) to l(lam)+2:
          det[h_{lam_i - i + j}]_{i,j=0}^{p-1}  =  sum over SSYT of shape lam
      with entries < n of the monomial product.  Padding invariance is part of
      the statement, since IsJacobiTrudi quantifies over p.
  (2) The two instances proved in Lean, as a regression: one row (any n), and one
      variable (any shape).  In one variable a shape with two rows must give 0.
  (3) The index dictionary proved in Lean.  For random integer sequences d:
      jacobiTrudi_eq_toeplitzMinorOn -- det[d_{lam_i-i+j}] is the minor of
      [d_{i-j}] on rows lam_i + (p-1-i) and columns 0..p-1; and
      toeplitzMinorOn_eq_skewJacobiTrudi -- an arbitrary minor is the skew
      Jacobi--Trudi determinant of the two shapes read backwards and shifted.
  (4) prop:app-no-finite step (i), the shape side.  A shape with at most M rows
      satisfies lam_{M+1} <= M, so it sits inside the (M,M) hook; the (M+1)x(M+1)
      square is the smallest shape that does not.
  (5) The rectangle hypothesis RectanglesPosUpTo of EdreiRecon/CayleyHook.lean,
      which is what step (i) reduces to once the graded rectangle criterion
      jacobiTrudi_pos_of_rectangles_upTo is applied.  At the integral point a = M
      the reconstructed sequence has R_{r,k} > 0 exactly when r <= M or k <= M, so
      the bound N = M in the graded criterion is available and is sharp.  Also that
      the recursion (n+2) dhat_{n+2} = dhat_{n+1} + n s dhat_n reproduces the
      sequence, which is what cayleyHatOf_pos runs on.
"""
import itertools
import random

import sympy as sp

FAIL = []


def check(name, ok):
    if not ok:
        FAIL.append(name)
    print(("  ok   " if ok else "  FAIL ") + name)


# ---------------------------------------------------------------- shapes

def shapes_with_hook_at_most(h):
    """Partitions lam with lam_1 + l(lam) - 1 <= h, as tuples."""
    out = []
    for ell in range(1, h + 1):
        width = h - ell + 1
        for parts in itertools.product(range(1, width + 1), repeat=ell):
            if all(parts[i] >= parts[i + 1] for i in range(ell - 1)):
                out.append(tuple(parts))
    return sorted(set(out))


SHAPES = shapes_with_hook_at_most(4)


# ---------------------------------------------------------- tableau side

def ssyt(lam, n):
    """All semistandard fillings of shape lam with entries in {0,...,n-1}."""
    cells = [(i, j) for i, row in enumerate(lam) for j in range(row)]
    for values in itertools.product(range(n), repeat=len(cells)):
        T = dict(zip(cells, values))
        good = True
        for (i, j) in cells:
            if (i, j + 1) in T and T[(i, j)] > T[(i, j + 1)]:
                good = False
                break
            if (i + 1, j) in T and T[(i, j)] >= T[(i + 1, j)]:
                good = False
                break
        if good:
            yield T


def schur_tableau(lam, n, x):
    total = sp.Integer(0)
    for T in ssyt(lam, n):
        term = sp.Integer(1)
        for c in T:
            term *= x[T[c]]
        total += term
    return sp.expand(total)


def homog(m, n, x):
    """h_m(x_0,...,x_{n-1}), zero for m < 0, one at m = 0."""
    if m < 0:
        return sp.Integer(0)
    if m == 0:
        return sp.Integer(1)
    return schur_tableau((m,), n, x)


def jacobi_trudi(lam, p, n, x):
    padded = list(lam) + [0] * (p - len(lam))
    M = sp.Matrix(p, p, lambda i, j: homog(padded[i] - i + j, n, x))
    return sp.expand(M.det())


# ------------------------------------------------- (1) the bridge itself

print("(1) eq:Schur-mu / IsJacobiTrudi on the 15 shapes with h11 <= 4")
NVARS = 4
X = sp.symbols(f'x0:{NVARS}')
assert len(SHAPES) == 15, len(SHAPES)

for lam in SHAPES:
    ok = True
    for n in range(1, NVARS + 1):
        lhs = schur_tableau(lam, n, X)
        for p in range(len(lam), len(lam) + 3):
            rhs = jacobi_trudi(lam, p, n, X)
            if sp.expand(lhs - rhs) != 0:
                ok = False
    check(f"lam = {lam}, n = 1..{NVARS}, padding l(lam)..l(lam)+2", ok)


# ------------------------------------- (2) the two instances proved in Lean

print("(2) the instances proved in Lean")

ok = True
for m in range(5):
    for n in range(1, NVARS + 1):
        if sp.expand(jacobi_trudi((m,) if m else (), 1, n, X)
                     - homog(m, n, X)) != 0:
            ok = False
check("jacobiTrudi_one_row: the 1x1 determinant is h_m", ok)

ok = True
for lam in SHAPES:
    lhs = schur_tableau(lam, 1, X)
    expected = X[0] ** sum(lam) if len(lam) == 1 else sp.Integer(0)
    if sp.expand(lhs - expected) != 0:
        ok = False
    for p in range(len(lam), len(lam) + 3):
        if sp.expand(jacobi_trudi(lam, p, 1, X) - expected) != 0:
            ok = False
check("isJacobiTrudi_one_variable: both verdicts, all 15 shapes", ok)


# --------------------------------------------- (3) the index dictionary

print("(3) the index dictionary of SchurBridge.lean")

random.seed(20260803)


def seq(lo=-6, hi=6):
    """A sequence d : Z -> Z, supported on a window, as a dict-backed function."""
    table = {k: random.randint(-5, 5) for k in range(lo, hi + 1)}
    return lambda k: table.get(k, 0)


def toeplitz_minor_on(d, rows, cols):
    p = len(rows)
    return sp.Matrix(p, p, lambda s, t: d(rows[s] - cols[t])).det()


def skew_jacobi_trudi(d, lam, nu):
    p = len(lam)
    return sp.Matrix(p, p, lambda i, j: d(lam[i] - nu[j] - i + j)).det()


ok = True
for _ in range(200):
    d = seq()
    p = random.randint(1, 4)
    lam = sorted((random.randint(0, 5) for _ in range(p)), reverse=True)
    rows = [lam[p - 1 - k] + k for k in range(p)]
    cols = list(range(p))
    lhs = sp.Matrix(p, p, lambda i, j: d(lam[i] - i + j)).det()
    if lhs != toeplitz_minor_on(d, rows, cols):
        ok = False
    if rows != sorted(set(rows)):
        ok = False
check("jacobiTrudi_eq_toeplitzMinorOn: rows lam_i + (p-1-i), initial columns", ok)

ok = True
for _ in range(200):
    d = seq()
    p = random.randint(1, 4)
    rows = sorted(random.sample(range(0, 9), p))
    cols = sorted(random.sample(range(0, 9), p))
    lam = [rows[p - 1 - i] - (p - 1 - i) for i in range(p)]
    nu = [cols[p - 1 - j] - (p - 1 - j) for j in range(p)]
    if toeplitz_minor_on(d, rows, cols) != skew_jacobi_trudi(d, lam, nu):
        ok = False
    if any(lam[i] < lam[i + 1] for i in range(p - 1)):
        ok = False
    if any(nu[j] < nu[j + 1] for j in range(p - 1)):
        ok = False
check("toeplitzMinorOn_eq_skewJacobiTrudi: both shapes weakly decreasing", ok)


# ------------------------------------------ (4) the hook of prop:app-no-finite

print("(4) prop:app-no-finite step (i), shape side")


def row_len(lam, i):
    return lam[i] if i < len(lam) else 0


ok = True
for M in range(1, 6):
    for lam in SHAPES + [tuple([M + 1] * (M + 1))]:
        inside = row_len(lam, M) <= M
        if len(lam) <= M and not inside:
            ok = False
        if lam == tuple([M + 1] * (M + 1)) and inside:
            ok = False
check("colLen 0 <= M implies rowLen M = 0; the (M+1)x(M+1) square fails", ok)


# ---------------------------- (5) the rectangle hypothesis of CayleyHook.lean

print("(5) RectanglesPosUpTo at the integral point a = M")

def dhat_cayley(M, N):
    """dhat_n for D(z) = ((1 + g z)/(1 - g z))^M, g = 1/(2M), by convolution of
    the binomial coefficients of (1+gz)^M and of (1-gz)^{-M}."""
    g = sp.Rational(1, 2 * M)
    out = []
    for n in range(N + 1):
        c = sum(sp.binomial(M, j) * sp.binomial(n - j + M - 1, n - j)
                for j in range(0, min(M, n) + 1))
        out.append(sp.Rational(c) * g ** n)
    return out


def rect_minor(d, r, k):
    def e(m):
        return d[m] if 0 <= m < len(d) else sp.Integer(0)
    return sp.Matrix(r, r, lambda a, b: e(k + b - a)).det(method='berkowitz')


NMAX = 16
ok_sharp = True
ok_rec = True
for M in range(1, 6):
    d = dhat_cayley(M, NMAX)
    # the recursion cayleyHatOf obeys, at s = 1/(4 M^2)
    s_par = sp.Rational(1, 4 * M ** 2)
    for n in range(0, NMAX - 1):
        if (n + 2) * d[n + 2] - (d[n + 1] + n * s_par * d[n]) != 0:
            ok_rec = False
    for r in range(1, M + 3):
        for k in range(1, 7):
            if k + r - 1 > NMAX:
                continue
            v = rect_minor(d, r, k)
            inside = (r <= M) or (k <= M)
            if inside and not v > 0:
                ok_sharp = False
            if (not inside) and v != 0:
                ok_sharp = False
check("dhat obeys (n+2)d_{n+2} = d_{n+1} + n s d_n at s = 1/(4M^2)", ok_rec)
check("R_{r,k} > 0 iff r <= M or k <= M, so N = M is available and sharp", ok_sharp)


print()
if FAIL:
    print("FAILURES: " + ", ".join(FAIL))
    raise SystemExit(1)
print("ALL PASS")
