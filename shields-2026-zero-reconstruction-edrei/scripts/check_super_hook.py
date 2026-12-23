#!/usr/bin/env python3
"""The two-alphabet identification and the hook law it delivers.

`check_skew_hook.py` reduced the oscillation claim of thm:transfer to positivity
of the k+2 staircase tests ((k+1)^j, k^{s-j}), j <= k+1, and recorded that on the
stratum k = a < b with s > b the dominating rectangle ((k+1)^s) vanishes, so only
the hook law decides.  The hook law is a statement about the *supersymmetric*
Schur function, and applying it to a Schoenberg-Edrei symbol needs one bridge:
that the symbol's coefficients

    d_m = [t^m] prod_{i<a}(1 + alpha_i t) / prod_{j<b}(1 - beta_j t)

are the two-alphabet complete homogeneous polynomials

    h_m(rho) = sum_{p+q=m} h_p(beta_0..beta_{b-1}) e_q(alpha_0..alpha_{a-1}),

where h_p is a sum over one-row and e_q over one-column semistandard tableaux.
This script checks that bridge, the hook law it delivers, and the exact scope on
which the staircase family is positive.

Conventions.  jacobiTrudi(d, lam) = det[d_{lam_i - i + j}]_{i,j<p} is the straight
test at shape lam, rows and columns from 0, with d_m = 0 for m < 0.  b counts the
denominator (even) parameters and a the numerator (odd) ones; R = max(a, b).
windowShape(s, k, j) = ((k+1)^j, k^{s-j}) is the staircase.

Sections.

  1.  The two factors.  h_p as the coefficient of prod (1 - beta_j t)^{-1} and
      e_q as the coefficient of prod (1 + alpha_i t), each against its tableau
      sum, and the peel recursions the Lean proof runs on.

  2.  The product.  sum_{p+q=m} h_p e_q against the rational symbol's own
      coefficient, exactly over the rationals.

  3.  The hook law.  jacobiTrudi(d, lam) > 0 exactly when lam_{b+1} <= a, swept
      over every partition inside a box for small (a, b).  The two failure
      directions are separated: a shape with a long row past b gives exactly 0,
      never a negative value.

  4.  The staircases.  Positivity of windowShape(s, k, j) for j <= k+1 under
      k <= a and the three-way scope condition, and the sharpness of each clause.

  5.  The theorem's scope.  k <= a and (k < R or s <= b) covers the whole family,
      the residual stratum k = a < b with s > b included, where the rectangle
      route Delta_{s,k+1} vanishes.  Both hypotheses are shown load-bearing.

  6.  The single-column fragment of Littlewood-Richardson.  Over a *generic*
      coefficient sequence -- d_1, ..., d_8 as free symbols -- a skew test is
      expanded in the basis of straight tests, which is what "reduces to the
      straight tests" has to mean.  At a single-column inner shape every
      coefficient is the vertical-strip indicator, so the expansion is a sum of
      straight tests and needs nothing but their nonnegativity; the trimming
      identity for an empty last row is checked there too.  Past a single column
      the coefficients stay nonnegative integers but exceed 1, which is exactly
      why no Pieri rule reaches the general case.
"""

from fractions import Fraction
from itertools import combinations

import sympy as sp

FAIL = []


def check(name, cond, detail=""):
    if not cond:
        FAIL.append(f"{name}: {detail}")
        print(f"  FAIL {name} {detail}")
    return cond


# ---------------------------------------------------------------------------
# Exact rational arithmetic on coefficient sequences.
# ---------------------------------------------------------------------------


def poly_mul(u, v, N):
    """Coefficients of u*v truncated at degree N."""
    w = [Fraction(0)] * (N + 1)
    for i, ui in enumerate(u):
        if i > N or ui == 0:
            continue
        for j, vj in enumerate(v):
            if i + j > N:
                break
            w[i + j] += ui * vj
    return w


def root_seq(x, N):
    """Coefficients of 1 + x t."""
    c = [Fraction(0)] * (N + 1)
    c[0] = Fraction(1)
    if N >= 1:
        c[1] = Fraction(x)
    return c


def geom_seq(y, N):
    """Coefficients of 1/(1 - y t)."""
    return [Fraction(y) ** m for m in range(N + 1)]


def elem_series(alpha, a, N):
    """Coefficients of prod_{i<a} (1 + alpha_i t)."""
    c = [Fraction(0)] * (N + 1)
    c[0] = Fraction(1)
    for i in range(a):
        c = poly_mul(c, root_seq(alpha[i], N), N)
    return c


def hom_series(beta, b, N):
    """Coefficients of prod_{j<b} (1 - beta_j t)^{-1}."""
    c = [Fraction(0)] * (N + 1)
    c[0] = Fraction(1)
    for j in range(b):
        c = poly_mul(c, geom_seq(beta[j], N), N)
    return c


def edrei_series(beta, alpha, b, a, N):
    """Coefficients of prod (1 + alpha_i t) / prod (1 - beta_j t)."""
    return poly_mul(elem_series(alpha, a, N), hom_series(beta, b, N), N)


def complete_hom(beta, b, p):
    """h_p(beta_0..beta_{b-1}) as a sum over one-row tableaux, i.e. over the
    exponent vectors of total degree p in b letters."""
    if b == 0:
        return Fraction(1) if p == 0 else Fraction(0)
    total = Fraction(0)
    for e in _compositions(p, b):
        term = Fraction(1)
        for i in range(b):
            term *= Fraction(beta[i]) ** e[i]
        total += term
    return total


def _compositions(n, k):
    """All k-tuples of nonnegative integers summing to n."""
    if k == 0:
        if n == 0:
            yield ()
        return
    for first in range(n + 1):
        for rest in _compositions(n - first, k - 1):
            yield (first,) + rest


def elem_hom(alpha, a, q):
    """e_q(alpha_0..alpha_{a-1}) as a sum over one-column tableaux, i.e. over the
    q-subsets of the a letters."""
    if q > a:
        return Fraction(0)
    total = Fraction(0)
    for S in combinations(range(a), q):
        term = Fraction(1)
        for i in S:
            term *= Fraction(alpha[i])
        total += term
    return total


def super_hom(beta, alpha, b, a, m):
    """sum_{p+q=m} h_p(beta) e_q(alpha)."""
    return sum(
        (complete_hom(beta, b, p) * elem_hom(alpha, a, m - p) for p in range(m + 1)),
        Fraction(0),
    )


def jacobi_trudi(d, lam):
    """det[d_{lam_i - i + j}], with d_m = 0 for m < 0."""
    p = len(lam)
    if p == 0:
        return Fraction(1)
    rows = []
    for i in range(p):
        row = []
        for j in range(p):
            m = lam[i] - i + j
            row.append(sp.Rational(d[m]) if 0 <= m < len(d) else sp.Integer(0))
        rows.append(row)
    return sp.Matrix(rows).det()


def window_shape(s, k, j):
    return tuple((k + 1) if i < j else k for i in range(s))


def row_len(lam, i):
    """lam_{i+1} in the paper's one-based numbering: the length of row i."""
    return lam[i] if i < len(lam) else 0


# ---------------------------------------------------------------------------
# Section 1.  The two factors.
# ---------------------------------------------------------------------------

print("(1) the two factors: h_p and e_q as product coefficients")

BETA = [
    Fraction(1, 2),
    Fraction(1, 3),
    Fraction(2, 5),
    Fraction(1, 7),
    Fraction(3, 11),
    Fraction(2, 13),
]
ALPHA = [
    Fraction(3, 2),
    Fraction(1, 5),
    Fraction(4, 3),
    Fraction(2, 7),
    Fraction(5, 4),
    Fraction(3, 8),
]
N = 12

for b in range(5):
    hs = hom_series(BETA, b, N)
    for p in range(N + 1):
        check(
            f"h_{p} in {b} vars",
            complete_hom(BETA, b, p) == hs[p],
            f"tableau {complete_hom(BETA, b, p)} vs series {hs[p]}",
        )

for a in range(5):
    es = elem_series(ALPHA, a, N)
    for q in range(N + 1):
        check(
            f"e_{q} in {a} vars",
            elem_hom(ALPHA, a, q) == es[q],
            f"tableau {elem_hom(ALPHA, a, q)} vs series {es[q]}",
        )

# The peel recursions the Lean induction runs on.
for b in range(4):
    for p in range(8):
        lhs = complete_hom(BETA, b + 1, p)
        rhs = sum(
            (Fraction(BETA[b]) ** (p - j) * complete_hom(BETA, b, j) for j in range(p + 1)),
            Fraction(0),
        )
        check(f"completeHom_succ b={b} p={p}", lhs == rhs, f"{lhs} vs {rhs}")

for a in range(4):
    for q in range(8):
        lhs = elem_hom(ALPHA, a + 1, q + 1)
        rhs = elem_hom(ALPHA, a, q + 1) + Fraction(ALPHA[a]) * elem_hom(ALPHA, a, q)
        check(f"elemHom_succ a={a} q={q}", lhs == rhs, f"{lhs} vs {rhs}")

# The zero-variable base cases.
for p in range(4):
    check(
        f"h_{p} in 0 vars",
        complete_hom(BETA, 0, p) == (Fraction(1) if p == 0 else Fraction(0)),
        "",
    )
    check(
        f"e_{p} in 0 vars",
        elem_hom(ALPHA, 0, p) == (Fraction(1) if p == 0 else Fraction(0)),
        "",
    )

print("      h_p and e_q agree with the product coefficients, and both peels hold")

# ---------------------------------------------------------------------------
# Section 2.  The product.
# ---------------------------------------------------------------------------

print("(2) the product: superHom against the rational symbol")

for b in range(4):
    for a in range(4):
        ser = edrei_series(BETA, ALPHA, b, a, N)
        for m in range(N + 1):
            lhs = super_hom(BETA, ALPHA, b, a, m)
            check(
                f"superHom b={b} a={a} m={m}",
                lhs == ser[m],
                f"{lhs} vs {ser[m]}",
            )

print("      sum_{p+q=m} h_p e_q is the m-th coefficient of the rational symbol")

# ---------------------------------------------------------------------------
# Section 3.  The hook law.
# ---------------------------------------------------------------------------

print("(3) the hook law: 𝒮_lam > 0 iff lam_{b+1} <= a")


def partitions_in_box(rows, width):
    """All antitone tuples of length `rows` with entries in [0, width]."""
    if rows == 0:
        yield ()
        return
    for head in range(width + 1):
        for rest in partitions_in_box(rows - 1, head):
            yield (head,) + rest


HOOK_CASES = 0
for b in range(4):
    for a in range(4):
        d = edrei_series(BETA, ALPHA, b, a, 24)
        for rows in range(1, 6):
            for lam in partitions_in_box(rows, 4):
                val = jacobi_trudi(d, lam)
                predicted = row_len(lam, b) <= a
                HOOK_CASES += 1
                check(
                    f"hook b={b} a={a} lam={lam}",
                    (val > 0) == predicted,
                    f"value {val}, predicted positive={predicted}",
                )
                check(
                    f"hook nonneg b={b} a={a} lam={lam}",
                    val >= 0,
                    f"value {val}",
                )

print(f"      the criterion decides all {HOOK_CASES} tested shapes, and no test is negative")

# ---------------------------------------------------------------------------
# Section 4.  The staircases.
# ---------------------------------------------------------------------------

print("(4) the staircases: windowShape(s, k, j) under the scope condition")

STAIR_IN = 0
STAIR_OUT_ZERO = 0
for b in range(1, 5):
    for a in range(1, 5):
        d = edrei_series(BETA, ALPHA, b, a, 40)
        for s in range(1, 8):
            for k in range(1, 5):
                for j in range(0, k + 2):
                    lam = window_shape(s, k, j)
                    val = jacobi_trudi(d, lam)
                    in_scope = k <= a and (j <= b or k + 1 <= a or s <= b)
                    if in_scope:
                        STAIR_IN += 1
                        check(
                            f"staircase b={b} a={a} s={s} k={k} j={j}",
                            val > 0,
                            f"value {val}",
                        )
                    else:
                        # Outside the scope the test may vanish; it never goes
                        # negative, and the criterion says exactly when it is 0.
                        predicted = row_len(lam, b) <= a
                        check(
                            f"staircase out b={b} a={a} s={s} k={k} j={j}",
                            (val > 0) == predicted,
                            f"value {val}, predicted positive={predicted}",
                        )
                        if val == 0:
                            STAIR_OUT_ZERO += 1

check("scope is not vacuous", STAIR_IN > 0, "")
check("scope is not everything", STAIR_OUT_ZERO > 0, "")
print(
    f"      {STAIR_IN} in-scope staircases all positive; "
    f"{STAIR_OUT_ZERO} out-of-scope ones vanish"
)

# Each clause of the scope condition is load-bearing: drop it and a positive
# claim becomes false.  k <= a is the first.
d21 = edrei_series(BETA, ALPHA, 2, 1, 40)  # b = 2, a = 1
lam_k2 = window_shape(4, 2, 0)  # k = 2 > a = 1, rectangle (2^4)
check(
    "k <= a is load-bearing",
    jacobi_trudi(d21, lam_k2) == 0,
    f"value {jacobi_trudi(d21, lam_k2)}",
)

# And the three-way clause is the second: at k = a, j > b and s > b it fails.
d11 = edrei_series(BETA, ALPHA, 1, 1, 40)  # b = 1, a = 1, so R = 1 = k
lam_bad = window_shape(4, 1, 2)  # j = 2 > b = 1, s = 4 > b, k + 1 = 2 > a = 1
check(
    "the three-way clause is load-bearing",
    jacobi_trudi(d11, lam_bad) == 0,
    f"value {jacobi_trudi(d11, lam_bad)}",
)

print("      both hypotheses are sharp: dropping either admits a vanishing test")

# ---------------------------------------------------------------------------
# Section 5.  The theorem's scope.
# ---------------------------------------------------------------------------

print("(5) the theorem's scope: k <= a and (k < R or s <= b)")

COVERED = 0
RESIDUAL = 0
RESIDUAL_RECT_ZERO = 0
for b in range(1, 6):
    for a in range(1, 6):
        R = max(a, b)
        d = edrei_series(BETA, ALPHA, b, a, 48)
        for s in range(1, 8):
            for k in range(1, 5):
                if not (k <= a and (k < R or s <= b)):
                    continue
                COVERED += 1
                for j in range(0, k + 2):
                    val = jacobi_trudi(d, window_shape(s, k, j))
                    check(
                        f"covered b={b} a={a} s={s} k={k} j={j}",
                        val > 0,
                        f"value {val}",
                    )
                # The residual stratum of the rectangle route.
                if k == a and a < b and s > b:
                    RESIDUAL += 1
                    rect = jacobi_trudi(d, window_shape(s, k + 1, 0))
                    if rect == 0:
                        RESIDUAL_RECT_ZERO += 1

check("the covered set is not empty", COVERED > 0, "")
check("the residual stratum is inside the covered set", RESIDUAL > 0, "")
check(
    "the rectangle route really does vanish there",
    RESIDUAL == RESIDUAL_RECT_ZERO,
    f"{RESIDUAL_RECT_ZERO} of {RESIDUAL} vanish",
)

print(
    f"      {COVERED} strata covered, all k+2 staircases positive in each; "
    f"{RESIDUAL} of them are the residual stratum k = a < b with s > b, "
    f"where Delta_{{s,k+1}} = 0 in every case"
)

# The complementary sizes are covered too, and there the rectangle route already
# worked -- so the new scope contains the old one rather than replacing it.
OLD, NEW = 0, 0
for b in range(1, 6):
    for a in range(1, 6):
        R = max(a, b)
        for s in range(1, 8):
            for k in range(1, 5):
                old = k <= a and (k + 1 <= a or s <= b)
                new = k <= a and (k < R or s <= b)
                if old:
                    OLD += 1
                    check(f"old ⊆ new b={b} a={a} s={s} k={k}", new, "")
                if new:
                    NEW += 1

check("the new scope is strictly larger", NEW > OLD, f"{NEW} vs {OLD}")
print(f"      the rectangle route covered {OLD} strata; the hook law covers {NEW}")


# ---------------------------------------------------------------------------
# Section 6.  The single-column fragment of Littlewood-Richardson.
# ---------------------------------------------------------------------------

print("(6) the single-column fragment: where Pieri reaches and where it stops")

NVARS = 8
DSYM = [sp.Integer(1)] + [sp.Symbol(f"d{i}") for i in range(1, NVARS + 1)]


def dsym(m):
    """The generic coefficient sequence: d_0 = 1, d_m free, d_m = 0 for m < 0."""
    if m < 0 or m > NVARS:
        return sp.Integer(0)
    return DSYM[m]


def jt_sym(lam):
    """det[d_{lam_i - i + j}] over the generic sequence."""
    p = len(lam)
    if p == 0:
        return sp.Integer(1)
    return sp.Matrix(p, p, lambda i, j: dsym(lam[i] - i + j)).det()


def skew_jt_sym(lam, nu):
    """det[d_{lam_i - nu_j - i + j}] over the generic sequence."""
    p = len(lam)
    assert len(nu) == p
    if p == 0:
        return sp.Integer(1)
    return sp.Matrix(p, p, lambda i, j: dsym(lam[i] - nu[j] - i + j)).det()


def partitions_of(m):
    """All partitions of m, as weakly decreasing tuples."""
    if m == 0:
        yield ()
        return

    def rec(rem, cap):
        if rem == 0:
            yield ()
            return
        for head in range(min(rem, cap), 0, -1):
            for rest in rec(rem - head, head):
                yield (head,) + rest

    yield from rec(m, m)


def expand_in_straight(expr, m):
    """Write a degree-m expression in the basis of straight tests of partitions of m."""
    basis = list(partitions_of(m))
    polys = [sp.expand(jt_sym(nu)) for nu in basis]
    monos = set()
    for q in polys + [sp.expand(expr)]:
        monos |= set(sp.Poly(q, *DSYM[1:]).monoms()) if q != 0 else set()
    monos = sorted(monos)
    A = sp.Matrix(
        [[sp.Poly(q, *DSYM[1:]).coeff_monomial(mo) if q != 0 else 0 for q in polys]
         for mo in monos]
    )
    b = sp.Matrix(
        [[sp.Poly(sp.expand(expr), *DSYM[1:]).coeff_monomial(mo)
          if sp.expand(expr) != 0 else 0] for mo in monos]
    )
    sol = A.solve_least_squares(b)
    # Verify the solution is exact, not a least-squares approximation.
    assert sp.simplify(A * sol - b) == sp.zeros(len(monos), 1), "basis expansion failed"
    return basis, [sp.nsimplify(v) for v in sol]


def vertical_strip_count(lam, nu):
    """Littlewood-Richardson at a single column: 1 if lam/nu is a vertical strip."""
    p = max(len(lam), len(nu))
    L = list(lam) + [0] * (p - len(lam))
    N = list(nu) + [0] * (p - len(nu))
    if any(N[i] > L[i] for i in range(p)):
        return 0
    return 1 if all(L[i] - N[i] <= 1 for i in range(p)) else 0


# (a) A single column: the coefficients are the vertical-strip indicators, so the
#     expansion has coefficients in {0, 1} and is a *sum of straight tests*.
COL_ROWS = 0
for lam in [(3, 2), (3, 2, 1), (2, 2, 1), (4, 1), (2, 2, 2), (3, 1, 1)]:
    for c in range(1, len(lam) + 1):
        p = len(lam)
        nu = tuple(1 if j < c else 0 for j in range(p))
        m = sum(lam) - c
        if m == 0 or m > NVARS:
            continue
        val = skew_jt_sym(list(lam), list(nu))
        basis, coeffs = expand_in_straight(val, m)
        COL_ROWS += 1
        for kap, co in zip(basis, coeffs):
            want = vertical_strip_count(lam, kap)
            check(
                f"column LR lam={lam} c={c} kappa={kap}",
                co == want,
                f"coefficient {co}, vertical-strip indicator {want}",
            )

check("the column sweep ran", COL_ROWS > 0, "")
print(
    f"      on {COL_ROWS} single-column skew shapes every coefficient is the "
    "vertical-strip indicator, so the expansion is a sum of straight tests"
)

# (b) Where it stops.  At an inner shape that is not a single column the
#     coefficients are still nonnegative -- Littlewood-Richardson -- but they are
#     no longer 0/1, so no Pieri rule can produce them.
BEYOND = []
for lam, nu in [((3, 2, 1), (1, 1, 0)), ((3, 2, 1), (2, 1, 0)), ((4, 3, 2), (2, 1, 0)),
                ((3, 3, 2), (2, 1, 0)), ((4, 2), (2, 0))]:
    m = sum(lam) - sum(nu)
    if m > NVARS:
        continue
    basis, coeffs = expand_in_straight(skew_jt_sym(list(lam), list(nu)), m)
    for kap, co in zip(basis, coeffs):
        check(
            f"LR nonneg lam={lam} nu={nu} kappa={kap}",
            co >= 0 and co == int(co),
            f"coefficient {co}",
        )
        if co >= 2:
            BEYOND.append((lam, nu, kap, int(co)))

check(
    "a coefficient past 1 occurs, so Pieri cannot reach the general case",
    len(BEYOND) > 0,
    "",
)
lam, nu, kap, co = BEYOND[0]
print(
    f"      the coefficients stay nonnegative integers, but at lam={lam}, "
    f"nu={nu} the shape kappa={kap} carries {co} -- past every Pieri rule, "
    "which is why the general case is Littlewood-Richardson"
)

# (c) The trimming identity: an empty last row drops the determinant one size.
TRIM = 0
for lam in [(3, 2, 0), (2, 0, 0), (4, 3, 0), (3, 3, 0)]:
    p = len(lam)
    for c in range(0, p):
        nu = tuple(1 if j < c else 0 for j in range(p))
        nu_small = tuple(1 if j < c else 0 for j in range(p - 1))
        lhs = sp.expand(skew_jt_sym(list(lam), list(nu)))
        rhs = sp.expand(skew_jt_sym(list(lam[: p - 1]), list(nu_small)))
        TRIM += 1
        check(f"trim lam={lam} c={c}", sp.simplify(lhs - rhs) == 0, f"{lhs} vs {rhs}")
    # And the case trimming does not reach: a column in every row.
    nu_full = tuple(1 for _ in range(p))
    check(
        f"full column vanishes lam={lam}",
        sp.expand(skew_jt_sym(list(lam), list(nu_full))) == 0,
        "",
    )

print(f"      the trimming identity holds on {TRIM} shapes, and the full column vanishes")

# ---------------------------------------------------------------------------

print()
if FAIL:
    print(f"{len(FAIL)} FAILURE(S)")
    for f in FAIL:
        print(f"  {f}")
    raise SystemExit(1)
print("All assertions passed.")
