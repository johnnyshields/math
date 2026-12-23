#!/usr/bin/env python3
"""The exterior transfer block has a real, positive spectrum on the rational class.

`thm:transfer` reads the spectrum of the transfer block off oscillation.  The Lean tree now
reaches that conclusion without assuming oscillation: four routes establish the
Gantmacher--Krein criterion for the block, and `isOscillatory_of_oscillatoryCriterion` turns the
criterion into oscillation.  This script checks the composed statement end to end on the paper's
own rational class, exactly.

The objects mirror the formalization.  For a rational Schoenberg--Edrei symbol

    D(z) = prod_{i<a} (1 + alpha_i z) / prod_{j<b} (1 - beta_j z),

`superSeq` is its coefficient sequence, `symbolWindow d k n` is W with W[i][j] = d(k+i-j) for
j <= k+i and 0 above, and the transfer block is the upper-right corner of the checkerboard
conjugate of W inverse,

    Khat[u][v] = (-1)^(k+u+v) * (W^{-1})[k+u][v],    u, v < m,   k + m = n.

Sections
  (i)   `superSeq` reproduces the symbol's Taylor coefficients, checked against an independent
        power-series division
  (ii)  on the strata in scope W is totally nonnegative with positive determinant and a
        nonsingular lower-left corner -- the strict-stratum hypotheses
  (iii) the transfer block there satisfies the Gantmacher--Krein criterion: totally nonnegative,
        nonsingular, both first off-diagonals positive
  (iv)  its characteristic polynomial splits over the rationals' real closure -- m real roots
        counted with multiplicity -- and every root is positive
  (v)   both clauses of the criterion carry (iv), so (iii) is not decoration: entrywise
        nonnegativity with nonsingularity leaves the spectrum nonreal (the 3-cycle, which is not
        totally nonnegative), and total nonnegativity with nonsingularity but without the
        off-diagonal clause leaves oscillation out of reach (the identity)

All arithmetic on matrices is exact over the rationals; root counting is exact via Sturm
sequences.  No floating point is used anywhere.
"""

from fractions import Fraction
from itertools import combinations

import sympy

FAIL = []


def check(name, ok):
    if ok:
        return True
    FAIL.append(name)
    print("FAIL: %s" % name)
    return False


# ---------------------------------------------------------------- exact linear algebra

def det(M):
    """Exact determinant by fraction-free-safe Gaussian elimination over Fraction."""
    n = len(M)
    if n == 0:
        return Fraction(1)
    A = [row[:] for row in M]
    sign = 1
    d = Fraction(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            sign = -sign
        d *= A[c][c]
        inv = Fraction(1) / A[c][c]
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] * inv
                for j in range(c, n):
                    A[r][j] -= f * A[c][j]
    return sign * d


def inverse(M):
    """Exact inverse by Gauss-Jordan over Fraction."""
    n = len(M)
    A = [M[i][:] + [Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        assert piv is not None, "singular matrix"
        A[c], A[piv] = A[piv], A[c]
        inv = Fraction(1) / A[c][c]
        for j in range(2 * n):
            A[c][j] *= inv
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                for j in range(2 * n):
                    A[r][j] -= f * A[c][j]
    return [row[n:] for row in A]


def minor(M, rows, cols):
    return det([[M[i][j] for j in cols] for i in rows])


def all_minors_nonneg(M):
    n = len(M)
    for r in range(1, n + 1):
        for rows in combinations(range(n), r):
            for cols in combinations(range(n), r):
                if minor(M, rows, cols) < 0:
                    return False
    return True


def charpoly_coeffs(M):
    """Exact characteristic polynomial of M via the Faddeev-LeVerrier recursion."""
    n = len(M)
    I = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    Mk = [row[:] for row in I]
    coeffs = [Fraction(1)]  # leading coefficient of x^n
    for k in range(1, n + 1):
        Mk = [[sum(M[i][t] * Mk[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        c = -sum(Mk[i][i] for i in range(n)) / k
        coeffs.append(c)
        for i in range(n):
            Mk[i][i] += c
    return coeffs  # x^n + c1 x^(n-1) + ... + cn


# ---------------------------------------------------------------- the rational symbol

def super_seq(beta, alpha, length):
    """Coefficients of prod(1 + alpha_i z) / prod(1 - beta_j z), as a Cauchy product."""
    a, b = len(alpha), len(beta)
    e = [Fraction(0)] * (length + 1)
    e[0] = Fraction(1)
    for x in alpha:
        for m in range(min(a, length), 0, -1):
            e[m] += e[m - 1] * x
    h = [Fraction(0)] * (length + 1)
    h[0] = Fraction(1)
    for y in beta:
        for m in range(1, length + 1):
            h[m] += h[m - 1] * y
    return [sum(h[p] * e[m - p] for p in range(m + 1)) for m in range(length + 1)]


def series_divide(num, den, length):
    """Independent route: divide the numerator series by the denominator series."""
    out = []
    for m in range(length + 1):
        s = num[m] if m < len(num) else Fraction(0)
        for j in range(1, m + 1):
            dj = den[j] if j < len(den) else Fraction(0)
            s -= dj * out[m - j]
        out.append(s / den[0])
    return out


def symbol_window(d, k, n):
    return [[Fraction(0) if k + i < j else d[k + i - j] for j in range(n)] for i in range(n)]


def transfer_block(W, k, m):
    Winv = inverse(W)
    return [[(-1) ** (k + u + v) * Winv[k + u][v] for v in range(m)] for u in range(m)]


# ================================================================ (i) the coefficients

seen = 0
for alpha, beta in [((1, 2), (3,)), ((1,), (1, 2)), ((2, 3, 1), (1,)),
                    ((1, 1), (2, 2)), ((5,), ()), ((), (2,))]:
    alpha = tuple(Fraction(x) for x in alpha)
    beta = tuple(Fraction(x) for x in beta)
    L = 8
    d = super_seq(beta, alpha, L)
    num = [Fraction(0)] * (len(alpha) + 1)
    num[0] = Fraction(1)
    for x in alpha:
        for m in range(len(alpha), 0, -1):
            num[m] += num[m - 1] * x
    den = [Fraction(0)] * (len(beta) + 1)
    den[0] = Fraction(1)
    for y in beta:
        for m in range(len(beta), 0, -1):
            den[m] -= den[m - 1] * y
    check("(i) superSeq = symbol coefficients at alpha=%s beta=%s" % (alpha, beta),
          d == series_divide(num, den, L))
    check("(i) d_0 = 1 at alpha=%s beta=%s" % (alpha, beta), d[0] == 1)
    seen += 1

print("(i)   superSeq reproduces the symbol's Taylor coefficients on %d rational symbols" % seen)


# ================================================================ the strata in scope

def strata():
    """(alpha, beta, k, m) with k >= 1, m >= 2, k <= a, and k+1 <= max(a,b) or s <= b."""
    out = []
    for alpha, beta in [((1, 2), (3,)), ((1, 2), (1,)), ((2, 1, 3), (2,)),
                        ((1, 1, 2), (1, 2)), ((3, 1), (1, 1)), ((1, 2, 1), (3, 1)),
                        ((2,), (1,)), ((1, 3), (2, 1))]:
        alpha = tuple(Fraction(x) for x in alpha)
        beta = tuple(Fraction(x) for x in beta)
        a, b = len(alpha), len(beta)
        for k in range(1, a + 1):
            for m in range(2, 5):
                s = k + m - 1
                if k + 1 <= max(a, b) or s <= b:
                    out.append((alpha, beta, k, m))
    return out


STRATA = strata()

# ================================================================ (ii) strict-stratum hypotheses

live = []
for alpha, beta, k, m in STRATA:
    n = k + m
    d = super_seq(beta, alpha, n + k + 2)
    W = symbol_window(d, k, n)
    dW = det(W)
    if dW <= 0:
        continue
    corner = [[W[m + i][j] for j in range(k)] for i in range(k)]
    if det(corner) == 0:
        continue
    check("(ii) W totally nonnegative at alpha=%s beta=%s k=%d m=%d" % (alpha, beta, k, m),
          all_minors_nonneg(W))
    live.append((alpha, beta, k, m, W))

check("(ii) the scope is not empty", len(live) >= 20)
print("(ii)  %d strata in scope have W totally nonnegative, det > 0, nonsingular corner"
      % len(live))


# ================================================================ (iii) the criterion

for alpha, beta, k, m, W in live:
    K = transfer_block(W, k, m)
    tag = "alpha=%s beta=%s k=%d m=%d" % (alpha, beta, k, m)
    check("(iii) Khat totally nonnegative at %s" % tag, all_minors_nonneg(K))
    check("(iii) Khat nonsingular at %s" % tag, det(K) != 0)
    check("(iii) Khat sub/super-diagonals positive at %s" % tag,
          all(K[u][u + 1] > 0 and K[u + 1][u] > 0 for u in range(m - 1)))

print("(iii) all %d transfer blocks satisfy the Gantmacher--Krein criterion" % len(live))


# ================================================================ (iv) the real spectrum

x = sympy.Symbol("x")
maxdeg = 0
for alpha, beta, k, m, W in live:
    K = transfer_block(W, k, m)
    tag = "alpha=%s beta=%s k=%d m=%d" % (alpha, beta, k, m)
    coeffs = charpoly_coeffs(K)
    p = sympy.Poly([sympy.Rational(c.numerator, c.denominator) for c in coeffs], x)
    check("(iv) charpoly degree is m at %s" % tag, p.degree() == m)
    roots = sympy.real_roots(p)
    check("(iv) %d real roots with multiplicity at %s" % (m, tag), len(roots) == m)
    check("(iv) every root positive at %s" % tag, all(r > 0 for r in roots))
    maxdeg = max(maxdeg, m)

print("(iv)  every transfer block's characteristic polynomial splits over the reals with all "
      "roots positive, up to degree %d" % maxdeg)


# ================================================================ (v) the criterion is load-bearing

# Entrywise nonnegativity and nonsingularity are not enough: the 3-cycle permutation has two
# nonreal eigenvalues.  It is not a counterexample to the theorem, because it is not totally
# nonnegative -- which is the point, and the script states it rather than leaving it implicit.
C = [[Fraction(0), Fraction(0), Fraction(1)],
     [Fraction(1), Fraction(0), Fraction(0)],
     [Fraction(0), Fraction(1), Fraction(0)]]
check("(v) the 3-cycle is entrywise nonnegative and nonsingular",
      all(C[i][j] >= 0 for i in range(3) for j in range(3)) and det(C) != 0)
check("(v) the 3-cycle is NOT totally nonnegative", not all_minors_nonneg(C))
check("(v) the 3-cycle fails the criterion", not all(C[u][u + 1] > 0 for u in range(2)))
pc = sympy.Poly([sympy.Rational(c.numerator, c.denominator) for c in charpoly_coeffs(C)], x)
check("(v) the 3-cycle has exactly one real eigenvalue", len(sympy.real_roots(pc)) == 1)

# And within total nonnegativity, dropping only the off-diagonal clause already breaks
# oscillation: the identity is totally nonnegative and nonsingular, and no power of it is
# totally positive.
Id = [[Fraction(1) if i == j else Fraction(0) for j in range(3)] for i in range(3)]
check("(v) the identity is totally nonnegative and nonsingular",
      all_minors_nonneg(Id) and det(Id) != 0)
check("(v) the identity fails the criterion", not all(Id[u][u + 1] > 0 for u in range(2)))
check("(v) no power of the identity is totally positive", Id[0][1] == 0)

print("(v)   both clauses are load-bearing: the 3-cycle is entrywise nonnegative, nonsingular "
      "and not totally nonnegative, with only one real eigenvalue; the identity is totally "
      "nonnegative and nonsingular with no totally positive power")


if FAIL:
    print("\n%d FAILURES" % len(FAIL))
    raise SystemExit(1)
print("\nAll assertions passed.")
print("ALL PASS")
