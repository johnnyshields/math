r"""Paper §10 (`sec:rational`), `thm:terminal-rank` -- a resultant-free closed form for the
terminal constant `K_{A,C}` of \eqref{eq:terminal-resultant}.

`EdreiClass/Terminal.lean` proves the terminal factorization relative to the anchor
`hinit : D_{b,R}(p) = K p^b`; the anchor is what remains to be proved, and its constant is

    K_{A,C} = prod_j beta_j^R A(-beta_j^{-1}),   A(t) = prod_i (1 - alpha_i t).

Written that way the constant needs an inverse root and its positivity is not visible.  Since
`A(-1/b) = prod_i (b + alpha_i) / b^a`, the same constant is

    K_{A,C} = prod_j ( beta_j^{R-a} * prod_i (beta_j + alpha_i) ),                       (*)

with `R = max(a,b) >= a`, so every factor is a product of positive numbers.  Three consequences
checked here:

  (1) (*) agrees with the paper's expression, exactly, over the rationals;
  (2) K > 0 follows from (*) by inspection, no resultant and no inverse root;
  (3) (*) agrees with `B_*^{R-a} * Res(C, A)` in Mathlib's convention
      `resultant f g m n = det (sylvester f g m n)` with `m = deg f`, `n = deg g`, so a Lean
      proof may go through `Polynomial.resultant` (which the pinned Mathlib has) or avoid it.

Also checked: (4) the anchor itself, `D_{b,R}(p) = K p^b`, with `K` given by (*).

Every claim is an `assert`.
"""
import itertools
from fractions import Fraction as F

import sympy as sp

p, t = sp.symbols('p t')


def dseq(alphas, betas, N):
    """d_n for D(z) = prod(1+a z)/prod(1-b z), exact, n = 0..N."""
    d = [F(0)] * (N + 1)
    d[0] = F(1)
    for a in alphas:
        nd = d[:]
        for n in range(N, 0, -1):
            nd[n] = d[n] + F(a) * d[n - 1]
        d = nd
    for b in betas:
        nd = [F(0)] * (N + 1)
        for n in range(N + 1):
            nd[n] = d[n] + (F(b) * nd[n - 1] if n else F(0))
        d = nd
    return d


def Tmat(d, n, k):
    def e(m):
        return d[m] if 0 <= m < len(d) else F(0)
    return sp.Matrix(n, n, lambda i, j: sp.Rational(e(k + j - i)))


def shift(n, k):
    return sp.Matrix(n, n, lambda i, j: 1 if i - j == k else 0)


CASES = [
    ([F(1), F(2)], [F(1, 3)]),
    ([F(3, 2)], [F(2, 5), F(1, 2)]),
    ([F(1), F(2)], [F(1, 3), F(1, 7)]),
    ([F(2)], [F(3)]),
    ([F(1), F(2), F(5)], [F(1, 3), F(1, 7)]),
    ([F(1)], [F(1)]),
    ([F(4), F(1, 2)], [F(3), F(2)]),
    ([F(1), F(1), F(2)], [F(5), F(1, 4), F(2)]),
]

print("(1)+(2) the closed form (*) and its positivity")
for alphas, betas in CASES:
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    A = sp.prod([1 - sp.Rational(x) * t for x in alphas])
    # paper's form: prod_j beta_j^R A(-1/beta_j)
    Kpaper = sp.Rational(sp.prod([sp.Rational(y) ** Rk * A.subs(t, -1 / sp.Rational(y))
                                  for y in betas]))
    # closed form (*): prod_j ( beta_j^{R-a} prod_i (beta_j + alpha_i) )
    Kclosed = sp.Rational(sp.prod([sp.Rational(y) ** (Rk - a)
                                   * sp.prod([sp.Rational(y) + sp.Rational(x) for x in alphas])
                                   for y in betas]))
    assert sp.simplify(Kpaper - Kclosed) == 0, (alphas, betas, Kpaper, Kclosed)
    assert Rk - a >= 0
    assert Kclosed > 0
    print("    a=%d b=%d R=%d : K = %s  (paper form and (*) agree; K > 0)"
          % (a, b, Rk, Kclosed))

print("\n(3) against Mathlib's resultant convention, K = B_*^{R-a} Res(C, A)")


def sylvester_det(f, g, m, n):
    """det of the (m+n) x (m+n) Sylvester matrix, Mathlib's `resultant f g m n`.

    Row block 1 (n rows) carries shifted copies of f, row block 2 (m rows) of g.
    Mathlib builds it so that `resultant (X - C r) g 1 n = eval r g`; the orientation is
    fixed below by that normalization test rather than assumed.
    """
    fe, ge = sp.expand(f), sp.expand(g)
    fc = [fe.coeff(t, i) for i in range(m + 1)]
    gc = [ge.coeff(t, i) for i in range(n + 1)]
    N = m + n
    M = sp.zeros(N, N)
    for r in range(n):
        for i in range(m + 1):
            M[r, r + (m - i)] = fc[i]
    for r in range(m):
        for i in range(n + 1):
            M[n + r, r + (n - i)] = gc[i]
    return sp.expand(M.det())


# normalization test: Res(X - r, g) with m = 1 should be g(r)
gtest = sp.expand((t - 2) * (t + 5) * (3 * t - 1))
for r0 in (sp.Rational(1, 2), sp.Rational(-3), sp.Rational(7, 3)):
    lhs = sylvester_det(sp.expand(t - r0), gtest, 1, 3)
    assert sp.simplify(lhs - gtest.subs(t, r0)) == 0, ("orientation", r0, lhs)
print("    orientation fixed by Res(X - r, g) = g(r) at three points: OK")

for alphas, betas in CASES:
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    A = sp.Poly(sp.expand(sp.prod([1 - sp.Rational(x) * t for x in alphas])), t)
    C = sp.Poly(sp.expand(sp.prod([1 + sp.Rational(y) * t for y in betas])), t)
    Bstar = sp.prod([sp.Rational(y) for y in betas])
    res = sylvester_det(C.as_expr(), A.as_expr(), b, a)
    Kclosed = sp.Rational(sp.prod([sp.Rational(y) ** (Rk - a)
                                   * sp.prod([sp.Rational(y) + sp.Rational(x) for x in alphas])
                                   for y in betas]))
    pred = Bstar ** (Rk - a) * res
    assert sp.simplify(sp.Rational(pred) - Kclosed) == 0, (alphas, betas, pred, Kclosed)
    print("    a=%d b=%d : B_*^{R-a} Res(C,A) = %s = K" % (a, b, sp.Rational(pred)))

print("\n(4) the anchor  D_{b,R}(p) = K p^b")
for alphas, betas in CASES:
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    d = dseq(alphas, betas, 6 * Rk + 20)
    Kclosed = sp.Rational(sp.prod([sp.Rational(y) ** (Rk - a)
                                   * sp.prod([sp.Rational(y) + sp.Rational(x) for x in alphas])
                                   for y in betas]))
    lhs = sp.expand((p * Tmat(d, b, Rk) + (1 - p) * shift(b, Rk)).det())
    rhs = sp.expand(Kclosed * p ** b)
    assert sp.simplify(lhs - rhs) == 0, ("anchor", alphas, betas, sp.factor(lhs), rhs)
    print("    a=%d b=%d R=%d : D_(%d,%d)(p) = %s p^%d   EXACT" % (a, b, Rk, b, Rk, Kclosed, b))

print("\n(5) the reduction chain a Lean proof of the anchor can follow")
print("    (5a) every entry of the (b,R) window has index >= 1, so D_{b,R}(p) = p^b Delta_{b,R}")
print("    (5b) Delta_{b,R} = B_*^{R-a} Delta_{b,a}, by the Casoratian step already proved,")
print("         applied at recurrence order b with h = C_+(z) = prod(1 - beta_j z)")
print("    (5c) Delta_{b,a} = prod_{i,j} (alpha_i + beta_j) = Res(A_+, C_+)")
for alphas, betas in CASES:
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    d = dseq(alphas, betas, 6 * Rk + 20)
    Bstar = sp.prod([sp.Rational(y) for y in betas])
    Delta = lambda k, m=b: sp.expand(Tmat(d, m, k).det())          # noqa: E731
    # (5a)
    lhs = sp.expand((p * Tmat(d, b, Rk) + (1 - p) * shift(b, Rk)).det())
    assert sp.simplify(lhs - p ** b * Delta(Rk)) == 0, ("5a", alphas, betas)
    assert Rk >= b
    # (5b)
    assert sp.simplify(Delta(Rk) - Bstar ** (Rk - a) * Delta(a)) == 0, ("5b", alphas, betas)
    # (5c)
    prod_sum = sp.Rational(sp.prod([sp.Rational(x) + sp.Rational(y)
                                    for x in alphas for y in betas]))
    assert sp.simplify(Delta(a) - prod_sum) == 0, ("5c", alphas, betas, Delta(a), prod_sum)
    Aplus = sp.expand(sp.prod([1 + sp.Rational(x) * t for x in alphas]))
    Cplus = sp.expand(sp.prod([1 - sp.Rational(y) * t for y in betas]))
    assert sp.simplify(sylvester_det(Aplus, Cplus, a, b) - prod_sum) == 0, ("5c-res", alphas, betas)
    print("    a=%d b=%d R=%d : (5a),(5b),(5c) all EXACT ; Delta_(b,a) = %s"
          % (a, b, Rk, prod_sum))
print("    the chain closes: p^b * B_*^{R-a} * Res(A_+, C_+) = K p^b, and only (5c) is new")

print("\nALL PASS")
