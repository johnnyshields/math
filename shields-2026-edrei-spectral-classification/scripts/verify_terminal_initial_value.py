r"""The initial value `\cD_{b,R}(p) = K_{A,C} p^b` of `eq:terminal-general`, and the exact
statements the Lean development carries as hypotheses.

`verify_appB_terminal_casoratian.py` measures the Casoratian scaling ratio and checks
`eq:terminal-general` on the `n x n` pencil determinant.  The Lean theorems are stated on the
`k x k` staircase minor `eq:dualJT-main` instead, anchored at `n = b` rather than at `n = R`,
and they take the anchor value as a hypothesis.  A hypothesis that is false, or that holds
only for a different constant, would make everything downstream worthless, so it is checked
here directly, in the same parametrization Lean uses:

  (1) the symbol `d` of `eq:rational-f` reconstructed the way `ratSymbol` builds it, namely
      `d_j = (-1)^j [t^j](A/C)`, agrees with the product/geometric expansion of `D(z)`;

  (2) `B_m = [t^m](C/H_p)` really does invert the `Base` pencil denominator `1 - p h`, with
      `[t^j]h = (-1)^{j+1} d_j` -- this is `pencilPolyDenom_mul_pencilInv`;

  (3) `\cD_{b,R}(p) = K_{A,C} p^b` exactly, with `K_{A,C}` the resultant `eq:terminal-resultant`
      -- this is the `hinit` hypothesis of `terminal_staircaseMinor`;

  (4) `\cD_{b+j,R}(p) = K_{A,C} p^b ((-1)^R l(p))^j` -- the conclusion, at the same anchor;

  (5) the three factored cases, in the form the Lean statements print them;

  (6) the `k x k` staircase minor agrees with the `n x n` pencil determinant, so the two
      forms of `\cD_{n,k}` are the same object.

Every `B_m` is a polynomial in `p`, so the whole check is exact polynomial arithmetic and
equality is decided by `expand`, never by a numerical or `simplify` heuristic.
"""
from fractions import Fraction as F

import sympy as sp

p, t = sp.symbols('p t')


def dseq(alphas, betas, N):
    """d_n = [z^n] prod(1 + alpha z) / prod(1 - beta z), exact rationals, n = 0..N.

    The paper's `f(t) = D(-t) = prod(1 - alpha t)/prod(1 + beta t)` is `eq:rational-f`.
    """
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


def tcoeffs(expr, N):
    """[t^0..t^N] of a polynomial in t whose coefficients may involve p."""
    P = sp.Poly(sp.expand(expr), t)
    return [sp.expand(P.coeff_monomial(t ** m)) for m in range(N + 1)]


def divide_series(num, den, N):
    """[t^0..t^N] of num/den for polynomial lists with den[0] = 1."""
    assert sp.expand(den[0] - 1) == 0, "denominator is not normalized"
    out = []
    for m in range(N + 1):
        acc = num[m] if m < len(num) else sp.Integer(0)
        for u in range(1, min(m, len(den) - 1) + 1):
            acc -= den[u] * out[m - u]
        out.append(sp.expand(acc))
    return out


def det(M):
    """Exact determinant by Laplace expansion, kept expanded at every step."""
    k = M.shape[0]
    if k == 0:
        return sp.Integer(1)
    if k == 1:
        return sp.expand(M[0, 0])
    tot = sp.Integer(0)
    for j in range(k):
        if sp.expand(M[0, j]) == 0:
            continue
        minor = M.copy()
        minor.col_del(j)
        minor.row_del(0)
        tot += (-1) ** j * sp.expand(M[0, j] * det(minor))
    return sp.expand(tot)


CASES = [
    ([F(1), F(2)], [F(1, 3)]),
    ([F(3, 2)], [F(2, 5), F(1, 2)]),
    ([F(1), F(2)], [F(1, 3), F(1, 7)]),
    ([F(2)], [F(3)]),
    ([F(1), F(2), F(5)], [F(1, 3), F(1, 7)]),
    ([F(4, 3)], [F(5, 2)]),
    ([F(1), F(3)], [F(2), F(1, 4)]),
    ([F(1), F(2), F(3)], [F(1, 2), F(1, 3), F(1, 5)]),
]

print("Lean carries `hinit : staircaseMinor p (ratSymbol A C) r b = K * p ^ b`.")
print("Checked here for every case, with K the resultant of `eq:terminal-resultant`.\n")

JMAX = 5
for alphas, betas in CASES:
    a, b = len(alphas), len(betas)
    R = max(a, b)
    A = sp.expand(sp.prod([1 - sp.Rational(x) * t for x in alphas]))
    C = sp.expand(sp.prod([1 + sp.Rational(y) * t for y in betas]))
    Hp = sp.expand((1 - p) * C + p * A)
    Hc = tcoeffs(Hp, R)
    ell = Hc[R]
    KAC = sp.prod([sp.Rational(y) ** R * A.subs(t, -1 / sp.Rational(y)) for y in betas])
    Astar = sp.prod([sp.Rational(x) for x in alphas])
    Bstar = sp.prod([sp.Rational(y) for y in betas])

    NMAX = b + JMAX + R + 2

    # ---------------------------------------------------------------- (1) the symbol
    d = dseq(alphas, betas, NMAX)
    fco = divide_series(tcoeffs(A, NMAX), tcoeffs(C, NMAX) + [sp.Integer(0)] * NMAX, NMAX)
    for j in range(NMAX + 1):
        # `ratSymbol` sets d_j = (-1)^(j+1) [t^j](1 - f); equivalently (-1)^j [t^j] f.
        assert sp.expand((-1) ** j * fco[j] - sp.Rational(d[j])) == 0, \
            ("ratSymbol reconstruction", alphas, betas, j)

    # ---------------------------------------------------------------- (2) B_m = [t^m](C/H_p)
    B = divide_series(tcoeffs(C, NMAX), Hc + [sp.Integer(0)] * NMAX, NMAX)
    for m in range(NMAX + 1):
        assert sp.expand(B[m] - sp.expand(B[m])) == 0
        assert sp.Poly(B[m], p).total_degree() <= m, ("B_m not polynomial in p", m)
    # the Base pencil denominator 1 - p h, with [t^j] h = (-1)^{j+1} d_j
    pdn = [sp.Integer(1)] + [-p * (-1) ** (j + 1) * sp.Rational(d[j])
                             for j in range(1, NMAX + 1)]
    for m in range(NMAX + 1):
        conv = sp.expand(sum(pdn[u] * B[m - u] for u in range(m + 1)))
        assert sp.expand(conv - (1 if m == 0 else 0)) == 0, \
            ("F_p is not 1/(1 - p h)", alphas, betas, m)

    def stair(k, n):
        """eq:dualJT-main -- det[B_{n-i+j}]_{i,j=0..k-1}, with B_m = 0 for m < 0."""
        return det(sp.Matrix(k, k, lambda i, j:
                             B[n - i + j] if 0 <= n - i + j else sp.Integer(0)))

    # ---------------------------------------------------------------- (3) the anchor value
    anchor = stair(R, b)
    assert sp.expand(anchor - KAC * p ** b) == 0, \
        ("hinit FAILS", alphas, betas, sp.factor(anchor), KAC)

    # ---------------------------------------------------------------- (4) the conclusion
    for j in range(0, JMAX + 1):
        lhs = stair(R, b + j)
        rhs = sp.expand(KAC * p ** b * ((-1) ** R * ell) ** j)
        assert sp.expand(lhs - rhs) == 0, \
            ("terminal_staircaseMinor", alphas, betas, j, sp.factor(lhs), sp.factor(rhs))

    # ---------------------------------------------------------------- (5) the three cases
    tag = "balanced" if a == b else ("numer" if a > b else "denom")
    for j in range(0, JMAX + 1):
        lhs = stair(R, b + j)
        if a > b:
            rhs = sp.expand(KAC * Astar ** j * p ** (b + j))
        elif b > a:
            rhs = sp.expand((-1) ** (R * j) * KAC * Bstar ** j * p ** b * (1 - p) ** j)
        else:
            rhs = sp.expand(KAC * p ** b * (p * Astar + (-1) ** R * (1 - p) * Bstar) ** j)
        assert sp.expand(lhs - rhs) == 0, \
            ("terminal_staircaseMinor_" + tag, alphas, betas, j)

    # ---------------------------------------------------------------- (6) the two forms agree
    def Tmat(n, k):
        return sp.Matrix(n, n, lambda i, j:
                         sp.Rational(d[k + j - i]) if 0 <= k + j - i <= NMAX else sp.Integer(0))

    def shift(n, k):
        return sp.Matrix(n, n, lambda i, j: 1 if i - j == k else 0)

    for n in range(R, R + 3):
        pencil = det(p * Tmat(n, R) + (1 - p) * shift(n, R))
        assert sp.expand(pencil - stair(R, n)) == 0, \
            ("eq:candD vs eq:dualJT-main", alphas, betas, n)

    assert KAC > 0
    print("  a=%d b=%d R=%d (%-8s) : hinit holds, K = %-14s > 0 ; l(p) = %s"
          % (a, b, R, tag, KAC, sp.factor(ell)))

print("\n  (1) ratSymbol reconstruction d_j = (-1)^j [t^j](A/C) agrees with D(z): PASS")
print("  (2) F_p = C/H_p inverts the Base pencil denominator 1 - p h: PASS")
print("  (3) hinit : cD_{b,R}(p) = K_AC p^b  -- EXACT, with the eq:terminal-resultant K")
print("  (4) terminal_staircaseMinor conclusion, j = 0..%d: PASS" % JMAX)
print("  (5) the three factored cases as the Lean statements print them: PASS")
print("  (6) eq:candD (n x n) and eq:dualJT-main (k x k) agree, no sign: PASS")

# ---------------------------------------------------------------- a degenerate anchor
print("\nAnchor beyond deg C (the `hCb : C.natDegree <= b` slack in the Lean statement):")
alphas, betas = [F(1), F(2)], [F(1, 3), F(0)]      # one beta vanishes: deg C = 1 < b = 2
a, b = len(alphas), len(betas)
R = max(a, b)
A = sp.expand(sp.prod([1 - sp.Rational(x) * t for x in alphas]))
C = sp.expand(sp.prod([1 + sp.Rational(y) * t for y in betas]))
assert sp.Poly(C, t).degree() == 1 and b == 2, "expected a degenerate denominator"
Hp = sp.expand((1 - p) * C + p * A)
Hc = tcoeffs(Hp, R)
ell = Hc[R]
NMAX = b + JMAX + R + 2
B = divide_series(tcoeffs(C, NMAX), Hc + [sp.Integer(0)] * NMAX, NMAX)


def stair2(k, n):
    return det(sp.Matrix(k, k, lambda i, j:
                         B[n - i + j] if 0 <= n - i + j else sp.Integer(0)))


K2 = sp.cancel(stair2(R, b) / p ** b)
assert sp.expand(stair2(R, b) - K2 * p ** b) == 0
for j in range(0, JMAX + 1):
    assert sp.expand(stair2(R, b + j) - sp.expand(K2 * p ** b * ((-1) ** R * ell) ** j)) == 0, j
KACdeg = sp.prod([sp.Rational(y) ** R * A.subs(t, -1 / sp.Rational(y))
                  for y in betas if y != 0])
print("  deg C = 1 < b = 2 : the scaling law still holds from n = b onward, K = %s" % K2)
print("  the resultant eq:terminal-resultant is not defined here (beta_2 = 0 has no")
print("  inverse root); the Lean statement takes the anchor value as a hypothesis and so")
print("  covers this case too, with K = %s rather than %s." % (K2, KACdeg))

print("\nALL PASS")
