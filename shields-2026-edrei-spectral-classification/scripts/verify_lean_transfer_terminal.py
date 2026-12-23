r"""Ground truth for two more statements the Lean development formalizes.

  (1) `eq:operator-det` -- the sign `(-1)^k` and the reduction of the `n x n` pencil
      determinant to the `m x m` block `\widehat K_{n,k}` of `eq:K-nk`, together with
      `eq:transfer-determinant` and `eq:transfer-entry`;

  (2) `thm:terminal-rank` -- the Casoratian scaling ratio for a sequence obeying a linear
      recurrence of order `R`, and the closed form `eq:terminal-general` itself.

Both are checked over exact rationals on explicit symbols, with `assert`s.
"""
import itertools
from fractions import Fraction as F

import sympy as sp


# ---------------------------------------------------------------- symbol utilities
def dseq(alphas, betas, N):
    """d_n for D(z) = prod(1+a z)/prod(1-b z), as exact rationals, n = 0..N."""
    d = [F(0)] * (N + 1)
    d[0] = F(1)
    for a in alphas:                     # multiply by (1 + a z)
        nd = d[:]
        for n in range(N, 0, -1):
            nd[n] = d[n] + F(a) * d[n - 1]
        d = nd
    for b in betas:                      # multiply by 1/(1 - b z)
        nd = [F(0)] * (N + 1)
        for n in range(N + 1):
            nd[n] = d[n] + (F(b) * nd[n - 1] if n else F(0))
        d = nd
    return d


def Tmat(d, n, k):
    """T_{n,k} = [d_{k+j-i}]_{i,j=0}^{n-1}, with d_m = 0 for m < 0."""
    def e(m):
        return d[m] if 0 <= m < len(d) else F(0)
    return sp.Matrix(n, n, lambda i, j: sp.Rational(e(k + j - i)))


def shift(n, k):
    """S_n^k, the k-th power of the nilpotent lower shift."""
    return sp.Matrix(n, n, lambda i, j: 1 if i - j == k else 0)


p = sp.symbols('p')

print("(1) eq:operator-det -- D_{n,k}(p)/p^k = Delta_{n,k} det(p Id_m + (-1)^k (1-p) Khat)")
cases = [([F(1), F(2)], [F(1, 3)], 5), ([F(1), F(2), F(5)], [F(1, 3), F(1, 7)], 6),
         ([F(3, 2)], [F(2, 5), F(1, 2)], 6)]
checked = 0
for alphas, betas, nmax in cases:
    d = dseq(alphas, betas, 4 * nmax + 8)
    for n in range(2, nmax + 1):
        for k in range(1, n):
            m = n - k
            T = Tmat(d, n, k)
            Delta = T.det()
            if Delta == 0:
                continue
            E = sp.diag(*[(-1) ** i for i in range(n)])
            K = E * T.inv() * E
            # eq:K-nk : rows {0..m-1}, columns {k..n-1}
            Khat = sp.Matrix(m, m, lambda uu, vv: K[uu, k + vv])
            pencil = sp.expand((p * T + (1 - p) * shift(n, k)).det())
            lhs = sp.simplify(sp.cancel(pencil / p ** k))
            rhs = sp.simplify(Delta * (p * sp.eye(m) + (-1) ** k * (1 - p) * Khat).det())
            assert sp.simplify(sp.expand(lhs - rhs)) == 0, ("operator-det fails", n, k)
            # eq:transfer-determinant : |det Khat| = Delta_{k,n}/Delta_{n,k}
            Dkn = Tmat(d, k, n).det()
            assert sp.simplify(abs(Khat.det()) - abs(Dkn / Delta)) == 0, ("det Khat", n, k)
            # and the SIGNED form
            sgn = sp.sign(Khat.det() * Delta / Dkn) if Dkn != 0 else None
            if Dkn != 0:
                assert sp.simplify(Khat.det() - sgn * Dkn / Delta) == 0
            # eq:transfer-entry, on a couple of entries
            for uu, vv in ((0, 0), (0, min(1, m - 1)), (min(1, m - 1), 0)):
                rows = [x for x in range(n) if x != k + vv]
                cols = [x for x in range(n) if x != uu]
                minor = T[rows, cols].det()
                assert sp.simplify(Khat[uu, vv] - minor / Delta) == 0, \
                    ("transfer-entry", n, k, uu, vv)
            checked += 1
print("  verified at %d (n,k) pairs over 3 rational symbols:" % checked)
print("    eq:operator-det HOLDS with the sign (-1)^k as printed")
print("    eq:transfer-determinant HOLDS")
print("    eq:transfer-entry HOLDS as printed (no extra sign)")

# the sign of det Khat, tabulated -- the paper writes it with an absolute value
print("\n  sign of det(Khat) relative to Delta_{k,n}/Delta_{n,k}:")
tab = {}
alphas, betas = [F(1), F(2), F(5)], [F(1, 3), F(1, 7)]
d = dseq(alphas, betas, 40)
for n in range(2, 7):
    for k in range(1, n):
        m = n - k
        T = Tmat(d, n, k)
        Delta = T.det()
        Dkn = Tmat(d, k, n).det()
        if Delta == 0 or Dkn == 0:
            continue
        E = sp.diag(*[(-1) ** i for i in range(n)])
        K = E * T.inv() * E
        Khat = sp.Matrix(m, m, lambda uu, vv: K[uu, k + vv])
        tab[(n, k)] = sp.sign(Khat.det() / (Dkn / Delta))
for (n, k), s in sorted(tab.items()):
    m = n - k
    print("    n=%d k=%d m=%d : sign = %+d" % (n, k, m, s))
    assert s == 1, ("det Khat is NOT Delta_{k,n}/Delta_{n,k} unsigned at", n, k)
print("    every sign is +1: the SIGNED identity det Khat = Delta_{k,n}/Delta_{n,k} holds,")
print("    which is strictly stronger than the absolute value printed in eq:transfer-determinant")

# ---------------------------------------------------------------- (2) Casoratian
print("\n(2) thm:terminal-rank -- Casoratian scaling of an order-R linear recurrence")
print("    W_n = det[B_{n-i+j}]_{i,j=1..R},  sum_{u=0}^{R} h_u B_{m-u} = 0 for m > N,  h_0 = 1")
for R in range(1, 5):
    h = [sp.Integer(1)] + [sp.Symbol('h%d' % u) for u in range(1, R + 1)]
    B = [sp.Symbol('B%d' % m) for m in range(R)]          # free initial data
    for m in range(R, 4 * R + 6):                          # recurrence from index R on
        B.append(sp.expand(-sum(h[u] * B[m - u] for u in range(1, R + 1))))

    def W(n):
        return sp.expand(sp.Matrix(R, R, lambda i, j: B[n - (i + 1) + (j + 1)]).det())
    n0 = R + 1
    ratios = []
    for n in range(n0, n0 + 3):
        r = sp.simplify(sp.cancel(W(n + 1) / W(n)))
        ratios.append(sp.simplify(r))
    assert all(sp.simplify(r - ratios[0]) == 0 for r in ratios), (R, ratios)
    pred = (-1) ** R * h[R]
    ok = sp.simplify(ratios[0] - pred) == 0
    print("    R=%d : W_{n+1}/W_n = %s   ;  (-1)^R h_R = %s   %s"
          % (R, ratios[0], pred, "MATCH" if ok else "MISMATCH"))
    assert ok, ("Casoratian ratio", R, ratios[0], pred)
print("    => W_{n+1} = (-1)^R h_R W_n, i.e. W_n = ((-1)^R h_R)^{n-N} W_N")
print("    which is exactly the ((-1)^R l(p))^{n-b} of eq:terminal-general")

# ---------------------------------------------------------------- eq:terminal-general
print("\n  eq:terminal-general -- D_{n,R}(p) = K_{A,C} p^b ((-1)^R l(p))^{n-b}")
for alphas, betas in ([[F(1), F(2)], [F(1, 3)]], [[F(3, 2)], [F(2, 5), F(1, 2)]],
                      [[F(1), F(2)], [F(1, 3), F(1, 7)]], [[F(2)], [F(3)]]):
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    d = dseq(alphas, betas, 60)
    # A(t) = prod(1 - alpha t),  C(t) = prod(1 + beta t),  H_p = (1-p)C + pA
    t = sp.symbols('t')
    A = sp.prod([1 - sp.Rational(x) * t for x in alphas])
    C = sp.prod([1 + sp.Rational(y) * t for y in betas])
    Hp = sp.expand((1 - p) * C + p * A)
    ell = sp.expand(sp.Poly(Hp, t).coeff_monomial(t ** Rk))
    KAC = sp.prod([sp.Rational(y) ** Rk * A.subs(t, -1 / sp.Rational(y)) for y in betas])
    for n in range(Rk, Rk + 5):
        lhs = sp.expand((p * Tmat(d, n, Rk) + (1 - p) * shift(n, Rk)).det())
        rhs = sp.expand(KAC * p ** b * ((-1) ** Rk * ell) ** (n - b))
        assert sp.simplify(lhs - rhs) == 0, ("terminal-general", alphas, betas, n,
                                             sp.factor(lhs), sp.factor(rhs))
    Astar = sp.prod([sp.Rational(x) for x in alphas])
    Bstar = sp.prod([sp.Rational(y) for y in betas])
    print("    a=%d b=%d R=%d : holds for n=R..R+4 ; K_AC=%s>0 : %s"
          % (a, b, Rk, KAC, KAC > 0))
    assert KAC > 0
    if a == b:
        for n in range(Rk, Rk + 4):
            lhs = sp.expand((p * Tmat(d, n, Rk) + (1 - p) * shift(n, Rk)).det())
            rhs = sp.expand(KAC * p ** Rk * (p * Astar + (-1) ** Rk * (1 - p) * Bstar) ** (n - Rk))
            assert sp.simplify(lhs - rhs) == 0, ("balanced", alphas, betas, n)
        print("      eq:balanced-terminal-full holds too")
        if Rk % 2 == 1:
            pstar = Bstar / (Astar + Bstar)
            assert 0 < pstar < 1
            print("      odd R: p_* = %s in (0,1)" % pstar)

print("\nALL PASS")
