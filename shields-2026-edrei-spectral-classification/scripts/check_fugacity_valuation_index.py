#!/usr/bin/env python3
r"""Paper section 6 (Transfer realization) -- cor:principal-minor-transform,
eq:fugacity-pencil; and Appendix B (Rational endpoint-order combinatorics) --
lem:app-Laplace, eq:app-Laplace, eq:app-valuation-minor.

WHICH HALF OF lem:app-Laplace SUPPORTS THE TWO VALUATION FORMULAS, AND WHERE THEY HOLD.

eq:fugacity-pencil expands the fugacity polynomial in the coordinate xi of
eq:fugacity-coordinate,
    Z^sharp_{n,k}(xi) = det(T_{n,k} - xi S_n^k) = sum_C Delta_C xi^{|C|},
and asserts
    deg Z^sharp = max{|C| : Delta_C > 0},   ord_{xi=0} Z^sharp = min{|C| : Delta_C > 0}.

eq:app-valuation-minor is a statement in the appendix's own variable q = p/(1-p),
    ord_{p=0} D_{n,k} = ord_{q=0} det(S + qT) = min{m_C : Delta_C > 0},
where m_C = n - |C| by eq:app-IJ.  THE TWO EXPONENTS RUN OPPOSITE WAYS.  Under
|C| = n - m_C the appendix's minimum is

    min{m_C : Delta_C > 0} = n - max{|C| : Delta_C > 0} = n - deg Z^sharp,

so eq:app-valuation-minor carries the DEGREE of Z^sharp, not its order at the origin,
and it does not carry both displayed formulas.  What carries both is the other half of
lem:app-Laplace, that every Delta_C is nonnegative: with nonnegative coefficients the
coefficient of xi^j is positive exactly when some Delta_C with |C| = j is, so the
extreme exponents read off directly.  This script asserts

  (a) the expansion itself, in exact rational arithmetic, from the matrices;
  (b) every Delta_C >= 0, and the constant term Delta_empty = Delta_{n,k};
  (c) both displayed formulas, from the no-cancellation half alone;
  (d) the index reversal: min{m_C : Delta_C > 0} = n - deg Z^sharp, and on symbols where
      deg > ord this is NOT ord_{xi=0} Z^sharp, so the citation as printed cannot
      support the second formula;
  (e) ord_{p=0} D_{n,k} = min{m_C : Delta_C > 0}, i.e. eq:app-valuation-minor holds as
      stated -- the defect is the citation, not the lemma;
  (f) the k <= R restriction: at k > R on the staircase domain D_{n,k} vanishes
      identically, {|C| : Delta_C > 0} is EMPTY, and the max and min of the display run
      over an empty set.  A symbol where this happens is exhibited rather than argued.

D_{n,k} is built from eq:candD, and T_{n,k}, S_n^k from eq:pencil-matrix, over
Q(alpha, beta) with rational parameters, so every equality below is exact.
"""

from itertools import combinations

import sympy as sp

NCHECK = 0


def check(cond, what=""):
    global NCHECK
    NCHECK += 1
    assert cond, what


p, xi, qv = sp.symbols("p xi q")


def coeffs_d(alphas, betas, N):
    """d_n for D(z) = prod(1+alpha_i z)/prod(1-beta_j z), exactly, up to z^N."""
    z = sp.symbols("z")
    D = sp.prod([1 + a * z for a in alphas]) / sp.prod([1 - b * z for b in betas])
    ser = sp.series(D, z, 0, N + 1).removeO().expand()
    return [sp.nsimplify(sp.expand(ser).coeff(z, n)) for n in range(N + 1)]


def d_of(ds, n):
    if n < 0 or n >= len(ds):
        return sp.Integer(0)
    return ds[n]


def D_nk(ds, n, k):
    """eq:candD: det[c_{k+j-i}(p)], c_0 = 1, c_m = p d_m."""
    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d_of(ds, m)
    Mx = sp.Matrix(n, n, lambda i, j: c(k + j - i))
    return sp.expand(Mx.det())


def T_S(ds, n, k):
    T = sp.Matrix(n, n, lambda i, j: d_of(ds, k + j - i))
    S = sp.zeros(n, n)
    for i in range(k, n):
        S[i, i - k] = 1
    return T, S


def delta_C(ds, n, k, C):
    """eq:app-DeltaC: det[d_{k+j-i}] over I_C = [n]\\(C+k), J_C = [n]\\C."""
    I = [i for i in range(n) if (i - k) not in C]
    J = [j for j in range(n) if j not in C]
    check(len(I) == len(J), "square minor")
    if not I:
        return sp.Integer(1)
    Mx = sp.Matrix(len(I), len(J), lambda r, s: d_of(ds, k + J[s] - I[r]))
    return sp.expand(Mx.det())


def all_C(n, k):
    base = list(range(n - k))
    out = []
    for r in range(len(base) + 1):
        out.extend(combinations(base, r))
    return [frozenset(c) for c in out]


CASES = [
    # (alphas, betas, n, k) -- rational symbols, R = max(a,b)
    ([1, 2], [1], 4, 1),
    ([1, 2], [1], 5, 1),
    ([sp.Rational(1, 2), 3], [2, 5], 5, 1),
    ([sp.Rational(1, 2), 3], [2, 5], 6, 1),
    ([1, 2], [1, 2, 3, 4], 6, 3),     # k > a, n > b: Delta_{n,k} = 0, so ord > 0
    ([1, 2], [1, 2, 3, 4], 7, 3),
    ([1, 2, 3], [1, 4], 6, 1),
    ([1, 2, 3], [1, 4], 6, 3),
    ([1, 2, 3], [1, 4], 7, 3),
    ([2], [3], 5, 1),
]

saw_deg_gt_ord = 0
saw_ord_pos = 0
for alphas, betas, n, k in CASES:
    ds = coeffs_d(alphas, betas, n + k + 2)
    T, S = T_S(ds, n, k)

    # eq:pencil-matrix
    Mp = sp.Matrix(n, n, lambda i, j: (sp.Integer(1) if k + j - i == 0
                                       else (p * d_of(ds, k + j - i) if k + j - i > 0
                                             else sp.Integer(0))))
    check(sp.simplify(Mp - (p * T + (1 - p) * S)) == sp.zeros(n, n),
          "eq:pencil-matrix")

    Z = sp.expand(sp.Matrix(T - xi * S).det())          # det(T_{n,k} - xi S_n^k)
    Zpoly = sp.Poly(Z, xi)

    # (a) the Delta_C expansion
    Cs = all_C(n, k)
    Ds = {C: sp.nsimplify(delta_C(ds, n, k, C)) for C in Cs}
    rebuilt = sp.expand(sum(Ds[C] * xi ** len(C) for C in Cs))
    check(sp.simplify(rebuilt - Z) == 0, "(a) Z^sharp = sum_C Delta_C xi^{|C|}")

    # eq:fugacity-pencil's own first equality, (1-xi)^m P_{n,k}(1/(1-xi))
    m = n - k
    Dnk = D_nk(ds, n, k)
    Pnk = sp.simplify(Dnk / p ** k)
    lhs = sp.expand(sp.cancel((1 - xi) ** m * Pnk.subs(p, 1 / (1 - xi))))
    check(sp.expand(lhs - Z) == 0, "eq:fugacity-pencil first equality")

    # (b) nonnegativity, and the constant term
    for C in Cs:
        check(Ds[C] >= 0, "(b) Delta_C >= 0")
    Delta_nk = delta_C(ds, n, k, frozenset())
    check(sp.simplify(Zpoly.coeff_monomial(1) - Delta_nk) == 0,
          "(b) constant term is Delta_{n,k}")

    pos = sorted({len(C) for C in Cs if Ds[C] > 0})

    if not pos:
        # (f) is handled separately below; nothing here should be degenerate
        check(False, "unexpected identically vanishing case in the main sweep")

    deg = Zpoly.degree()
    ordxi = min(e for e in range(deg + 1) if Zpoly.coeff_monomial(xi ** e) != 0) \
        if Z != 0 else None

    # (c) both formulas, from nonnegativity alone
    check(deg == max(pos), "(c) deg Z^sharp = max{|C| : Delta_C > 0}")
    check(ordxi == min(pos), "(c) ord_{xi=0} Z^sharp = min{|C| : Delta_C > 0}")

    # (d) the index reversal
    m_pos = sorted({n - len(C) for C in Cs if Ds[C] > 0})
    check(min(m_pos) == n - deg,
          "(d) min{m_C : Delta_C > 0} = n - deg Z^sharp")
    check(max(m_pos) == n - ordxi,
          "(d) max{m_C : Delta_C > 0} = n - ord_{xi=0} Z^sharp")
    if ordxi > 0:
        saw_ord_pos += 1
    if deg > ordxi:
        saw_deg_gt_ord += 1
        check(min(m_pos) != ordxi,
              "(d) eq:app-valuation-minor's minimum is NOT ord_{xi=0} Z^sharp")

    # (e) eq:app-valuation-minor as stated, from D_{n,k} itself
    ordp = sp.Poly(Dnk, p).monoms()
    ordp = min(e[0] for e in ordp)
    check(ordp == min(m_pos), "(e) ord_{p=0} D_{n,k} = min{m_C : Delta_C > 0}")
    # and the appendix's own identity D_{n,k}(p) = (1-p)^n det(S + q T), q = p/(1-p)
    detSqT = sp.expand(sp.Matrix(S + qv * T).det())
    check(sp.expand(sp.cancel(Dnk - (1 - p) ** n * detSqT.subs(qv, p / (1 - p)))) == 0,
          "eq:app-q-pencil")

check(saw_ord_pos >= 2,
      "at least two tested strata have ord_{xi=0} > 0, so the second formula is not the"
      " trivial one: got %d" % saw_ord_pos)
check(saw_deg_gt_ord >= 3,
      "at least three tested strata have deg > ord, so (d) is not vacuous: got %d"
      % saw_deg_gt_ord)

# ---------------------------------------------------------------- (f) k > R
# R = max(a,b).  thm:rational-orders' vanishing criterion is D_{n,k} == 0 iff k > R and
# n > b, the second automatic on n >= k.  There both extremes of the display are taken
# over an empty set, which is why "on the whole staircase" needs k <= R.
DEGEN = [
    ([1, 2], [3], 4, 3),        # a = 2, b = 1, R = 2, k = 3 > R
    ([1, 2], [3], 5, 3),
    ([2], [3], 4, 3),           # R = 1, k = 3
    ([1, 2, 3], [1, 4], 6, 5),  # R = 3, k = 5
]
for alphas, betas, n, k in DEGEN:
    R = max(len(alphas), len(betas))
    check(k > R, "the degenerate sweep really is at k > R")
    ds = coeffs_d(alphas, betas, n + k + 2)
    T, S = T_S(ds, n, k)
    Z = sp.expand(sp.Matrix(T - xi * S).det())
    check(sp.simplify(Z) == 0, "(f) Z^sharp vanishes identically at k > R")
    check(sp.simplify(D_nk(ds, n, k)) == 0, "(f) D_{n,k} vanishes identically at k > R")
    Cs = all_C(n, k)
    pos = [C for C in Cs if sp.nsimplify(delta_C(ds, n, k, C)) > 0]
    check(pos == [], "(f) {|C| : Delta_C > 0} is empty, so max and min have no argument")

# and the boundary is sharp: at k = R the set is nonempty
for alphas, betas, n in [([1, 2], [3], 5), ([1, 2, 3], [1, 4], 6)]:
    R = max(len(alphas), len(betas))
    k = R if R % 2 == 1 else R - 1
    ds = coeffs_d(alphas, betas, n + k + 2)
    T, S = T_S(ds, n, k)
    Z = sp.expand(sp.Matrix(T - xi * S).det())
    check(sp.simplify(Z) != 0, "at k <= R the fugacity polynomial is not identically zero")

print("check_fugacity_valuation_index.py: %d checks PASS" % NCHECK)
