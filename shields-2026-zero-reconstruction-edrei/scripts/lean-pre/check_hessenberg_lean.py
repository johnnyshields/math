#!/usr/bin/env python3
r"""Numeric pre-check for the Lean formalization of paper section 5.4.

Confirms, in exact rational / polynomial arithmetic, the statements the Lean module
`EdreiRecon/Hessenberg.lean` proves, so that every Lean statement is known TRUE before
it is proved:

  A.  Index alignment.  With hhat = X*q, constantCoeff q = 1, and r = q^{-1}, the
      Laurent coefficients of Lambda = 1/hhat satisfy  a_n = coeff_{n+1}(r)  for
      n >= 0, and  a_{-1} = coeff_0(r) = 1.  So the Hessenberg entry (i,j) = a_{j-i}
      is uniform: a_{-1} = 1 supplies the subdiagonal ones.

  B.  Determinant recurrence (last-column Laplace expansion):
          phi_{m+1} = sum_{i=0}^{m} G(i,m) phi_i,   G(i,j) = p*delta_{ij} - a_{j-i},
      equivalently  phi_{m+1} = p phi_m - sum_{i=0}^{m} a_{m-i} phi_i.

  C.  Minor evaluation: deleting row i and the last column of (p Id_m - H^{[m]}) leaves
      a determinant equal to (-1)^{m-1-i} phi_i.

  D.  Generating function:  (sum_m phi_m x^m) * (r - p x) = 1.

  E.  Witness symbol f(t) = (1-t)/((1+t)(1+2t)) of prop:Jacobi-no-go:
      d1 = -f'(0) = 4;  hhat(x) = h(x/4) = x(x+8)/((x+2)(x+4));  q = (x+8)/(x^2+6x+8);
      r = (x^2+6x+8)/(x+8);  a_{-1},a_0,a_1,a_2,a_3 = 1, 5/8, 3/64, -3/512, 3/4096;
      and Q_2,Q_3,Q_4 from the Hessenberg sections match the paper's polynomials.

  F.  Edrei duality eq:operator-duality, including the subdiagonal entry and n = 1:
      r^dual = r(-x) + x;  a_0^dual = 1 - a_0, a_n^dual = (-1)^{n+1} a_n (n >= 1),
      a_{-1}^dual = 1;  and H^{[m]}_{dual} = Id - E H^{[m]} E entrywise.

  G.  Finite-order recurrence for a rational symbol: if coeff_k(r) = 0 for k > K+1
      then phi_{m+K+1} = p phi_{m+K} - sum_{u=0}^{K} a_{K-u} phi_{m+u}.

  H.  The pole-free generating function in the form the Lean module takes as the
      definition:  sum_m phi_m x^m = q/(1 - p x q),  which is the paper's
      1/(x(Lambda - p)) rewritten, since x(Lambda - p) = 1/q - p x.

  I.  The reflection formula hhat^dual = 1 - 1/(1 - hhat(-x)) derived from
      f^dual(t) = 1/f(-t), rather than assumed: with F(x) = f(x/d1) and G its
      reflection, G(x) F(-x) = 1, one has coeff_1(G) = coeff_1(F) -- so d1 is
      unchanged -- and 1 - G = 1 - 1/(1 - hhat(-x)).

  J.  The order of the recurrence in G is deg(r) = K+1, not deg(r)+1: at r = 1 + a x
      the recurrence is phi_{m+1} = (p - a) phi_m, of order one, with phi_m = (p-a)^m.
"""

import sys

import sympy as sp

x, p, t = sp.symbols('x p t')

FAIL = []


def check(name, cond, detail=""):
    status = "ok" if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def series_coeffs(expr, var, order):
    """Exact Taylor coefficients c_0..c_order of a rational expression."""
    s = sp.series(expr, var, 0, order + 1).removeO()
    poly = sp.Poly(sp.expand(s), var)
    return [poly.coeff_monomial(var ** n) for n in range(order + 1)]


def a_of(rcoef):
    """a_n = coeff_{n+1}(r) for n >= -1, zero below -1."""
    def a(n):
        if n < -1:
            return sp.Integer(0)
        k = n + 1
        return rcoef[k] if k < len(rcoef) else sp.Integer(0)
    return a


def hess(a, m):
    """Leading m x m section of the paper's H_f: entry (i,j) = a_{j-i}."""
    return sp.Matrix(m, m, lambda i, j: a(j - i))


def phi(a, m, pval=p):
    return sp.expand((pval * sp.eye(m) - hess(a, m)).det()) if m > 0 else sp.Integer(1)


# --------------------------------------------------------------------------- A
print("=" * 78)
print("A  Index alignment  a_n = coeff_{n+1}(1/q),  a_{-1} = 1")
print("=" * 78)

# a generic q with constant term 1
qgen = 1 + sp.Rational(3, 7) * x - sp.Rational(2, 5) * x ** 2 + sp.Rational(11, 3) * x ** 3 \
    - sp.Rational(1, 2) * x ** 4 + sp.Rational(9, 4) * x ** 5
ORDER = 8
rgen = series_coeffs(1 / qgen, x, ORDER)
hhat = x * qgen
Lam = sp.series(1 / hhat, x, 0, ORDER).removeO()
# Lambda = 1/x + a_0 + a_1 x + ...   ->  x*Lambda = 1 + a_0 x + a_1 x^2 + ...
xLam = sp.expand(sp.series(x * (1 / hhat), x, 0, ORDER + 1).removeO())
xLamP = sp.Poly(xLam, x)
a_from_Lambda = [xLamP.coeff_monomial(x ** (n + 1)) for n in range(ORDER - 1)]
a = a_of(rgen)
check("a_n from Lambda equals coeff_{n+1}(1/q)",
      all(sp.simplify(a_from_Lambda[n] - a(n)) == 0 for n in range(ORDER - 1)))
check("a_{-1} = coeff_0(1/q) = 1", a(-1) == 1)
check("a_n = 0 for n < -1", a(-2) == 0 and a(-5) == 0)
check("H^[4] subdiagonal is 1 (uniformity of a_{-1})",
      all(hess(a, 4)[i + 1, i] == 1 for i in range(3)))
check("H^[4] is zero strictly below the subdiagonal",
      all(hess(a, 4)[i, j] == 0 for i in range(4) for j in range(4) if j + 1 < i))

# --------------------------------------------------------------------------- B, C, D
print("\n" + "=" * 78)
print("B/C/D  recurrence, minor evaluation, generating function")
print("=" * 78)

MMAX = 6
phis = [phi(a, m) for m in range(MMAX + 1)]


def G(i, j):
    return (p if i == j else sp.Integer(0)) - a(j - i)


for m in range(MMAX):
    rhs = sp.expand(sum(G(i, m) * phis[i] for i in range(m + 1)))
    check(f"B m={m}: phi_{m + 1} = sum_i G(i,m) phi_i", sp.expand(phis[m + 1] - rhs) == 0)

for m in range(MMAX):
    rhs = sp.expand(p * phis[m] - sum(a(m - i) * phis[i] for i in range(m + 1)))
    check(f"B' m={m}: phi_{m + 1} = p phi_m - sum_i a_{{m-i}} phi_i",
          sp.expand(phis[m + 1] - rhs) == 0)

# C: minor of (p Id_{m} - H^{[m]}) deleting row i and the last column
for m in range(1, MMAX + 1):
    M = p * sp.eye(m) - hess(a, m)
    for i in range(m):
        rows = [rr for rr in range(m) if rr != i]
        cols = list(range(m - 1))
        minor = sp.expand(M[rows, cols].det()) if m > 1 else sp.Integer(1)
        want = sp.expand((-1) ** (m - 1 - i) * phis[i])
        check(f"C m={m}, skip row {i}: minor = (-1)^{m - 1 - i} phi_{i}",
              sp.expand(minor - want) == 0)

# D: (sum phi_m x^m)(r - p x) = 1 to order MMAX
Phi = sum(phis[m] * x ** m for m in range(MMAX + 1))
rser = sum(rgen[k] * x ** k for k in range(MMAX + 1))
prod = sp.Poly(sp.expand(Phi * (rser - p * x)), x)
check("D: coeff_0 of Phi*(r - p x) is 1", sp.expand(prod.coeff_monomial(x ** 0) - 1) == 0)
check("D: coeff_n of Phi*(r - p x) is 0 for 1 <= n <= MMAX",
      all(sp.expand(prod.coeff_monomial(x ** n)) == 0 for n in range(1, MMAX + 1)))

# --------------------------------------------------------------------------- E
print("\n" + "=" * 78)
print("E  Witness symbol  f(t) = (1-t)/((1+t)(1+2t))  of prop:Jacobi-no-go")
print("=" * 78)

f = (1 - t) / ((1 + t) * (1 + 2 * t))
d1 = -sp.diff(f, t).subs(t, 0)
check("d1 = -f'(0) = 4", d1 == 4)
h = sp.together(1 - f)
hhat_ex = sp.simplify(h.subs(t, x / d1))
check("hhat(x) = h(x/d1) = x(x+8)/((x+2)(x+4))",
      sp.simplify(hhat_ex - x * (x + 8) / ((x + 2) * (x + 4))) == 0)
check("hhat = x + O(x^2)", sp.limit(hhat_ex / x, x, 0) == 1)

q_ex = sp.simplify(hhat_ex / x)
check("q = (x+8)/(x^2+6x+8)", sp.simplify(q_ex - (x + 8) / (x ** 2 + 6 * x + 8)) == 0)
check("q*(x^2+6x+8) = x+8", sp.simplify(q_ex * (x ** 2 + 6 * x + 8) - (x + 8)) == 0)

r_ex_expr = sp.simplify(1 / q_ex)
check("r = (x^2+6x+8)/(x+8)", sp.simplify(r_ex_expr - (x ** 2 + 6 * x + 8) / (x + 8)) == 0)
check("r*(x+8) = x^2+6x+8", sp.simplify(r_ex_expr * (x + 8) - (x ** 2 + 6 * x + 8)) == 0)

rc = series_coeffs(r_ex_expr, x, 6)
want_r = [sp.Integer(1), sp.Rational(5, 8), sp.Rational(3, 64),
          sp.Rational(-3, 512), sp.Rational(3, 4096)]
check("coeff_0..4 of r = 1, 5/8, 3/64, -3/512, 3/4096",
      all(rc[k] == want_r[k] for k in range(5)),
      f"got {[str(c) for c in rc[:5]]}")

a_ex = a_of(rc)
check("a_{-1}=1, a_0=5/8, a_1=3/64, a_2=-3/512, a_3=3/4096",
      (a_ex(-1) == 1 and a_ex(0) == sp.Rational(5, 8) and a_ex(1) == sp.Rational(3, 64)
       and a_ex(2) == sp.Rational(-3, 512) and a_ex(3) == sp.Rational(3, 4096)))

paperQ = {
    1: sp.Integer(1),
    2: p - sp.Rational(5, 8),
    3: p ** 2 - sp.Rational(5, 4) * p + sp.Rational(11, 32),
    4: p ** 3 - sp.Rational(15, 8) * p ** 2 + sp.Rational(69, 64) * p - sp.Rational(23, 128),
}
for m in range(4):
    got = phi(a_ex, m)
    check(f"E Q_{m + 1} = det(p Id_{m} - H^[{m}]) equals the paper's polynomial",
          sp.expand(got - paperQ[m + 1]) == 0, f"got {sp.expand(got)}")

# --------------------------------------------------------------------------- F
print("\n" + "=" * 78)
print("F  Edrei duality  eq:operator-duality")
print("=" * 78)

# f^dual(t) = 1/f(-t); in normalized variables  1 - hhat^dual(x) = 1/(1 - hhat(-x)).
hhat_dual = sp.simplify(1 - 1 / (1 - hhat_ex.subs(x, -x)))
check("hhat^dual = 1 - 1/(1 - hhat(-x)) has hhat^dual = x + O(x^2)",
      sp.limit(hhat_dual / x, x, 0) == 1)
check("d1 is unchanged by the reflection (normalized form)",
      sp.limit(hhat_dual / x, x, 0) == sp.limit(hhat_ex / x, x, 0))

q_dual = sp.simplify(hhat_dual / x)
r_dual_expr = sp.simplify(1 / q_dual)
check("r^dual(x) = r(-x) + x",
      sp.simplify(r_dual_expr - (r_ex_expr.subs(x, -x) + x)) == 0)

rcd = series_coeffs(r_dual_expr, x, 6)
a_dual = a_of(rcd)
check("a_{-1}^dual = 1", a_dual(-1) == 1)
check("a_0^dual = 1 - a_0", a_dual(0) == 1 - a_ex(0))
check("a_n^dual = (-1)^{n+1} a_n for 1 <= n <= 4",
      all(a_dual(n) == (-1) ** (n + 1) * a_ex(n) for n in range(1, 5)))

# matrix identity, entrywise, including the subdiagonal
for m in range(1, 7):
    E = sp.diag(*[(-1) ** i for i in range(m)])
    lhs = hess(a_dual, m)
    rhs = sp.eye(m) - E * hess(a_ex, m) * E
    check(f"F m={m}: H^[{m}]_dual = Id - E H^[{m}] E", sp.expand(lhs - rhs) == sp.zeros(m, m))
    check(f"F m={m}: subdiagonal of Id - E H E is 1",
          all(rhs[i + 1, i] == 1 for i in range(m - 1)))
if True:
    m = 4
    E = sp.diag(*[(-1) ** i for i in range(m)])
    rhs = sp.eye(m) - E * hess(a_ex, m) * E
    check("F n=1 entry: (Id - E H E)_{0,1} = a_1 = a_1^dual",
          rhs[0, 1] == a_ex(1) and a_dual(1) == a_ex(1))

# the duality also holds for the generic symbol, not just the witness
Lg = sp.series(1 / (x * qgen), x, 0, 8).removeO()
rg_dual = [(-1) ** k * rgen[k] + (1 if k == 1 else 0) for k in range(len(rgen))]
ag = a_of(rgen)
agd = a_of(rg_dual)
check("F generic: a_0^dual = 1 - a_0 and a_n^dual = (-1)^{n+1} a_n",
      agd(0) == 1 - ag(0) and all(sp.simplify(agd(n) - (-1) ** (n + 1) * ag(n)) == 0
                                  for n in range(1, 6)))
for m in range(1, 6):
    E = sp.diag(*[(-1) ** i for i in range(m)])
    check(f"F generic m={m}: H^[{m}]_dual = Id - E H^[{m}] E",
          sp.expand(hess(agd, m) - (sp.eye(m) - E * hess(ag, m) * E)) == sp.zeros(m, m))

# --------------------------------------------------------------------------- G
print("\n" + "=" * 78)
print("G  Finite-order recurrence for a rational symbol")
print("=" * 78)

# r a polynomial of degree K+1 = 3, so a_j = 0 for j > K = 2
K = 2
rpoly = [sp.Integer(1), sp.Rational(2, 3), sp.Rational(-1, 5), sp.Rational(7, 2)]
ap = a_of(rpoly)
check(f"a_j = 0 for j > K={K}", all(ap(j) == 0 for j in range(K + 1, K + 6)))
phip = [phi(ap, m) for m in range(12)]
for mm in range(8):
    lhs = phip[mm + K + 1]
    rhs = sp.expand(p * phip[mm + K] - sum(ap(K - u) * phip[mm + u] for u in range(K + 1)))
    check(f"G m={mm}: phi_{{m+K+1}} = p phi_{{m+K}} - sum_u a_{{K-u}} phi_{{m+u}}",
          sp.expand(lhs - rhs) == 0)
check("G order is K+1 = deg(r), not deg(r)+1",
      sp.Poly(sum(rpoly[k] * x ** k for k in range(len(rpoly))), x).degree() == K + 1)

# --------------------------------------------------------------------------- H
print("\n" + "=" * 78)
print("H  Pole-free generating function  sum_m phi_m x^m = q/(1 - p x q)")
print("=" * 78)

GF = sp.series(qgen / (1 - p * x * qgen), x, 0, MMAX + 1).removeO()
GFP = sp.Poly(sp.expand(GF), x)
for m in range(MMAX + 1):
    check(f"H m={m}: coeff_{m} of q/(1 - p x q) = phi_{m}",
          sp.expand(GFP.coeff_monomial(x ** m) - phis[m]) == 0)
check("H: q/(1 - p x q) = 1/(x(Lambda - p)), the paper's form with the pole visible",
      sp.simplify(qgen / (1 - p * x * qgen) - 1 / (x * (1 / (x * qgen) - p))) == 0)

# --------------------------------------------------------------------------- I
print("\n" + "=" * 78)
print("I  hhat^dual = 1 - 1/(1 - hhat(-x))  derived from  f^dual(t) = 1/f(-t)")
print("=" * 78)

Fnorm = sp.simplify(f.subs(t, x / d1))                 # F(x) = f(x/d1)
Gnorm = sp.simplify(1 / Fnorm.subs(x, -x))             # G(x) = f^dual(x/d1) = 1/F(-x)
check("I: G(x) F(-x) = 1", sp.simplify(Gnorm * Fnorm.subs(x, -x) - 1) == 0)
check("I: 1 - F = hhat (the normalized germ)", sp.simplify((1 - Fnorm) - hhat_ex) == 0)
check("I: coeff_1(G) = coeff_1(F), so d1^dual = d1",
      series_coeffs(Gnorm, x, 2)[1] == series_coeffs(Fnorm, x, 2)[1])
check("I: 1 - G = 1 - 1/(1 - hhat(-x)) = hhat^dual",
      sp.simplify((1 - Gnorm) - hhat_dual) == 0)
check("I: 1 - hhat(-x) = F(-x)", sp.simplify((1 - hhat_ex.subs(x, -x)) - Fnorm.subs(x, -x)) == 0)
# the reflected datum satisfies the same relation hhat^dual * r^dual = x
check("I: hhat^dual * r^dual = x",
      sp.simplify(hhat_dual * (r_ex_expr.subs(x, -x) + x) - x) == 0)

# --------------------------------------------------------------------------- J
print("\n" + "=" * 78)
print("J  Order of the recurrence:  r = 1 + a x  gives  phi_m = (p - a)^m")
print("=" * 78)

asym = sp.Symbol('a')
alin = a_of([sp.Integer(1), asym])
check("J: a_0 = a and a_j = 0 for j >= 1",
      alin(0) == asym and all(alin(j) == 0 for j in range(1, 5)))
for m in range(6):
    check(f"J m={m}: phi_{m} = (p - a)^{m}",
          sp.expand(phi(alin, m) - (p - asym) ** m) == 0)
check("J: deg(1 + a x) = 1, and the recurrence phi_{m+1} = (p-a) phi_m has order 1",
      all(sp.expand(phi(alin, m + 1) - (p - asym) * phi(alin, m)) == 0 for m in range(6)))

# --------------------------------------------------------------------------- done
print("\n" + "=" * 78)
if FAIL:
    print(f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL))
    sys.exit(1)
print("ALL CHECKS PASSED")
