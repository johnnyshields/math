r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.

Independent check of the two NEW claims that would enter the corrected
thm:repeated-factor clause.

Exposed face of an m-fold extremal packet: P_lambda(z) = z^m + lambda, H = 1.
Reversing Andreief, the rank-k Newton profile is
    J_k(lambda) = det[ mu_{i+j} ]_{i,j=0}^{k-1},
    mu_s(lambda) = (1/2 pi i) \oint z^s e^z/(z^m+lambda) dz
                 = sum_{r>=0} (-lambda)^r / Gamma(m(r+1)-s).

CLAIM 1 (the correction):  J_1/J_1(0) = Phi_m,  but J_k/J_k(0) != Phi_m for
                           2 <= k <= m-2.
CLAIM 2:         J_{m-1}/J_{m-1}(0) = Phi_m((-1)^m lambda).
CLAIM 3:         J_m is constant in lambda.

All exact: sympy Rational series in lambda.
"""
import sympy as sp

lam = sp.Symbol('lam')
ORD = 5   # match power series through lambda^ORD


def mu(s, m, order=ORD):
    return sp.Add(*[(-lam) ** r / sp.gamma(m * (r + 1) - s)
                    for r in range(order + 1)])


def Jk(k, m, order=ORD):
    M = sp.Matrix(k, k, lambda i, j: mu(i + j, m, order))
    d = sp.expand(M.det())
    return sp.Poly(sp.series(d, lam, 0, order + 1).removeO(), lam)


def Phi(m, arg, order=ORD):
    return sp.Add(*[sp.gamma(m) * (-arg) ** j / sp.gamma(m * j + m)
                    for j in range(order + 1)])


for m in range(2, 8):
    print("=" * 68)
    print(f"m = {m}")
    phi = sp.Poly(sp.expand(Phi(m, lam)), lam)
    phi_flip = sp.Poly(sp.expand(Phi(m, (-1) ** m * lam)), lam)
    for k in range(1, m + 1):
        J = Jk(k, m)
        c0 = J.coeff_monomial(1)
        if c0 == 0:
            print(f"  k={k}: J_k(0) = 0  (rank not supported)")
            continue
        R = sp.Poly(sp.expand(J.as_expr() / c0), lam)
        eq_phi = sp.simplify((R - phi).as_expr()) == 0
        eq_flip = sp.simplify((R - phi_flip).as_expr()) == 0
        const = all(R.coeff_monomial(lam ** j) == 0 for j in range(1, ORD + 1))
        d1 = sp.nsimplify(R.coeff_monomial(lam))
        tag = []
        if eq_phi:
            tag.append("= Phi_m")
        if eq_flip and not eq_phi:
            tag.append(f"= Phi_m((-1)^m lam)")
        if const:
            tag.append("CONSTANT in lam")
        print(f"  k={k}: J_k'(0)/J_k(0) = {d1}"
              f"{'   <-- ' + ', '.join(tag) if tag else ''}")
        if k == 1:
            assert eq_phi, f"CLAIM 1 base fails: J_1 != Phi_m at m={m}"
        if k == m - 1 and m >= 3:
            assert eq_flip, f"CLAIM 2 fails at m={m}"
        if k == m:
            assert const, f"CLAIM 3 fails at m={m}"
        if 2 <= k <= m - 2:
            assert not eq_phi, \
                f"CLAIM 1 refutation fails: J_{k} = Phi_m at m={m}"

print("=" * 68)
print("m=6, k=3, exact:")
J3 = Jk(3, 6)
print("  J_3'(0)/J_3(0) =", sp.nsimplify(J3.coeff_monomial(lam)
                                         / J3.coeff_monomial(1)))
print("  Phi_6'(0)/Phi_6(0) =", sp.nsimplify(-sp.gamma(6) / sp.gamma(12)))
print()
print("CLAIM 1 (J_1 = Phi_m; J_k != Phi_m for 2<=k<=m-2)  VERIFIED, m<=7")
print("CLAIM 2 (J_{m-1} = Phi_m((-1)^m lam))              VERIFIED, m<=7")
print("CLAIM 3 (J_m constant in lambda)                   VERIFIED, m<=7")
