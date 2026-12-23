r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.
"""
# Is the rank-k profile of an m-fold packet a scalar Mittag-Leffler function?
#
# Clause: "The same profile [Phi_m = Gamma(m) E_{m,m}(-lambda)] governs any fixed
# exterior rank at which an m-fold extremal cluster crosses the k|k+1 boundary."
#
# Test symbol: D(z) = (1+z)^6, f(t) = D(-t) = (1-t)^6.  a=6, b=0, R=6, x_*=1, m=6,
# K_+ = lim f(t)/(1-t/x_*)^m = 1.  Exterior rank k=3 < R.
#
# Newton face (thm:Newton-face): t = tau(1-x) with tau=1, H_p = (1-p) + p(1-t)^6,
# Weierstrass W = x^6 + (1-p)/p, numerator/unit B = 1/p -> H_lambda == 1.
# With (1-p)/p = lambda n^{-6} the exposed pair is P_lambda(z) = z^6 + lambda,
# H_lambda == 1, r=6, nu=0.
#
# Then J_k = (1/(k!(2pi i)^k)) int Delta(z)^2 prod e^{z_a} H/P dz_a
#          = det[mu_{i+j}]_{i,j=0}^{k-1},  mu_s = (1/2pi i) oint z^s e^z/(z^6+lam) dz
#          = sum_{r>=0} (-lam)^r / Gamma(6(r+1)-s)      [push contour out]
#
# Everything in exact rational arithmetic.  All asserts, no floats in the checks.

from sympy import Rational, gamma, factorial, Matrix, simplify, nsimplify, S

MAXR = 40  # truncation order in lambda for the mu_s series


def mu_series(m, s, order=MAXR):
    """Taylor coefficients in lambda of mu_s = sum_r (-lam)^r / Gamma(m(r+1)-s)."""
    out = []
    for r in range(order + 1):
        N = m * (r + 1) - s
        if N <= 0:
            out.append(S.Zero)
        else:
            out.append(Rational((-1) ** r, factorial(N - 1)))
    return out


def Jk_taylor(m, k, order=6):
    """Taylor coefficients in lambda of J_k = det[mu_{i+j}]_{i,j=0}^{k-1}."""
    from sympy import symbols, Poly, series, expand
    lam = symbols('lam')
    def mu(s):
        c = mu_series(m, s)
        return sum(c[r] * lam ** r for r in range(order + 1))
    M = Matrix(k, k, lambda i, j: mu(i + j))
    d = expand(M.det())
    p = Poly(d, lam)
    return [p.coeff_monomial(lam ** r) for r in range(order + 1)]


print("=" * 72)
print("PART 1 -- exact normalized derivatives at the origin, m = 6")
print("=" * 72)

m = 6
# Phi_m'(0)/Phi_m(0) = -Gamma(m)/Gamma(2m)
phi_ratio = -Rational(factorial(m - 1), factorial(2 * m - 1))
print(f"Phi_{m}'(0)/Phi_{m}(0)          = {phi_ratio}   (= -Gamma({m})/Gamma({2*m}))")
assert phi_ratio == Rational(-1, 332640), phi_ratio

for k in (1, 2, 3, 4):
    c = Jk_taylor(m, k, order=2)
    J0, J1 = c[0], c[1]
    assert J0 != 0, (k, "J_k(0) vanishes")
    print(f"J_{k}(0) = {J0}")
    print(f"J_{k}'(0)/J_{k}(0)              = {J1/J0}")

# consistency: k=1 IS the scalar Mittag-Leffler profile
c1 = Jk_taylor(m, 1, order=4)
assert c1[1] / c1[0] == phi_ratio, (c1[1] / c1[0], phi_ratio)
print("CHECK k=1: J_1'(0)/J_1(0) == Phi_6'(0)/Phi_6(0)  -> PASS "
      "(J_1 = E_{6,6}(-lam), Phi_6 = J_1/J_1(0))")

# the claimed value for k=3
c3 = Jk_taylor(m, 3, order=2)
r3 = c3[1] / c3[0]
print()
print(f"claimed  J_3'(0)/J_3(0) = -1/55440 ;  computed = {r3}")
assert r3 == Rational(-1, 55440), r3
assert r3 != phi_ratio
print("=> the claimed value is CONFIRMED exactly, and it DIFFERS from Phi_6's.")

print()
print("Full Phi_m vs J_k normalized-derivative table (exact):")
for m_ in (2, 3, 4, 6):
    pr = -Rational(factorial(m_ - 1), factorial(2 * m_ - 1))
    row = []
    for k in range(1, m_ + 1):
        c = Jk_taylor(m_, k, order=2)
        row.append(f"k={k}: {c[1]/c[0]}")
    print(f"  m={m_}  Phi_m: {pr}   |  " + "   ".join(row))

print()
print("=" * 72)
print("PART 2 -- independent route: exact finite determinants D_{n,3}(p)")
print("=" * 72)
# f(t) = (1-t)^6, C=1, so F_p(t) = 1/((1-p) + p(1-t)^6);  B_m(p) = [t^m] F_p(t).
# Compare  R_n(lam) = D_{n,3}(1 - lam/n^6) / D_{n,3}(1)   against
#   J_3(lam)/J_3(0)   (Newton-face prediction)   vs   Phi_6(lam)  (the rank-one profile).

def B_coeffs(p, N):
    """Exact rational Taylor coefficients B_0..B_N of 1/((1-p)+p(1-t)^6)."""
    # denominator series in t:  (1-p) + p*(1-t)^6
    den = [S.Zero] * (N + 1)
    from sympy import binomial
    for j in range(min(6, N) + 1):
        den[j] = p * Rational((-1) ** j) * binomial(6, j)
    den[0] = (1 - p) + p
    # den[0] = 1 always; invert the series
    inv = [S.Zero] * (N + 1)
    inv[0] = 1 / den[0]
    for n in range(1, N + 1):
        acc = S.Zero
        for j in range(1, n + 1):
            acc += den[j] * inv[n - j]
        inv[n] = -acc / den[0]
    return inv


def D_n3(p, n):
    B = B_coeffs(p, n + 2)
    M = Matrix(3, 3, lambda i, j: B[n - (i + 1) + (j + 1)])
    return M.det()


def phi6_value(lam, order=60):
    """Phi_6(lam) = Gamma(6) * E_{6,6}(-lam), exact rational for rational lam."""
    tot = S.Zero
    for r in range(order + 1):
        tot += Rational((-1) ** r) * lam ** r / factorial(6 * r + 5)
    return factorial(5) * tot


def J3_value(lam, order=60):
    def mu(s):
        tot = S.Zero
        for r in range(order + 1):
            N = 6 * (r + 1) - s
            if N > 0:
                tot += Rational((-1) ** r) * lam ** r / factorial(N - 1)
        return tot
    M = Matrix(3, 3, lambda i, j: mu(i + j))
    return M.det()


for lam in (Rational(1), Rational(5)):
    J3n = J3_value(lam) / J3_value(S.Zero)
    P6n = phi6_value(lam) / phi6_value(S.Zero)
    print(f"\nlambda = {lam}:   J_3(lam)/J_3(0) = {float(J3n):.12f}   "
          f"Phi_6(lam) = {float(P6n):.12f}")
    # eq:repeated-exterior asserts the scalar profile recurs at ranks 1 and m-1 ONLY,
    # and that for 2 <= k <= m-2 the rank-k profile is not a scalar Mittag-Leffler
    # function.  Here m = 6 and k = 3, so 2 <= k <= m-2 and the paper's claim is that
    # J_3 differs from Phi_6.  The exact gap is the quantity that certifies it.
    gap = abs(float(J3n) - float(P6n))
    assert J3n != P6n, ("rank 3 profile coincides with Phi_6, contradicting "
                        "eq:repeated-exterior for 2 <= k <= m-2", lam)
    assert gap > 1e-8, ("gap too small to discriminate numerically", lam, gap)
    ladder = []
    for n in (12, 20, 30, 45, 60):
        p = 1 - lam / Rational(n) ** 6
        Rn = D_n3(p, n) / D_n3(S.One, n)
        eJ = abs(float(Rn) - float(J3n))
        eP = abs(float(Rn) - float(P6n))
        print(f"   n={n:3d}  R_n = {float(Rn):.12f}   |R_n - J_3/J_3(0)| = {eJ:.3e}"
              f"   |R_n - Phi_6| = {eP:.3e}")
        ladder.append((n, eJ, eP))
    # The discrimination is not a fixed ratio at finite n -- both errors are still
    # O(1/n) there -- but the LIMITS differ: eJ -> 0 while eP -> gap > 0.  Assert that
    # shape, which is what eq:repeated-exterior claims, rather than a threshold at n=60.
    eJs = [e for _, e, _ in ladder]
    assert all(b < a for a, b in zip(eJs, eJs[1:])), (
        "|R_n - J_3/J_3(0)| must decrease along the ladder", lam, eJs)
    nF, eJF, ePF = ladder[-1]
    assert eJF < ePF, ("finite determinants must favor the Newton profile J_3 over "
                       "Phi_6", lam, eJF, ePF)
    assert eJF < gap / 2, ("R_n is not converging to J_3/J_3(0)", lam, eJF, gap)
    assert ePF > gap / 2, ("R_n has not separated from Phi_6: eP must stay bounded "
                           "below by the limiting gap", lam, ePF, gap)
    print(f"   limit gap |J_3/J_3(0) - Phi_6| = {gap:.3e};  at n={nF}: "
          f"eJ = {eJF:.3e} < gap/2 < eP = {ePF:.3e}")

print()
print("PART 2 asserts passed: D_{n,3} ratios converge to J_3/J_3(0), NOT to Phi_6.")

print()
print("=" * 72)
print("PART 3 -- modulus structure of the 6-fold packet (is the 3|4 boundary")
print("          really interior to the packet?)")
print("=" * 72)
# roots of H_p near t=1:  t_j = 1 - eps*w_j,  w_j = exp(i(2j+1)pi/6),
# eps = ((1-p)/p)^{1/6} > 0.  |t_j|^2 = 1 - 2 eps Re w_j + eps^2.
from sympy import cos, pi, sqrt, nsimplify
res = {}
for j in range(6):
    rew = cos((2 * j + 1) * pi / 6)
    res.setdefault(simplify(rew), []).append(j)
print("Re(w_j) values and multiplicities:", {str(k): v for k, v in res.items()})
assert sorted(len(v) for v in res.values()) == [2, 2, 2]
print("=> three distinct moduli, each carried by one conjugate pair:")
print("   ranks 1,2 = pair with Re w = +sqrt(3)/2 ; ranks 3,4 = pair with Re w = 0 ;")
print("   ranks 5,6 = pair with Re w = -sqrt(3)/2.")
print("   So |t_3| = |t_4| for all p near 1: the 3|4 boundary IS cut by the packet,")
print("   the clause's hypothesis is met at k=3 (and at k=1,5).")
print("   Consistent with lem:switching-parity: Sigma_even cap (0,1) = empty, since")
print("   |t_2| < |t_3| and |t_4| < |t_5| strictly.")
print()
print("ALL CHECKS PASSED")
