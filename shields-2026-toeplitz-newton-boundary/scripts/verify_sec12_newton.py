#!/usr/bin/env python3
r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.

Adversarial verification of Section 3 ("Finite Newton-face classification of
local profiles") of shields-2026-exterior-spectral-edrei-hierarchies.tex,
together with Appendix A (app:Newton-proof).

Claims verified (task labels D1..D3):

  D1  thm:ML-spectrum   -- Phi_m(lambda) = Gamma(m) E_{m,m}(-lambda)
        (a) = 0F_{m-1}(; 1+1/m,...,2-1/m ; -lambda/m^m)         [sympy exact + mpmath]
        (b) Phi_2 = sinc sqrt(lambda), zeros pi^2 j^2            [exact]
        (c) e_j(1/w) = Gamma(m)/Gamma((j+1)m)                    [numeric]
        (d) root-of-unity representation eq:root-unity-ML        [series identity]
        (e) zero asymptotic eq:ML-zero-asymptotic               [fit]
        (f) Laguerre-Polya: zeros real & positive               [numeric]

  D2  cor:two-factor-crossover -- Phi_sigma(u), zeros sigma^2+pi^2 j^2

  D3  thm:Newton-face + cor:Newton-strata
        (a) canonical strata J_1 = named special function       [residue vs series]
            *** DISCREPANCY: middle row carries a spurious Gamma(m) ***
        (b) J_k exterior integral finite/real, collisions removable
        (c) forward asymptotic eq:Newton-scalar (rate check)

Discipline: sympy exact for identities; mpmath mp.dps=50 for numerics; every
check an assert with explicit tolerance; nonzero exit on failure.
"""

import sys
import itertools
from mpmath import mp, mpf, mpc, pi, e, exp, sin, sinh, sqrt, gamma, fabs
from mpmath import polyroots, findroot, nsum, inf, sign
import sympy as sp

mp.dps = 50
TOL = mpf(10) ** (-30)      # tight tolerance for exact-ish identities
NTOL = mpf(10) ** (-12)     # looser tolerance for fitted / summed numerics

failures = []


def check(name, cond, detail=""):
    status = "ok" if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        failures.append(name)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def E_mm(m, x):
    """Mittag-Leffler E_{m,m}(x) = sum_j x^j / Gamma(m j + m), stable for |x| small."""
    return nsum(lambda j: x ** j / gamma(m * j + m), [0, inf])


def Phi_m_series(m, lam):
    """Phi_m(lambda) = Gamma(m) E_{m,m}(-lambda) via direct series (stable for moderate lam)."""
    return gamma(m) * E_mm(m, -lam)


def omega(m, nu):
    """omega_nu = exp((2 nu + 1) pi i / m)  -- m-th roots of -1."""
    return exp(mpc(0, 1) * (2 * nu + 1) * pi / m)


def g_sum(m, s):
    """g(s) = sum_{nu=0}^{m-1} omega_nu exp(s omega_nu).  Real for real s.
    Phi_m(s^m) = -(Gamma(m)/m) s^{1-m} g(s)."""
    tot = mpc(0)
    for nu in range(m):
        w = omega(m, nu)
        tot += w * exp(s * w)
    return tot


def Phi_m_rootunity(m, s):
    """RHS of eq:root-unity-ML evaluated at argument s (so this equals Phi_m(s^m))."""
    return -(gamma(m) / m) * s ** (1 - m) * g_sum(m, s)


def J1_residues(coeffs, H=None):
    """J_1 = (1/2pi i) oint e^z H(z)/P(z) dz  =  sum_{rho: P(rho)=0} e^rho H(rho)/P'(rho).
    coeffs: list of P coefficients, highest degree first (numpy/mpmath convention).
    H: optional callable; default H=1."""
    roots = polyroots(coeffs, maxsteps=200, extraprec=200)
    # derivative coefficients
    deg = len(coeffs) - 1
    dcoeffs = [coeffs[i] * (deg - i) for i in range(deg)]  # P'
    def Pprime(z):
        return mp.polyval(dcoeffs, z)
    tot = mpc(0)
    for r in roots:
        h = mpf(1) if H is None else H(r)
        tot += exp(r) * h / Pprime(r)
    return tot, roots


def Jk_subsets(coeffs, k, H=None):
    """J_k = sum_{|I|=k} Delta(rho_I)^2 prod_{i in I} e^{rho_i} H(rho_i)/P'(rho_i),
    the residue evaluation of the k-fold Andreief/Vandermonde contour integral
    eq:Jk-Newton.  Requires P to have distinct roots (generic parameter)."""
    roots = polyroots(coeffs, maxsteps=200, extraprec=200)
    deg = len(coeffs) - 1
    dcoeffs = [coeffs[i] * (deg - i) for i in range(deg)]
    def Pprime(z):
        return mp.polyval(dcoeffs, z)
    weights = []
    for r in roots:
        h = mpf(1) if H is None else H(r)
        weights.append(exp(r) * h / Pprime(r))
    tot = mpc(0)
    for idx in itertools.combinations(range(len(roots)), k):
        van2 = mpc(1)
        for a in range(k):
            for b in range(a + 1, k):
                van2 *= (roots[idx[b]] - roots[idx[a]]) ** 2
        prod = mpc(1)
        for a in idx:
            prod *= weights[a]
        tot += van2 * prod
    return tot


# ===========================================================================
print("=" * 72)
print("D1  thm:ML-spectrum")
print("=" * 72)

# --- D1(a) hypergeometric identity: EXACT rational coefficient match ---------
print("\nD1(a)  Phi_m = 0F_{m-1}(; 1+1/m,...,2-1/m ; -lambda/m^m)  [sympy exact]")
for m in [2, 3, 4, 5]:
    lam = sp.symbols('lam')
    ok = True
    JMAX = 9
    for j in range(JMAX):
        # coeff of lam^j in Phi_m = Gamma(m)*(-1)^j/Gamma(mj+m) = (m-1)! (-1)^j /(mj+m-1)!
        c_phi = sp.Rational((-1) ** j) * sp.factorial(m - 1) / sp.factorial(m * j + m - 1)
        # coeff of lam^j in 0F_{m-1}(; {1+r/m}; -lam/m^m)
        #   = (-1/m^m)^j / ( j! * prod_{r=1}^{m-1} (1+r/m)_j )
        denomprod = sp.Integer(1)
        for r in range(1, m):
            poch = sp.Integer(1)
            for i in range(j):
                poch *= (sp.Rational(1) + sp.Rational(r, m) + i)
            denomprod *= poch
        c_hyp = sp.Rational((-1) ** j, (m ** m) ** j) / (sp.factorial(j) * denomprod)
        if sp.simplify(c_phi - c_hyp) != 0:
            ok = False
            break
    check(f"m={m}: Taylor coeffs match to order {JMAX-1}", ok)

# numeric cross-check via mpmath.hyper
print("\nD1(a')  numeric cross-check  Phi_m(lam) == 0F_{m-1}(...) via mpmath.hyper")
for m in [2, 3, 4, 5]:
    bs = [mpf(1) + mpf(r) / m for r in range(1, m)]
    for lam in [mpf('0.7'), mpf('3.3'), mpf('12.5')]:
        lhs = Phi_m_series(m, lam)
        rhs = mp.hyper([], bs, -lam / mpf(m) ** m)
        check(f"m={m}, lam={lam}: hyper", fabs(lhs - rhs) < NTOL,
              f"|diff|={float(fabs(lhs-rhs)):.2e}")

# --- D1(b) Phi_2 = sinc sqrt(lambda), zeros pi^2 j^2 -------------------------
print("\nD1(b)  Phi_2(lam) = sin(sqrt lam)/sqrt lam ; zeros pi^2 j^2")
for lam in [mpf('0.4'), mpf('2.0'), mpf('9.0'), mpf('30.0')]:
    lhs = Phi_m_series(2, lam)
    rhs = sin(sqrt(lam)) / sqrt(lam)
    check(f"lam={lam}: Phi_2 == sinc", fabs(lhs - rhs) < NTOL,
          f"|diff|={float(fabs(lhs-rhs)):.2e}")
for j in [1, 2, 3, 5]:
    w = pi ** 2 * j ** 2
    check(f"zero w_2,{j}=pi^2 {j}^2", fabs(Phi_m_series(2, w)) < mpf(10) ** (-8),
          f"|Phi_2(w)|={float(fabs(Phi_m_series(2,w))):.2e}")

# --- D1(d) root-of-unity representation --------------------------------------
print("\nD1(d)  eq:root-unity-ML  Phi_m(s^m) = -(Gamma(m)/m) s^{1-m} sum omega_nu e^{s omega_nu}")
for m in [2, 3, 4, 5]:
    for s in [mpf('0.5'), mpf('1.3'), mpf('2.1')]:
        lhs = Phi_m_series(m, s ** m)          # series in lambda = s^m
        rhs = Phi_m_rootunity(m, s)            # root-unity RHS
        check(f"m={m}, s={s}", fabs(lhs - rhs) < NTOL,
              f"|diff|={float(fabs(lhs-rhs)):.2e}, im(rhs)={float(mp.im(rhs)):.1e}")

# --- compute zeros via stable g(s) route, used for (c),(e),(f) ---------------
def ml_zeros(m, jmax):
    """Return [(s_j, w_{m,j})] real positive zeros of Phi_m, via g(s).
    g(s) grows like exp(s cos(pi/m)); divide it out so the root-finder sees an
    O(1) oscillatory function (same zeros)."""
    zeros = []
    c = pi / sin(pi / m)          # asymptotic slope of s_j
    cosr = mp.cos(pi / m)         # dominant growth rate
    from mpmath import cos as _cos  # noqa
    def gn(s):
        return mp.re(g_sum(m, s)) * exp(-s * cosr)
    for j in range(1, jmax + 1):
        s_guess = c * (mpf(j) + mpf(1) / 2 - mpf(1) / m)
        sroot = findroot(gn, s_guess)
        zeros.append((sroot, sroot ** m))
    return zeros

# --- D1(f) Laguerre-Polya: zeros real & positive -----------------------------
print("\nD1(f)  Laguerre-Polya support: computed zeros real, positive, increasing")
for m in [3, 4, 5]:
    zs = ml_zeros(m, 10)
    s_all = [z[0] for z in zs]
    w_all = [z[1] for z in zs]
    real_pos = all(s > 0 and fabs(mp.im(s)) < NTOL for s in s_all)
    incr = all(w_all[i] < w_all[i + 1] for i in range(len(w_all) - 1))
    # verify each is genuinely a zero of Phi_m via root-unity evaluation
    resid = max(fabs(Phi_m_rootunity(m, s)) for s in s_all)
    check(f"m={m}: zeros real & positive", real_pos)
    check(f"m={m}: zeros strictly increasing", incr)
    check(f"m={m}: Phi_m vanishes at computed zeros", resid < mpf(10) ** (-20),
          f"max|Phi_m|={float(resid):.2e}")

# --- D1(c) sum rules e_j(1/w) = Gamma(m)/Gamma((j+1)m) -----------------------
# Power sums p_k = sum_j w_j^{-k}.  Compute N exact zeros, then correct the tail
# analytically: for j>N the zeros equal (c(j+delta))^m to exponential accuracy,
# so sum_{j>N} w_j^{-k} = c^{-mk} zeta(mk, N+1+delta) (Hurwitz zeta).
print("\nD1(c)  e_j(1/w_m,.) = Gamma(m)/Gamma((j+1)m)  [numeric zeros + Hurwitz tail]")
for m in [2, 3, 4]:
    NZ = 30
    zs = ml_zeros(m, NZ)
    c = pi / sin(pi / m)
    delta = mpf(1) / 2 - mpf(1) / m
    def powersum(k):
        head = sum(1 / z[1] ** k for z in zs)
        tail = c ** (-m * k) * mp.zeta(m * k, NZ + 1 + delta)  # Hurwitz zeta
        return head + tail
    p1, p2, p3 = powersum(1), powersum(2), powersum(3)
    e1 = p1
    e2 = (e1 * p1 - p2) / 2
    e3 = (e2 * p1 - e1 * p2 + p3) / 3
    ecomp = [e1, e2, e3]
    for j in [1, 2, 3]:
        target = gamma(m) / gamma((j + 1) * m)
        rel = fabs(ecomp[j - 1] - target) / fabs(target)
        check(f"m={m}, e_{j}", rel < mpf(10) ** (-10),
              f"e_{j}={float(ecomp[j-1]):.12g} target={float(target):.12g} rel={float(rel):.2e}")

# --- D1(e) zero asymptotic eq:ML-zero-asymptotic -----------------------------
print("\nD1(e)  w_m,j^{1/m} = (pi/sin(pi/m))(j+1/2-1/m) + O(exp(-c j))")
for m in [3, 4, 5]:
    zs = ml_zeros(m, 14)
    slope_th = pi / sin(pi / m)
    intercept_th = slope_th * (mpf(1) / 2 - mpf(1) / m)
    # residual r_j = s_j - [slope_th*j + intercept_th], should decay exponentially
    resid = []
    for jdx, (s, w) in enumerate(zs, start=1):
        pred = slope_th * jdx + intercept_th
        resid.append(fabs(s - pred))
    # exponential decay: residual at j=14 much smaller than at j=3
    decay_ok = resid[-1] < resid[2] * mpf('1e-2') and resid[-1] < mpf('1e-6')
    # also fit slope from consecutive differences s_{j+1}-s_j -> slope_th
    diffs = [zs[i + 1][0] - zs[i][0] for i in range(len(zs) - 1)]
    slope_fit = diffs[-1]
    check(f"m={m}: slope pi/sin(pi/m)={float(slope_th):.6f}",
          fabs(slope_fit - slope_th) < mpf('1e-6'),
          f"fit={float(slope_fit):.8f}")
    # intercept from largest j
    intercept_fit = zs[-1][0] - slope_th * len(zs)
    check(f"m={m}: intercept (pi/sin)(1/2-1/m)={float(intercept_th):.6f}",
          fabs(intercept_fit - intercept_th) < mpf('1e-5'),
          f"fit={float(intercept_fit):.8f}")
    check(f"m={m}: residual decays exponentially", decay_ok,
          f"r_3={float(resid[2]):.2e} r_14={float(resid[-1]):.2e}")


# ===========================================================================
print("\n" + "=" * 72)
print("D2  cor:two-factor-crossover")
print("=" * 72)

# P_s(z) = (z+sigma)(z-sigma) = z^2 - sigma^2.
# E_s(u) = (1/2pi i) oint e^z/(z^2 - sigma^2 + u) dz = sinh(sqrt(sigma^2-u))/sqrt(sigma^2-u).
# Phi_sigma(u) = E_s(u)/E_s(0) = (sigma/sinh sigma) sinh(sqrt(sigma^2-u))/sqrt(sigma^2-u).
print("\nD2(a)  residue derivation  E_s(u) = sinh(sqrt(sigma^2-u))/sqrt(sigma^2-u)")
def Es_residue(sigma, u):
    # poles of 1/(z^2 - sigma^2 + u): z = +- sqrt(sigma^2 - u)
    a = sqrt(sigma ** 2 - u)  # may be complex
    # residues: e^{a}/(2a) + e^{-a}/(-2a) = sinh(a)/a
    return (exp(a) - exp(-a)) / (2 * a)

for sigma in [mpf('0.8'), mpf('1.5'), mpf('2.3')]:
    for u in [mpf('0.3'), mpf('1.1'), mpf('4.0'), mpf('-2.0')]:
        a = sqrt(sigma ** 2 - u)
        lhs = Es_residue(sigma, u)
        rhs = sinh(a) / a
        check(f"sigma={sigma}, u={u}: E_s residue == sinh form",
              fabs(lhs - rhs) < NTOL, f"|diff|={float(fabs(lhs-rhs)):.2e}")

print("\nD2(a')  E_s via direct polyroots residue sum matches closed form")
for sigma in [mpf('0.8'), mpf('1.5')]:
    for u in [mpf('0.3'), mpf('1.1'), mpf('4.0')]:
        # P(z)+u = z^2 - sigma^2 + u ; coeffs highest first: [1, 0, u - sigma^2]
        val, _ = J1_residues([mpf(1), mpf(0), u - sigma ** 2])
        clf = sinh(sqrt(sigma ** 2 - u)) / sqrt(sigma ** 2 - u)
        check(f"sigma={sigma}, u={u}: polyroots residue == closed form",
              fabs(val - clf) < NTOL, f"|diff|={float(fabs(val-clf)):.2e}")

print("\nD2(b)  Phi_sigma(u) = (sigma/sinh sigma) sinh(sqrt(sigma^2-u))/sqrt(sigma^2-u)")
def Phi_sigma(sigma, u):
    a = sqrt(sigma ** 2 - u)
    return (sigma / sinh(sigma)) * sinh(a) / a
for sigma in [mpf('0.8'), mpf('1.5'), mpf('2.3')]:
    for u in [mpf('0.3'), mpf('1.1'), mpf('4.0')]:
        lhs = Es_residue(sigma, u) / Es_residue(sigma, mpf(0))
        rhs = Phi_sigma(sigma, u)
        check(f"sigma={sigma}, u={u}: Phi = E_s(u)/E_s(0) matches paper formula",
              fabs(lhs - rhs) < NTOL, f"|diff|={float(fabs(lhs-rhs)):.2e}")

print("\nD2(c)  zeros u_j(sigma) = sigma^2 + pi^2 j^2")
for sigma in [mpf('0.8'), mpf('1.5'), mpf('2.3')]:
    for j in [1, 2, 3, 4]:
        uj = sigma ** 2 + pi ** 2 * j ** 2
        # at u_j, sqrt(sigma^2-u_j)= i*pi*j -> sinh(i pi j)=0
        val = Es_residue(sigma, uj)
        check(f"sigma={sigma}, j={j}: E_s(sigma^2+pi^2 j^2)=0",
              fabs(val) < mpf(10) ** (-10), f"|E_s|={float(fabs(val)):.2e}")

print("\nD2(d)  complete-coalescence limit Phi_0(u) = Phi_2(u) = sinc(sqrt u)")
for u in [mpf('0.4'), mpf('2.0'), mpf('9.0')]:
    # sigma -> 0 : Es_residue(0,u) = sinh(sqrt(-u))/sqrt(-u) = sin(sqrt u)/sqrt u
    val = Es_residue(mpf('1e-8'), u)  # near sigma=0 (bare E_s, unnormalized)
    ref = sin(sqrt(u)) / sqrt(u)
    check(f"u={u}: E_s(sigma->0) = sinc(sqrt u) = Phi_2 bare",
          fabs(val - ref) < mpf('1e-6'), f"|diff|={float(fabs(val-ref)):.2e}")


# ===========================================================================
print("\n" + "=" * 72)
print("D3  thm:Newton-face + cor:Newton-strata")
print("=" * 72)

# --- D3(a) canonical strata: J_1 residue vs named function -------------------
print("\nD3(a)  stratum P=z^2+kappa*lam  =>  J_1 = sinc(sqrt(kappa lam))")
for kappa in [mpf(1), mpf('0.5'), mpf(3)]:
    for lam in [mpf('0.6'), mpf('2.5'), mpf('7.0')]:
        a = kappa * lam
        val, _ = J1_residues([mpf(1), mpf(0), a])  # z^2 + a
        ref = sin(sqrt(a)) / sqrt(a)
        check(f"kappa={kappa}, lam={lam}: J_1 == sinc",
              fabs(val - ref) < NTOL, f"|diff|={float(fabs(val-ref)):.2e}")

print("\nD3(a)  stratum P=z^m+kappa*lam  =>  paper claims Gamma(m) E_{m,m}(-kappa lam)")
print("       ADVERSARIAL: bare J_1 actually equals E_{m,m}(-kappa lam) (NO Gamma(m)).")
disc_documented = True
for m in [3, 4, 5]:
    coeffs_base = [mpf(0)] * (m + 1)
    coeffs_base[0] = mpf(1)  # z^m
    for lam in [mpf('0.6'), mpf('2.5'), mpf('6.0')]:
        a = lam  # kappa=1
        coeffs = list(coeffs_base)
        coeffs[-1] = a
        val, _ = J1_residues(coeffs)
        e_bare = E_mm(m, -a)                 # correct bare value
        phi_paper = gamma(m) * e_bare        # what cor:Newton-strata literally writes
        # (i) bare J_1 == E_{m,m}(-a)  [CORRECT]
        check(f"m={m}, lam={lam}: J_1 == E_mm(-a)  (bare, correct)",
              fabs(val - e_bare) < NTOL, f"|diff|={float(fabs(val-e_bare)):.2e}")
        # (ii) bare J_1 != Gamma(m) E_{m,m}(-a) for m>=3  [documents discrepancy]
        gap = fabs(val - phi_paper)
        check(f"m={m}, lam={lam}: J_1 != Gamma(m)E_mm  (paper's literal RHS is off by Gamma(m))",
              gap > mpf('0.05'),
              f"J_1={float(mp.re(val)):.6g}, Gamma(m)E_mm={float(mp.re(phi_paper)):.6g}, gap={float(gap):.4g}")
        # (iii) normalized ratio J_1(lam)/J_1(0) == Phi_m(a)  [ratio-limit is correct]
        val0, _ = J1_residues(coeffs_base[:-1] + [mpf('1e-30')])  # a->0 proxy
        # better: J_1(0) = residue of e^z/z^m = 1/(m-1)! = E_mm(0)
        j1_zero = mpf(1) / gamma(m)  # = 1/(m-1)!
        ratio = val / j1_zero
        phi_true = Phi_m_series(m, a)  # = Gamma(m) E_mm(-a)
        check(f"m={m}, lam={lam}: J_1(lam)/J_1(0) == Phi_m(a)  (normalized limit correct)",
              fabs(ratio - phi_true) < NTOL, f"|diff|={float(fabs(ratio-phi_true)):.2e}")

print("\nD3(a)  stratum P=prod(z-s_nu)+u  =>  J_1 = E_s(u)  (bare)")
# s = (-sigma, sigma): matches D2 already; also a 3-point config
def poly_from_roots_plus_u(sroots, u):
    P = sp.prod([sp.Symbol('z') - sp.nsimplify(float(s)) for s in sroots])
    P = sp.expand(P)
    z = sp.Symbol('z')
    poly = sp.Poly(P + u, z)
    return [mpf(str(c)) for c in poly.all_coeffs()]
for sroots in [[mpf('-1'), mpf('1')], [mpf('-1'), mpf('0'), mpf('1')]]:
    for u in [mpf('0.5'), mpf('2.0')]:
        # build P(z)+u coefficients numerically
        z = sp.Symbol('z')
        P = sp.Integer(1)
        for s in sroots:
            P *= (z - sp.Rational(str(s)))
        poly = sp.Poly(sp.expand(P) + sp.Rational(str(u)), z)
        coeffs = [mpf(str(c)) for c in poly.all_coeffs()]
        val, _ = J1_residues(coeffs)
        # independent route: numeric contour-free residue via mp: sum e^rho/P'(rho)
        # (already what J1_residues does; cross-check with direct definition of E_s
        #  by high-accuracy contour quadrature)
        # contour: circle radius R around all roots
        rts = polyroots(coeffs)
        R = max(fabs(r) for r in rts) + 2
        def integrand(theta):
            zc = R * exp(mpc(0, 1) * theta)
            return exp(zc) / mp.polyval(coeffs, zc) * (mpc(0, 1) * zc)
        quad = mp.quad(integrand, [0, 2 * pi]) / (2 * pi * mpc(0, 1))
        check(f"s={[float(x) for x in sroots]}, u={u}: residue == contour quad",
              fabs(val - quad) < mpf('1e-20'), f"|diff|={float(fabs(val-quad)):.2e}")

# --- D3(b) J_k exterior integral: finite, real, collision-removable ----------
print("\nD3(b)  J_k exterior integral finite & real; squared Vandermonde removes collisions")
# k=2, P=z^2 - a^2 (m=2): analytic subset formula gives J_2 = -1 (constant in a)
print("  collision test 1: P=z^2-a^2, k=2  ->  J_2 = -1 (removable as a->0)")
for a in [mpf('1.0'), mpf('0.1'), mpf('1e-3'), mpf('1e-6')]:
    coeffs = [mpf(1), mpf(0), -a ** 2]
    J2 = Jk_subsets(coeffs, 2)
    check(f"a={a}: J_2 == -1 (finite through collision)",
          fabs(J2 - (-1)) < mpf('1e-20'), f"J_2={complex(J2)}")

# k=2 and k=3 for P=z^m+a (m>=k), finiteness + reality for real a
print("  P=z^m+a, real a>0: J_k finite and REAL for k<=m")
for m in [3, 4, 5]:
    for k in [1, 2, 3]:
        if k > m:
            continue
        for a in [mpf('0.7'), mpf('3.0')]:
            coeffs = [mpf(0)] * (m + 1)
            coeffs[0] = mpf(1)
            coeffs[-1] = a
            Jk = Jk_subsets(coeffs, k)
            finite = mp.isfinite(mp.re(Jk)) and mp.isfinite(mp.im(Jk))
            real = fabs(mp.im(Jk)) < mpf('1e-25')
            check(f"m={m}, k={k}, a={a}: J_k finite & real",
                  finite and real,
                  f"J_k={complex(Jk)}")

# collision through a->0 for J_2 with P=z^3+a: compare small-a residue sum to
# the direct multi-residue at the a=0 triple root (contour route).
print("  collision test 2: P=z^3+a, k=2, continuity as a->0 (contour vs subset)")
def Jk_contour(coeffs, k, R):
    """k-fold contour integral eq:Jk-Newton on circles of radius R (H=1)."""
    def one(zs):
        s = sum(zs)
        van2 = mpc(1)
        for a in range(k):
            for b in range(a + 1, k):
                van2 *= (zs[b] - zs[a]) ** 2
        prodP = mpc(1)
        for za in zs:
            prodP *= mp.polyval(coeffs, za)
        return exp(s) * van2 / prodP
    # nested quadrature over k circles
    def rec(fixed):
        if len(fixed) == k:
            jac = mpc(1)
            zs = []
            for th in fixed:
                zc = R * exp(mpc(0, 1) * th)
                zs.append(zc)
                jac *= (mpc(0, 1) * zc)
            return one(zs) * jac
        return mp.quad(lambda th: rec(fixed + [th]), [0, 2 * pi])
    val = rec([])
    return val / (sp.factorial(k) * (2 * pi * mpc(0, 1)) ** k)

for a in [mpf('0.5'), mpf('0.05')]:
    coeffs = [mpf(1), mpf(0), mpf(0), a]  # z^3 + a
    J2_sub = Jk_subsets(coeffs, 2)
    R = max(fabs(r) for r in polyroots(coeffs)) + 2
    J2_con = Jk_contour(coeffs, 2, R)
    check(f"a={a}: J_2 subset == contour",
          fabs(J2_sub - J2_con) < mpf('1e-15'),
          f"sub={complex(J2_sub)}, con={complex(J2_con)}")

# --- D3(c) forward asymptotic eq:Newton-scalar (rate check) ------------------
print("\nD3(c)  forward asymptotic: F(t,u)=1/((t/tau-1)^2+u), r=2, nu=0, H=1")
print("       c_n(lam/n^2) * tau^n / n  ->  J_1(lam) = sinc(sqrt lam), error O(1/n)")
tau = mpf('1.5')
def c_n_exact(n, u):
    # F = tau^2/((t-t_+)(t-t_-)), t_pm = tau(1 +/- i sqrt u)
    su = sqrt(u)
    tp = tau * (1 + mpc(0, 1) * su)
    tm = tau * (1 - mpc(0, 1) * su)
    # [t^n] 1/((t-tp)(t-tm)) = (tm^{-n-1} - tp^{-n-1})/(tp - tm)
    val = (tm ** (-n - 1) - tp ** (-n - 1)) / (tp - tm)
    return tau ** 2 * val

for lam in [mpf('1.0'), mpf('4.0'), mpf('9.0')]:
    target = sin(sqrt(lam)) / sqrt(lam)
    def approx_at(n):
        u = lam / mpf(n) ** 2
        return mp.re(c_n_exact(n, u) * tau ** n / mpf(n))  # /n^{r-nu-1}=n^1
    errs = []
    ns = [100, 200, 400, 800, 1600]
    for n in ns:
        errs.append(fabs(approx_at(n) - target))
    # convergence to sinc (bare fit)
    check(f"lam={lam}: c_n scaled -> sinc(sqrt lam)={float(target):.6f}",
          errs[-1] < mpf('3e-3'),
          f"n=1600 err={float(errs[-1]):.2e}")
    # rate: error ~ C/n, ratio halves as n doubles
    ratio = errs[-2] / errs[-1]
    check(f"lam={lam}: O(1/n) rate (err ratio ~2 as n doubles)",
          mpf('1.8') < ratio < mpf('2.2'),
          f"err(800)/err(1600)={float(ratio):.3f}")
    # Richardson: 2*approx(2n)-approx(n) removes the C/n term -> O(1/n^2)
    rich = 2 * approx_at(1600) - approx_at(800)
    check(f"lam={lam}: Richardson-extrapolated value == sinc (O(1/n^2))",
          fabs(rich - target) < mpf('1e-5'),
          f"|rich-target|={float(fabs(rich-target)):.2e}")

# independent low-n cross-check: closed form vs sympy Taylor coefficient
print("\nD3(c')  closed-form c_n vs sympy series coefficient (independent route)")
t, U = sp.symbols('t U')
tt = sp.Rational(3, 2)  # tau = 3/2
Fexpr = 1 / ((t / tt - 1) ** 2 + U)
for n in [3, 5, 8]:
    for uval in [sp.Rational(1, 10), sp.Rational(1, 3)]:
        ser = sp.series(Fexpr.subs(U, uval), t, 0, n + 1).removeO()
        cn_sym = sp.nsimplify(ser.coeff(t, n))
        cn_num = mpf(str(sp.N(cn_sym, 40)))
        cn_cf = mp.re(c_n_exact(n, mpf(str(uval))))
        check(f"n={n}, u={uval}: closed form == sympy coeff",
              fabs(cn_num - cn_cf) < mpf('1e-25'),
              f"|diff|={float(fabs(cn_num-cn_cf)):.2e}")


# --- D3(exterior) full Hankel determinant -> sigma_k * J_k -------------------
# eq:Newton-exterior with r=2, nu=0, k=2: det[c_{n-i+j}]_{2x2} = c_n^2 - c_{n+1}c_{n-1}
# should satisfy det * tau^{2n} -> sigma_2 * J_2(lambda), and for P=z^2+lambda
# the exposed-face profile has J_2 = -1 (computed by residues below).
print("\nD3(exterior)  det[c_{n-i+j}]_{2x2} * tau^{2n} -> sigma_2 * J_2,  J_2(z^2+lam)=-1")
# J_2 for P = z^2 + lam (single 2-subset): confirm it is -1 independent of lam
for lam in [mpf('1.0'), mpf('4.0'), mpf('9.0')]:
    J2face = Jk_subsets([mpf(1), mpf(0), lam], 2)
    check(f"lam={lam}: J_2(z^2+lam) == -1", fabs(J2face - (-1)) < mpf('1e-25'),
          f"J_2={complex(J2face)}")
def det_scaled(n, lam):
    u = lam / mpf(n) ** 2
    cn = mp.re(c_n_exact(n, u))
    cnm = mp.re(c_n_exact(n - 1, u))
    cnp = mp.re(c_n_exact(n + 1, u))
    return (cn ** 2 - cnp * cnm) * tau ** (2 * n)
for lam in [mpf('1.0'), mpf('4.0'), mpf('9.0')]:
    f4, f8, f16 = det_scaled(400, lam), det_scaled(800, lam), det_scaled(1600, lam)
    # target sigma_2 * J_2 = -1*(-1) = +1 ; approach is O(1/n)
    ratio = fabs(f4 - 1) / fabs(f8 - 1)
    rich = 2 * f16 - f8  # removes C/n -> O(1/n^2)
    check(f"lam={lam}: det*tau^(2n) O(1/n) rate toward +1",
          mpf('1.8') < ratio < mpf('2.2'),
          f"|f400-1|/|f800-1|={float(ratio):.3f}")
    check(f"lam={lam}: Richardson(det) == +1  (sigma_2=-1, J_2=-1)",
          fabs(rich - 1) < mpf('1e-4'),
          f"rich={float(rich):.8f}")

# ===========================================================================
print("\n" + "=" * 72)
if failures:
    print(f"FAILURES ({len(failures)}):")
    for f in failures:
        print("   -", f)
    print("=" * 72)
    sys.exit(1)
else:
    print("ALL CHECKS PASSED")
    print("=" * 72)
    sys.exit(0)
