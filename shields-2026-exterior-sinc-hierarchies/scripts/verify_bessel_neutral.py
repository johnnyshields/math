#!/usr/bin/env python3
r"""Paper Section 11 (Bessel and neutral models) and the main-hierarchy constants.

Symbolic identities (ODE, shift, harmonic-sum) use SymPy; Bessel-zero and
determinant numerics use mpmath at arbitrary precision (no float, no numpy,
no math in the checks -- float() appears only inside print()).

Verified labels / equations:

  * Corollary 40 (cor:0f1-hierarchy):
      (a) phi_a(t) = 0F1(;a;-t) = sum (-1)^j t^j/(j!(a)_j)
          = Gamma(a) t^{(1-a)/2} J_{a-1}(2 sqrt t)          (three routes converge)
      (b) tau_{a,r} = j_{a,2r-1}^2/4 is a negative critical point:
          phi_a'(tau)=0  <=>  J_a(j_{a,2r-1})=0, and
          phi_a'(t) = -Gamma(a) t^{-a/2} J_a(2 sqrt t)
      (c) ODE  t phi_a'' + a phi_a' + phi_a = 0  =>  phi_a''(tau) = -m/tau > 0
      (d) C_{a,r} = (pi^2/2) p^2 (-m) tau, cross-checked against the
          main-hierarchy form (pi^2/2) p^2 f''(tau) tau^2
      (e) beta_{a,1} = 1 + tau phi_a'''(tau)/(3 phi_a''(tau)) = (2-a)/3,
          from the differentiated ODE  tau phi_a''' = -(a+1) phi_a''  at a
          critical point (proved symbolically, checked numerically)
      (f) beta_{a,r} = 2r-1 - (a+1)/3 + 2 tau sum_{l=1}^{2r-2}(zeta_l-tau)^{-1};
          degree / simple-root / interlacing / largest-root->p_{a,r} claims for
          D_{n,2r-1}^{(a)}/p^{2r-1} at a=1/2 (exact) and a=1 (numeric), r=1,2;
          the r=2, a=1 shift beta_{1,2} recovered from a finite-n root fit and
          matched to the inner-pole closed form.
  * Bessel a=1 table (text after cor:0f1-hierarchy): all three rows p_{1,r},
    C_{1,r}, beta_{1,r} for r=1,2,3 to the printed digits, at half a unit in
    the last printed place, with beta_{1,1}=1/3 exact.
  * Corollary 41 (cor:neutral-staircase-global):
      - phi_{1/2}(t)=cos(2 sqrt t) and 1/(1-1/2+phi_{1/2}/2)=sec^2(sqrt t)
        (independent Bernoulli-number route for B_n^{(1/2)}(1/2))
      - level equation cos(2 sqrt t)=-cosh(2y), roots t_{j,+-}=(a_j+-iy)^2,
        moduli a_j^2+y^2
      - eq:neutral-staircase-tail, eq:neutral-staircase-quantile,
        eq:neutral-staircase-density (density = -d/dp tail via dp/dy=-2p tanh y)
      - eq:neutral-staircase-beta  beta^neu_{r,2r-1}=2r-3/2-(2r-1)H_{2r-2},
        via  tau_r f'''/(3 f'')=-1/2  and the harmonic-sum identity
        sum_{s<r} 1/(tau_s-tau_r) = -H_{2r-2}/((2r-1)pi^2)
      - eq:neutral-staircase-shift  1/2-rho^{(2r-1)}_{n,j}=j^2 C_r/(n+beta)^2
        by fitting largest zeros for r=1 (j=1,2,3) and r=2 (j=1)
  * Theorem 1 (thm:main-hierarchy) constants: C_r two-route identity, and
    cosine r=1,r=2 share endpoint 1/2 but have distinct C_r and distinct beta.

Run: python3 verify_bessel_neutral.py
"""
from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 50


# ---------------------------------------------------------------------------
# mpmath model helpers (phi_a and its Bessel forms)
# ---------------------------------------------------------------------------
def phi(a, t):
    r"""phi_a(t) = 0F1(;a;-t) via the confluent hypergeometric series."""
    return mp.hyp0f1(a, -t)


def phi_series(a, t, J=80):
    r"""phi_a(t) = sum_{j>=0} (-1)^j t^j / (j! (a)_j) (direct truncated series)."""
    poch = mp.mpf(1)
    total = mp.mpf(1)
    tpow = mp.mpf(1)
    for j in range(1, J):
        poch *= (a + j - 1)
        tpow *= t
        total += (-1) ** j * tpow / (mp.factorial(j) * poch)
    return total


def phi_bessel(a, t):
    r"""phi_a(t) = Gamma(a) t^{(1-a)/2} J_{a-1}(2 sqrt t)."""
    return mp.gamma(a) * t ** ((1 - a) / 2) * mp.besselj(a - 1, 2 * mp.sqrt(t))


def phi_prime_bessel(a, t):
    r"""phi_a'(t) = -Gamma(a) t^{-a/2} J_a(2 sqrt t)."""
    return -mp.gamma(a) * t ** (-a / 2) * mp.besselj(a, 2 * mp.sqrt(t))


def tau_of(a, r):
    r"""r-th negative critical point tau_{a,r} = j_{a,2r-1}^2/4."""
    return mp.besseljzero(mp.mpf(a), 2 * r - 1) ** 2 / 4


A_GRID = [mp.mpf("0.5"), mp.mpf("0.75"), mp.mpf(1), mp.mpf(2), mp.mpf("3.5")]


# ===========================================================================
# Corollary 39(a): the three representations of phi_a agree
# ===========================================================================
for a in A_GRID:
    for t in [mp.mpf("0.3"), mp.mpf("2.1"), mp.mpf("5.0"), mp.mpf("9.4")]:
        v0 = phi(a, t)
        assert abs(v0 - phi_series(a, t)) < mp.mpf(10) ** (-38), (a, t)
        assert abs(v0 - phi_bessel(a, t)) < mp.mpf(10) ** (-38), (a, t)
print("PASS: cor:0f1-hierarchy(a): 0F1 hyp = direct series = Gamma(a)t^{(1-a)/2}J_{a-1}(2sqrt t)")


# ===========================================================================
# Corollary 39(b): tau_{a,r}=j_{a,2r-1}^2/4 is a critical point; phi_a' form
# ===========================================================================
for a in A_GRID:
    for r in (1, 2):
        tau = tau_of(a, r)
        # phi_a'(tau)=0 as a derivative and as J_a(j_{a,2r-1})=0
        assert abs(mp.diff(lambda x: phi(a, x), tau)) < mp.mpf(10) ** (-34), (a, r)
        assert abs(mp.besselj(a, mp.besseljzero(mp.mpf(a), 2 * r - 1))) < mp.mpf(10) ** (-34)
        # closed form of phi_a' at several interior points (independent of the zero)
        for t in [mp.mpf("1.3"), mp.mpf("4.2")]:
            assert abs(mp.diff(lambda x: phi(a, x), t) - phi_prime_bessel(a, t)) < mp.mpf(10) ** (-30)
print("PASS: cor:0f1-hierarchy(b): tau_{a,r}=j_{a,2r-1}^2/4 critical; "
      "phi_a'=-Gamma(a)t^{-a/2}J_a(2sqrt t)")


# ===========================================================================
# ODE  t phi_a'' + a phi_a' + phi_a = 0  and its derivative (symbolic, general a)
# ===========================================================================
tsym, asym = sp.symbols('t a')
NSER = 14
phi_sym = sum((-1) ** j * tsym ** j / (sp.factorial(j) * sp.rf(asym, j)) for j in range(NSER + 1))
ode = sp.expand(tsym * sp.diff(phi_sym, tsym, 2) + asym * sp.diff(phi_sym, tsym) + phi_sym)
ode_poly = sp.Poly(ode, tsym)
for d in range(NSER - 1):  # top coefficients are truncation artifacts
    assert sp.simplify(ode_poly.nth(d)) == 0, d
# differentiate the ODE: t phi''' + (a+1) phi'' + phi' = 0
ode_d = sp.expand(tsym * sp.diff(phi_sym, tsym, 3) + (asym + 1) * sp.diff(phi_sym, tsym, 2)
                  + sp.diff(phi_sym, tsym))
ode_d_poly = sp.Poly(ode_d, tsym)
for d in range(NSER - 2):
    assert sp.simplify(ode_d_poly.nth(d)) == 0, d
print("PASS: cor:0f1-hierarchy(c): ODE t phi''+a phi'+phi=0 and derived "
      "t phi'''+(a+1)phi''+phi'=0 (symbolic, general a)")

# consequence: phi_a''(tau) = -m/tau > 0  (numeric)
for a in A_GRID:
    for r in (1, 2):
        tau = tau_of(a, r)
        m = phi(a, tau)
        assert m < 0
        ph2 = mp.diff(lambda x: phi(a, x), tau, 2)
        assert abs(ph2 - (-m / tau)) < mp.mpf(10) ** (-30) and ph2 > 0, (a, r)
print("PASS: cor:0f1-hierarchy(c): phi_a''(tau)=-m/tau>0 at every negative critical point")


# ===========================================================================
# Corollary 39(d): C_{a,r} = (pi^2/2)p^2(-m)tau = (pi^2/2)p^2 f''(tau)tau^2
# ===========================================================================
def bessel_constants(a, r):
    tau = tau_of(a, r)
    m = phi(a, tau)
    p = 1 / (1 - m)
    C = (mp.pi ** 2 / 2) * p ** 2 * (-m) * tau
    return tau, m, p, C


for a in A_GRID:
    for r in (1, 2):
        tau, m, p, C = bessel_constants(a, r)
        f2 = mp.diff(lambda x: phi(a, x), tau, 2)
        C_main = (mp.pi ** 2 / 2) * p ** 2 * f2 * tau ** 2  # thm:main-hierarchy form
        assert abs(C - C_main) < mp.mpf(10) ** (-28), (a, r)
print("PASS: cor:0f1-hierarchy(d): C_{a,r}=(pi^2/2)p^2(-m)tau = main-hierarchy "
      "(pi^2/2)p^2 f''(tau)tau^2")


# ===========================================================================
# Corollary 39(e): beta_{a,1} = 1 + tau phi'''/(3 phi'') = (2-a)/3
# ===========================================================================
# symbolic: at phi'(tau)=0 the derived ODE gives tau phi'''=-(a+1)phi'', hence
# beta_{a,1}=1-(a+1)/3=(2-a)/3.  (identity checked, then numeric per a)
tau_s, f2_s, f3_s = sp.symbols('tau f2 f3')
# derived ODE at a critical point:  tau*f3 = -(a+1)*f2
beta_a1_expr = sp.simplify((1 + tau_s * f3_s / (3 * f2_s)).subs(f3_s, -(asym + 1) * f2_s / tau_s))
assert sp.simplify(beta_a1_expr - (2 - asym) / 3) == 0
for a in A_GRID:
    tau = tau_of(a, 1)
    f2 = mp.diff(lambda x: phi(a, x), tau, 2)
    f3 = mp.diff(lambda x: phi(a, x), tau, 3)
    beta = 1 + tau * f3 / (3 * f2)
    assert abs(beta - (2 - a) / 3) < mp.mpf(10) ** (-26), (a, beta)
print("PASS: cor:0f1-hierarchy(e): beta_{a,1}=1+tau phi'''/(3phi'')=(2-a)/3 "
      "(symbolic via derived ODE + numeric)")


# ===========================================================================
# Corollary 39(f): degree / simple / interlacing / largest-root for
# P_{n,k}^{(a)} = D_{n,k}^{(a)}/p^k  (sympy exact; a=1/2 and a=1, r=1,2)
# ===========================================================================
psym = sp.symbols('p')


def Bn_sym(a_rat, N):
    r"""B_n^{(a)}(p) as sympy polynomials in p, from 1/(1-p+p phi_a)=sum B_n t^n."""
    poch = [sp.Integer(1)]
    for k in range(1, N + 1):
        poch.append(poch[-1] * (a_rat + k - 1))
    c = [sp.Integer(0)] + [sp.Rational((-1) ** (k + 1), 1) / (sp.factorial(k) * poch[k])
                           for k in range(1, N + 1)]
    B = [sp.Integer(1)]
    for n in range(1, N + 1):
        s = sum(c[k] * B[n - k] for k in range(1, n + 1))
        B.append(sp.expand(psym * s))
    return B


def P_nk_sym(a_rat, n, k):
    r"""P_{n,k}(p)=det[B_{n-i+j}]/p^k as a sympy Poly in p (degree n-k)."""
    B = Bn_sym(a_rat, n + k)
    M = sp.Matrix(k, k, lambda i, j: B[n - i + j])
    det = sp.expand(M.det())
    quo, rem = sp.div(sp.Poly(det, psym), sp.Poly(psym ** k, psym))
    assert rem.is_zero, (a_rat, n, k)
    return quo


def check_interlacing(a_rat, r, ns, pc):
    r"""degree n-k, all-real simple roots in (0,pc), interlacing, largest->pc."""
    k = 2 * r - 1
    pc_f = sp.Float(mp.nstr(pc, 40), 40)
    prev_roots = None
    prev_max = None
    for n in ns:
        P = P_nk_sym(a_rat, n, k)
        assert P.degree() == n - k, (a_rat, n, P.degree())
        assert P.LC() > 0
        assert sp.gcd(P, P.diff(psym)).degree() == 0  # squarefree => simple roots
        roots = P.real_roots()
        assert len(roots) == n - k  # all roots real
        rv = sorted(rt.evalf(35) for rt in roots)
        assert all(sp.Float(0) < x < pc_f for x in rv), (a_rat, n)
        if prev_roots is not None:  # interlacing: prev (m) inside current (m+1)
            b = rv  # length m+1
            aa = prev_roots  # length m
            assert len(b) == len(aa) + 1
            for i, x in enumerate(aa):
                assert b[i] < x < b[i + 1], (a_rat, n, i)
        if prev_max is not None:
            assert rv[-1] > prev_max  # largest zero strictly increasing
        assert rv[-1] < pc_f
        prev_roots, prev_max = rv, rv[-1]
    return prev_max


# a = 1/2 : pc = 1/2 exactly
pc_half = mp.mpf(1) / 2
check_interlacing(sp.Rational(1, 2), 1, [4, 5, 6, 7], pc_half)
check_interlacing(sp.Rational(1, 2), 2, [6, 7, 8, 9], pc_half)
# a = 1 : pc irrational
pc_bessel_1 = bessel_constants(1, 1)[2]
pc_bessel_2 = bessel_constants(1, 2)[2]
check_interlacing(sp.Integer(1), 1, [4, 5, 6, 7], pc_bessel_1)
check_interlacing(sp.Integer(1), 2, [6, 7, 8, 9], pc_bessel_2)
print("PASS: cor:0f1-hierarchy(f): P_{n,2r-1}^{(a)} has deg n-k, simple real zeros in "
      "(0,p_{a,r}), interlaces, largest->p_{a,r} (a=1/2 exact, a=1; r=1,2)")


# ---- mpmath determinant machinery for finite-n root fits -------------------
def Bn_num(a, p, N):
    r"""B_n^{(a)}(p), n=0..N, numeric (mpmath)."""
    poch = [mp.mpf(1)]
    for k in range(1, N + 1):
        poch.append(poch[-1] * (a + k - 1))
    B = [mp.mpf(1)]
    for n in range(1, N + 1):
        s = mp.fsum((-1) ** (k + 1) / (mp.factorial(k) * poch[k]) * B[n - k]
                    for k in range(1, n + 1))
        B.append(p * s)
    return B


def det_num(a, n, k, p):
    B = Bn_num(a, p, n + k)
    M = mp.matrix(k)
    for i in range(k):
        for j in range(k):
            M[i, j] = B[n - i + j]
    scale = max(abs(M[i, j]) for i in range(k) for j in range(k))
    if not scale:
        return mp.mpf(0)
    return mp.det(M / scale)


def largest_root(a, n, r, pc, C, beta_guess, window=mp.mpf("2.2")):
    r"""largest zero of D_{n,2r-1}^{(a)}(p) just below pc (bisection on sign)."""
    k = 2 * r - 1
    predicted = C / (n + beta_guess) ** 2
    f_end = det_num(a, n, k, pc)
    prev_d = mp.mpf(0)
    prev_v = f_end
    for step in range(1, 61):
        d = window * predicted * step / 60
        v = det_num(a, n, k, pc - d)
        if prev_v * v <= 0:
            lo, hi, flo = prev_d, d, prev_v
            for _ in range(100):
                mid = (lo + hi) / 2
                fmid = det_num(a, n, k, pc - mid)
                if flo * fmid <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fmid
            return pc - (lo + hi) / 2
        prev_d, prev_v = d, v
    raise RuntimeError(f"no root bracketed (a={a}, r={r}, n={n})")


# ---- r=2, a=1: beta_{1,2} from a finite-n fit vs the inner-pole closed form -
# The inner poles at p=p_2 are the two smaller solutions t of phi_1(t)=m_2
# (i.e. J_0(2 sqrt t)=m_2) with the boundary tau_2 excluded.
def inner_poles_bessel(a, r):
    tau, m, p, C = bessel_constants(a, r)
    # solve phi_a(t)=m for t<tau (real); scan for sign changes of phi_a(t)-m
    poles = []
    g = lambda t: phi(a, t) - m
    xs = mp.linspace(mp.mpf("0.05"), tau - mp.mpf("0.05"), 4000)
    for i in range(len(xs) - 1):
        if g(xs[i]) * g(xs[i + 1]) < 0:
            poles.append(mp.findroot(g, (xs[i] + xs[i + 1]) / 2))
    return tau, poles


def beta_bessel(a, r):
    r"""beta_{a,r}=2r-1-(a+1)/3+2 tau sum_{l=1}^{2r-2}(eta_l-tau)^{-1}.

    The shift is taken in the equivalent derivative form tau phi'''/(3 phi''),
    which equals -(a+1)/3 by the derived ODE verified above.  The eta_l are the
    2r-2 inner poles, all real at a=1.
    """
    tau, poles = inner_poles_bessel(a, r)
    assert len(poles) == 2 * r - 2, ("expected 2r-2 real inner poles", a, r, len(poles))
    for i in range(len(poles)):
        assert abs(phi(a, poles[i]) - phi(a, tau)) < mp.mpf(10) ** (-25), \
            ("eta_l solves phi_a(t)=m_{a,r}", a, r, poles[i])
        for j in range(i + 1, len(poles)):
            assert abs(poles[i] - poles[j]) > mp.mpf("1e-6"), ("distinct inner poles", a, r)
    f2 = mp.diff(lambda x: phi(a, x), tau, 2)
    f3 = mp.diff(lambda x: phi(a, x), tau, 3)
    return ((2 * r - 1) + tau * f3 / (3 * f2)
            + 2 * tau * mp.fsum(1 / (z - tau) for z in poles))


def inner_count_winding(a, r):
    r"""Solutions of phi_a(t)=m_{a,r} in |t|<tauhat, counted by the argument principle.

    inner_poles_bessel scans the REAL interval, so it enumerates only the real
    solutions, while the inner poles are defined by a MODULUS condition.  This
    counts them without assuming realness: (1/2 pi i) \oint g'/g over the circle,
    with g = phi_a - m holomorphic and zero-free on the contour.  The radius stops
    just short of tauhat, where the boundary DOUBLE root sits.
    """
    tau, m, _, _ = bessel_constants(a, r)
    R = tau * (1 - mp.mpf(10) ** -8)
    g = lambda t: phi(a, t) - m
    return mp.quad(lambda s: mp.diff(g, R * mp.expj(s)) / g(R * mp.expj(s))
                   * R * mp.expj(s) * 1j, [0, mp.pi, 2 * mp.pi]) / (2j * mp.pi)


# sec:0f1 states that the real bracketing is exhaustive at a=1, r=1,2,3.  That is a
# claim about the modulus-defined set, so it needs the count that does not assume
# realness: equality of the two counts is what makes the real search exhaustive.
for _r in (1, 2, 3):
    _N = inner_count_winding(1, _r)
    assert abs(mp.im(_N)) < mp.mpf(10) ** (-10), ("winding count real", _r, complex(_N))
    assert abs(mp.re(_N) - (2 * _r - 2)) < mp.mpf(10) ** (-6), \
        ("argument principle gives 2r-2 inside |t|<tauhat", _r, complex(_N))
    assert len(inner_poles_bessel(1, _r)[1]) == 2 * _r - 2, \
        ("the real scan finds every one of them", _r)
print("PASS: sec:0f1 inner poles: the argument principle gives exactly 2r-2 solutions of "
      "phi_1(t)=m_{1,r} in |t|<tauhat_{1,r} for r=1,2,3, matching the real scan, so all "
      "are real at these ranks and the real bracketing is exhaustive")


with mp.workdps(140):
    beta_closed = beta_bessel(1, 2)  # k-1 = 2 inner poles, both real
    _, _, pc2, C2 = bessel_constants(1, 2)
    ns = [26, 34, 42]
    beta_est = []
    for n in ns:
        rho = largest_root(mp.mpf(1), n, 2, pc2, C2, beta_closed)
        beta_est.append(mp.sqrt(C2 / (pc2 - rho)) - n)
    # extrapolate b0 + b1/n + b2/n^2
    Mx = mp.matrix([[1, 1 / mp.mpf(n), 1 / mp.mpf(n) ** 2] for n in ns])
    beta_fit = mp.lu_solve(Mx, mp.matrix(beta_est))[0]
    assert abs(beta_fit - beta_closed) < mp.mpf("0.05"), (beta_fit, beta_closed)
print("PASS: cor:0f1-hierarchy(f): beta_{1,2} fit = %.5f matches inner-pole closed form %.5f"
      % (float(beta_fit), float(beta_closed)))


# ===========================================================================
# Bessel a=1 table (text after cor:0f1-hierarchy)
#
# check_bessel_table.py asserts the same three rows by a deliberately different
# route -- C = (pi^2/2) p^2 (-m) tau_hat and the closed shift -(a+1)/3, against
# C = pi^2 kappa p^2 tau_hat^2 with kappa from mp.diff and the differentiated-ODE
# shift tau_hat f'''/(3 f'') used here.  Keeping both means a defect in either
# route's constants fails only one script.
# ===========================================================================
def half_ulp(s):
    r"""Half a unit in the last decimal place of the paper's printed entry, so a
    single wrong digit in the table fails the assert."""
    frac = s.split(".")[1] if "." in s else ""
    return mp.mpf(5) * mp.mpf(10) ** (-len(frac) - 1)


table = {1: ("0.712881", "3.70743", "0.333333"),
         2: ("0.800189", "20.4155", "-2.41614"),
         3: ("0.835795", "45.9321", "-6.45861")}
for r, (p_str, C_str, beta_str) in sorted(table.items()):
    _, _, p, C = bessel_constants(1, r)
    beta = beta_bessel(1, r)
    assert abs(p - mp.mpf(p_str)) < half_ulp(p_str), \
        ("printed p_{1,r} digits", r, mp.nstr(p, 9), p_str)
    assert abs(C - mp.mpf(C_str)) < half_ulp(C_str), \
        ("printed C_{1,r} digits", r, mp.nstr(C, 9), C_str)
    assert abs(beta - mp.mpf(beta_str)) < half_ulp(beta_str), \
        ("printed beta_{1,r} digits", r, mp.nstr(beta, 9), beta_str)
    if r == 1:  # no inner poles, so beta_{1,1}=1-(a+1)/3=(2-a)/3=1/3, exact
        assert (2 - mp.mpf(1)) / 3 == mp.mpf(1) / 3, "beta_{a,1}=(2-a)/3 at a=1 is 1/3"
        assert abs(beta - mp.mpf(1) / 3) < mp.mpf(10) ** (-30), ("beta_{1,1}=1/3", beta)
print("PASS: Bessel a=1 table: p_{1,r},C_{1,r},beta_{1,r} for r=1,2,3 match the printed "
      "digits to half a unit in the last place; beta_{1,1}=1/3 exact")


# ===========================================================================
# Corollary 40: neutral model f(t)=cos(2 sqrt t)=phi_{1/2}
# ===========================================================================
# phi_{1/2}(t)=cos(2 sqrt t) and 1/(1-1/2+phi_{1/2}/2)=sec^2(sqrt t)
half = mp.mpf(1) / 2
for t in [mp.mpf("0.3"), mp.mpf("2.0"), mp.mpf("5.5")]:
    assert abs(phi(half, t) - mp.cos(2 * mp.sqrt(t))) < mp.mpf(10) ** (-38)
    lhs = 1 / (1 - half + half * mp.cos(2 * mp.sqrt(t)))
    assert abs(lhs - mp.sec(mp.sqrt(t)) ** 2) < mp.mpf(10) ** (-34)
# independent Bernoulli route: B_n^{(1/2)}(1/2)=[t^n]sec^2(sqrt t)
#   = 2^{2n+2}(2^{2n+2}-1)(2n+1)|B_{2n+2}|/(2n+2)!
B_neu = Bn_num(half, half, 10)
for n in range(0, 9):
    k = 2 * n + 2
    formula = (mp.mpf(2) ** k * (mp.mpf(2) ** k - 1) * (2 * n + 1)
               * abs(mp.bernoulli(k)) / mp.factorial(k))
    assert abs(B_neu[n] - formula) < mp.mpf(10) ** (-30) and B_neu[n] > 0, n
print("PASS: cor:neutral-staircase-global: phi_{1/2}=cos(2sqrt t), F_{1/2}=sec^2(sqrt t), "
      "B_n^{(1/2)}(1/2)=Bernoulli formula")


# ---- level equation, roots, moduli ----------------------------------------
def a_j(j):
    return (2 * j - 1) * mp.pi / 2


for y in [mp.mpf("0.4"), mp.mpf("1.1")]:
    for j in (1, 2, 3):
        for sgn in (1, -1):
            t = (a_j(j) + sgn * 1j * y) ** 2
            assert abs(mp.cos(2 * mp.sqrt(t)) - (-mp.cosh(2 * y))) < mp.mpf(10) ** (-34)
            assert abs(abs(t) - (a_j(j) ** 2 + y ** 2)) < mp.mpf(10) ** (-34)
print("PASS: cor:neutral-staircase-global: level eq cos(2sqrt t)=-cosh(2y), "
      "roots t_{j,+-}=(a_j+-iy)^2, |t|=a_j^2+y^2")


# ---- tail, quantile, density (eq:neutral-staircase-*) ----------------------
def y_of_p(p):
    return mp.acosh(1 / mp.sqrt(2 * p))


for r in (1, 2, 3):
    ar = a_j(r)
    for p in [mp.mpf("0.1"), mp.mpf("0.3"), mp.mpf("0.45")]:
        y = y_of_p(p)
        # dp/dy = -2 p tanh y
        dpdy = mp.diff(lambda yy: 1 / (2 * mp.cosh(yy) ** 2), y)
        assert abs(dpdy - (-2 * p * mp.tanh(y))) < mp.mpf(10) ** (-30)
        # eq:neutral-staircase-tail
        tail = (2 / mp.pi) * mp.atan(y / ar)
        # eq:neutral-staircase-density = -d/dp tail
        dens = ar / (mp.pi * p * mp.tanh(y) * (ar ** 2 + y ** 2))
        dtail_dp = mp.diff(lambda pp: (2 / mp.pi) * mp.atan(y_of_p(pp) / ar), p)
        assert abs(dens - (-dtail_dp)) < mp.mpf(10) ** (-24), (r, p)
        # eq:neutral-staircase-quantile: q_r(tail) = p
        u = tail
        q = 1 / (2 * mp.cosh(ar * mp.tan(mp.pi * u / 2)) ** 2)
        assert abs(q - p) < mp.mpf(10) ** (-30), (r, p)
print("PASS: cor:neutral-staircase-global: tail=(2/pi)arctan(y/a_r), "
      "quantile q_r, density=-d(tail)/dp (via dp/dy=-2p tanh y)")


# ---- confluent shift eq:neutral-staircase-beta -----------------------------
def harmonic(m):
    return mp.fsum(mp.mpf(1) / j for j in range(1, m + 1)) if m else mp.mpf(0)


def neutral_beta_closed(r):
    k = 2 * r - 1
    return mp.mpf(k) - mp.mpf(1) / 2 - k * harmonic(k - 1)


# tau_r f'''/(3 f'') = -1/2 for f=cos(2 sqrt t) at tau_r=a_r^2 (numeric)
for r in (1, 2, 3):
    tr = a_j(r) ** 2
    f = lambda t: mp.cos(2 * mp.sqrt(t))
    f2 = mp.diff(f, tr, 2)
    f3 = mp.diff(f, tr, 3)
    assert abs(tr * f3 / (3 * f2) - (-half)) < mp.mpf(10) ** (-24), r
# harmonic-sum identity (symbolic, exact): sum_{s<r} 1/((s-r)(s+r-1)) = -H_{2r-2}/(2r-1)
Hn = lambda m: sum(sp.Rational(1, j) for j in range(1, m + 1)) if m else sp.Integer(0)
for r in range(2, 7):
    S = sum(sp.Rational(1, (s - r) * (s + r - 1)) for s in range(1, r))
    assert sp.simplify(S - (-Hn(2 * r - 2) / (2 * r - 1))) == 0, r
    # tau_s - tau_r = pi^2 (s-r)(s+r-1) with tau_s=a_s^2
    for s in range(1, r):
        lhs = (a_j(s) ** 2 - a_j(r) ** 2)
        assert abs(lhs - mp.pi ** 2 * (s - r) * (s + r - 1)) < mp.mpf(10) ** (-28)
    # assemble beta from the general formula (double occurrence of each inner tau_s)
    tr = a_j(r) ** 2
    inner_sum = 2 * mp.fsum(1 / (a_j(s) ** 2 - tr) for s in range(1, r))
    beta_assembled = (2 * r - 1) - half + 2 * tr * inner_sum
    assert abs(beta_assembled - neutral_beta_closed(r)) < mp.mpf(10) ** (-22), r
# closed values
assert abs(neutral_beta_closed(1) - half) < mp.mpf(10) ** (-40)
assert abs(neutral_beta_closed(2) - (-2)) < mp.mpf(10) ** (-40)
assert abs(neutral_beta_closed(3) - (-mp.mpf(71) / 12)) < mp.mpf(10) ** (-40)
print("PASS: eq:neutral-staircase-beta: beta^neu=2r-3/2-(2r-1)H_{2r-2} "
      "(shift -1/2, harmonic-sum identity, assembly; r=1..6)")


# ---- shift law eq:neutral-staircase-shift: fit largest zeros ---------------
def neutral_C(r):
    return mp.pi ** 2 * a_j(r) ** 2 / 8


def top_roots_neutral_r1(n, count):
    r"""top `count` zeros of P_{n,1}(p)=B_n^{(1/2)}(p)/p below 1/2."""
    k = 1
    C = neutral_C(1)
    beta = neutral_beta_closed(1)
    roots = []
    prev_d = mp.mpf(0)
    prev_v = det_num(half, n, k, half)
    step = 0
    found = 0
    # geometric-ish grid dense near the endpoint (roots ~ j^2 C/n^2)
    grid = [C * (jj ** 2) / (n + beta) ** 2 * mp.mpf("1.15") for jj in range(1, count + 2)]
    marks = sorted(set(grid))
    ds = mp.linspace(mp.mpf(0), marks[-1], 400)[1:]
    for d in ds:
        v = det_num(half, n, k, half - d)
        if prev_v * v <= 0:
            lo, hi, flo = prev_d, d, prev_v
            for _ in range(90):
                mid = (lo + hi) / 2
                fmid = det_num(half, n, k, half - mid)
                if flo * fmid <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fmid
            roots.append(half - (lo + hi) / 2)
            found += 1
            if found >= count:
                break
        prev_d, prev_v = d, v
    return roots  # descending order (closest to 1/2 first)


with mp.workdps(120):
    C1 = neutral_C(1)
    beta1 = neutral_beta_closed(1)
    ns = [60, 90, 130]
    # r=1, j=1,2,3
    for j in (1, 2, 3):
        est = []
        for n in ns:
            rts = top_roots_neutral_r1(n, 3)
            assert len(rts) >= j, (n, len(rts))
            rho_j = rts[j - 1]
            est.append(j * mp.sqrt(C1 / (half - rho_j)) - n)
        Mx = mp.matrix([[1, 1 / mp.mpf(n), 1 / mp.mpf(n) ** 2] for n in ns])
        beta_fit = mp.lu_solve(Mx, mp.matrix(est))[0]
        assert abs(beta_fit - beta1) < mp.mpf("0.02"), (j, beta_fit, beta1)
    print("PASS: eq:neutral-staircase-shift r=1: 1/2-rho_{n,j}=j^2 C_1/(n+beta)^2, "
          "beta fit -> 1/2 for j=1,2,3")

    # r=2, j=1 (largest zero)
    C2n = neutral_C(2)
    beta2 = neutral_beta_closed(2)
    ns2 = [50, 70, 90]
    est = []
    for n in ns2:
        rho = largest_root(half, n, 2, half, C2n, beta2)
        est.append(mp.sqrt(C2n / (half - rho)) - n)
    Mx = mp.matrix([[1, 1 / mp.mpf(n), 1 / mp.mpf(n) ** 2] for n in ns2])
    beta_fit2 = mp.lu_solve(Mx, mp.matrix(est))[0]
    assert abs(beta_fit2 - beta2) < mp.mpf("0.05"), (beta_fit2, beta2)
    print("PASS: eq:neutral-staircase-shift r=2 (j=1): beta fit = %.4f -> exact %.4f"
          % (float(beta_fit2), float(beta2)))


# ===========================================================================
# Theorem 1 (thm:main-hierarchy) constants: cosine r=1 vs r=2, C two-route
# ===========================================================================
# neutral C_r via main-hierarchy form (pi^2/2)p^2 f''(tau)tau^2 with p=1/2,
# f''(tau)=1/a_r^2, tau=a_r^2  ==>  pi^2 a_r^2/8
for r in (1, 2, 3):
    ar = a_j(r)
    tr = ar ** 2
    f2 = mp.diff(lambda t: mp.cos(2 * mp.sqrt(t)), tr, 2)
    assert abs(f2 - 1 / ar ** 2) < mp.mpf(10) ** (-24)
    C_main = (mp.pi ** 2 / 2) * (half) ** 2 * f2 * tr ** 2
    assert abs(C_main - neutral_C(r)) < mp.mpf(10) ** (-24)
# cosine r=1 vs r=2: same endpoint 1/2, distinct C, distinct beta
p1 = p2 = half
assert p1 == p2 == half
assert abs(neutral_C(1) - mp.pi ** 4 / 32) < mp.mpf(10) ** (-30)          # pi^4/32
assert abs(neutral_C(2) - 9 * mp.pi ** 4 / 32) < mp.mpf(10) ** (-30)      # 9 pi^4/32
assert neutral_C(2) > neutral_C(1)
assert neutral_beta_closed(1) != neutral_beta_closed(2)                   # 1/2 vs -2
# Bessel r=1 vs cosine r=1: both have C>0 and beta consistent with (2-a)/3
assert bessel_constants(1, 1)[3] > 0 and neutral_C(1) > 0
assert abs((2 - half) / 3 - neutral_beta_closed(1)) < mp.mpf(10) ** (-40)  # (2-1/2)/3 = 1/2
print("PASS: thm:main-hierarchy: C_r two-route; cosine r=1,r=2 share endpoint 1/2 "
      "but distinct C_r (pi^4/32 vs 9pi^4/32) and distinct beta (1/2 vs -2)")


print("ALL PASS: verify_bessel_neutral")
