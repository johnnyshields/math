"""Verify the Phase-B compaction claims for exterior-sinc-hierarchies.

Every check ends in an assert; a nonzero exit status means a claim broke.
"""

import sympy as sp
import mpmath as mp

mp.mp.dps = 40

def check(name, cond):
    assert cond, f"FAILED: {name}"
    print(f"  ok  {name}")

pi = sp.pi
lam, pc, tau, f2, f3, n, j, alpha, a = sp.symbols(
    "lam pc tau f2 f3 n j alpha a", positive=True)

print("== B: omega is eliminable (all sinc arguments coincide) ==")
kappa = f2 / 2
omega = 1 / (pc * tau * sp.sqrt(kappa))
C_from_omega = pi**2 / omega**2
C_explicit = pi**2 / 2 * pc**2 * f2 * tau**2
check("C = pi^2/omega^2 = (pi^2/2) pc^2 f'' tau^2",
      sp.simplify(C_from_omega - C_explicit) == 0)
# The two forms now written in the paper (thm:double-pole and lem:weighted-divdiff
# both state C = pi^2 kappa pc^2 tau^2).  Guards against writing the reciprocal.
check("C = pi^2 kappa pc^2 tau^2 (the form in the paper)",
      sp.simplify(pi**2 * kappa * pc**2 * tau**2 - C_explicit) == 0)
check("C != pi^2/(pc tau sqrt kappa)^2 (the reciprocal is NOT the scale)",
      sp.simplify(pi**2 / (pc * tau * sp.sqrt(kappa))**2 - C_explicit) != 0)
# eq:local-sinc's series display
jj = sp.Symbol("jj", integer=True, nonnegative=True)
lhs_ser = sp.series(sp.sin(pi * sp.sqrt(lam / C_explicit)) / (pi * sp.sqrt(lam / C_explicit)),
                    lam, 0, 4).removeO()
rhs_ser = sum((-1)**i * pi**(2 * i) * lam**i / (C_explicit**i * sp.factorial(2 * i + 1))
              for i in range(4))
check("sinc(pi sqrt(lam/C)) = sum (-1)^j pi^{2j} lam^j/(C^j (2j+1)!)",
      sp.simplify(sp.expand(lhs_ser - rhs_ser)) == 0)
# the three surface forms of the sinc argument in the paper
arg_paper_5a = omega * sp.sqrt(lam)                    # eq:local-sinc (thm:double-pole)
arg_paper_5b = sp.sqrt(lam) / (pc * tau * sp.sqrt(kappa))  # eq:weighted-sinc
arg_paper_27 = pi * sp.sqrt(lam / C_explicit)          # abstract, sec:main, eq:staircase-sinc
check("sinc arg: omega*sqrt(lam) == sqrt(lam)/(pc tau sqrt kappa)",
      sp.simplify(arg_paper_5a - arg_paper_5b) == 0)
check("sinc arg: omega*sqrt(lam) == pi*sqrt(lam/C)",
      sp.simplify(sp.powsimp(arg_paper_5a - arg_paper_27, force=True)) == 0)
# eq:weighted-zero's scale is C
check("eq:weighted-zero scale j^2 pi^2 kappa pc^2 tau^2 == j^2 C",
      sp.simplify(j**2 * pi**2 * kappa * pc**2 * tau**2 - j**2 * C_explicit) == 0)

print("== D (new): thm:double-pole is lem:weighted-divdiff at (H,alpha)=(1,1) ==")
# eq:weighted-beta at alpha=1, dH/H=0  vs  beta of thm:double-pole
beta_weighted = alpha + tau * f3 / (3 * f2) - tau * 0
beta_pure = 1 + tau * f3 / (3 * f2)
check("beta_H(alpha=1, H=1) == beta",
      sp.simplify(beta_weighted.subs(alpha, 1) - beta_pure) == 0)
# eq:weighted-critical at H=1, N_n = n+alpha = n+1  vs  eq:critical-asymptotic
Nn = n + 1
Q0 = 1 / (kappa * pc * tau**(Nn + 1)) * (n + beta_pure)
Bn_crit = 2 * (n + beta_pure) / (pc * f2 * tau**2) * tau**(-n)
check("eq:weighted-critical(H=1,alpha=1) == eq:critical-asymptotic amplitude",
      sp.simplify(Q0 - Bn_crit) == 0)

print("== A: the neutral cubic ratio is the a=1/2 case of cor:0f1-hierarchy ==")
t, r = sp.symbols("t r", positive=True)
f_neutral = sp.cos(2 * sp.sqrt(t))
# phi_{1/2}(t) = 0F1(;1/2;-t) = cos(2 sqrt t): check via series
ser_cos = sp.series(f_neutral, t, 0, 6).removeO().expand()
ser_0f1 = sum((-1)**k * t**k / (sp.factorial(k) * sp.rf(sp.Rational(1, 2), k))
              for k in range(6))
check("0F1(;1/2;-t) == cos(2 sqrt t)", sp.simplify(ser_cos - ser_0f1.expand()) == 0)
# critical points of cos(2 sqrt t): tau_r = a_r^2, a_r = (2r-1)pi/2
R = sp.Symbol("R", positive=True, integer=True)
d1 = sp.diff(f_neutral, t)
d2 = sp.diff(f_neutral, t, 2)
d3 = sp.diff(f_neutral, t, 3)
for rr in range(1, 6):
    a_r = sp.Rational(2 * rr - 1, 2) * pi
    tau_r = a_r**2
    check(f"f'(tau_{rr}) = 0", sp.simplify(d1.subs(t, tau_r)) == 0)
    ratio = sp.simplify(tau_r * d3.subs(t, tau_r) / (3 * d2.subs(t, tau_r)))
    check(f"tau_{rr} f'''/(3 f'') == -1/2  (direct differentiation)",
          sp.simplify(ratio + sp.Rational(1, 2)) == 0)
# the ODE route: t phi'' + a phi' + phi = 0 differentiated gives tau phi''' = -(a+1) phi''
check("ODE t f'' + (1/2) f' + f = 0 for f = cos(2 sqrt t)",
      sp.simplify(t * d2 + sp.Rational(1, 2) * d1 + f_neutral) == 0)
check("-(a+1)/3 at a=1/2 == -1/2",
      sp.simplify(-(sp.Rational(1, 2) + 1) / 3 + sp.Rational(1, 2)) == 0)
# and f''(tau_r) = -m/tau_r = 1/a_r^2  (cor:0f1-hierarchy at a=1/2)
for rr in range(1, 6):
    a_r = sp.Rational(2 * rr - 1, 2) * pi
    tau_r = a_r**2
    m_r = sp.simplify(f_neutral.subs(t, tau_r))
    check(f"m_{rr} = -1", m_r == -1)
    check(f"f''(tau_{rr}) = -m/tau = 1/a_{rr}^2",
          sp.simplify(d2.subs(t, tau_r) - 1 / a_r**2) == 0)

print("== G: neutral C_r = pi^2 a_r^2/8 from the general scale ==")
for rr in range(1, 6):
    a_r = sp.Rational(2 * rr - 1, 2) * pi
    tau_r = a_r**2
    C_r = pi**2 / 2 * sp.Rational(1, 2)**2 * (1 / a_r**2) * tau_r**2
    check(f"C_{rr} == pi^2 a_r^2/8", sp.simplify(C_r - pi**2 * a_r**2 / 8) == 0)

print("== E (#4): the harmonic identity and the neutral beta ==")
def Hnum(m):
    return mp.fsum([mp.mpf(1) / k for k in range(1, m + 1)]) if m >= 1 else mp.mpf(0)

for rr in range(1, 13):
    lhs = mp.fsum([mp.mpf(1) / ((s - rr) * (s + rr - 1)) for s in range(1, rr)]) \
        if rr >= 2 else mp.mpf(0)
    rhs = -Hnum(2 * rr - 2) / (2 * rr - 1)
    check(f"sum_{{s<{rr}}} 1/((s-r)(s+r-1)) == -H_{{2r-2}}/(2r-1)",
          abs(lhs - rhs) < mp.mpf("1e-30"))

# eq:staircase-beta with doubled inner poles reproduces eq:neutral-staircase-beta
for rr in range(1, 13):
    a = lambda s: (2 * mp.mpf(s) - 1) * mp.pi / 2
    tau_r = a(rr)**2
    inner = 2 * mp.fsum([mp.mpf(1) / (a(s)**2 - tau_r) for s in range(1, rr)]) \
        if rr >= 2 else mp.mpf(0)
    beta = (2 * rr - 1) + mp.mpf(-1) / 2 + 2 * tau_r * inner
    beta_closed = 2 * rr - mp.mpf(3) / 2 - (2 * rr - 1) * Hnum(2 * rr - 2)
    check(f"beta^neu_{{{rr}}} from eq:staircase-beta == closed form",
          abs(beta - beta_closed) < mp.mpf("1e-28"))

print("== C (#3): staircase beta is eq:weighted-beta at alpha = 2-k ==")
k = sp.Symbol("k", positive=True, integer=True)
zeta = sp.symbols("z1:6")
for kk in range(1, 6):
    zs = zeta[:kk - 1]
    logW = 2 * sum(1 / (tau - z) - 1 / tau for z in zs)
    bH = (2 - kk) + tau * f3 / (3 * f2) - tau * logW
    bstair = kk + tau * f3 / (3 * f2) + 2 * tau * sum(1 / (z - tau) for z in zs)
    check(f"k={kk}: beta_H(alpha=2-k, W) == beta_{{r,k}}",
          sp.simplify(bH - bstair) == 0)

print("\nALL CHECKS PASSED")
