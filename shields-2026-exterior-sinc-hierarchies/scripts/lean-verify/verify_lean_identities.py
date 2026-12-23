#!/usr/bin/env python3
r"""
Numerical / symbolic verification of the *closed-form* claims that the Lean
formalization (../../lean) discharges without `sorry` or project axioms.

Each block corresponds to one Lean lemma and one paper equation; the paper
labels are quoted.  Run:  python3 verify_lean_identities.py
Every check ends in an `assert`, so a nonzero exit status means a claim broke.
"""
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
ok = []


def check(name, cond):
    assert cond, f"FAILED: {name}"
    ok.append(name)
    print(f"[ok] {name}")


# ---------------------------------------------------------------------------
# (1) Sinc even-entire form.  Paper thm:double-pole eq:local-sinc:
#     sinc(w) = sum_j (-1)^j w^{2j}/(2j+1)!, and the even function of lambda
#     sincSq(x) := sum_j (-1)^j x^j/(2j+1)! satisfies sincSq(w^2) = sinc(w).
#  -> Lean: ExtSinc/Sinc.lean  (sincSq, sincSq_sq_eq, sinc series)
# ---------------------------------------------------------------------------
w = sp.symbols('w', real=True)
sinc_series = sp.series(sp.sin(w) / w, w, 0, 12).removeO()
manual = sum((-1)**j * w**(2*j) / sp.factorial(2*j + 1) for j in range(6))
check("sinc power series  sin w / w = sum (-1)^j w^{2j}/(2j+1)!",
      sp.simplify(sinc_series - manual) == 0)

x = sp.symbols('x', positive=True)
sincSq = sum((-1)**j * x**j / sp.factorial(2*j + 1) for j in range(6))
# sincSq(w^2) equals the sinc series in w (same order: j=0..5 -> up to w^10)
check("sincSq(w^2) = sinc(w) coefficientwise",
      sp.simplify(sincSq.subs(x, w**2) - manual) == 0)


# ---------------------------------------------------------------------------
# (2) Critical-scale constant identity.  Paper thm:double-pole:
#     kappa = f''(tau)/2,  omega = 1/(p_c tau sqrt(kappa)),
#     C = pi^2/omega^2 = (pi^2/2) p_c^2 f''(tau) tau^2.
#  -> Lean: ExtSinc/CriticalConstants.lean  (scaleConst_eq)
# ---------------------------------------------------------------------------
pc, tau, f2 = sp.symbols('p_c tau f2', positive=True)
kappa = f2 / 2
omega = 1 / (pc * tau * sp.sqrt(kappa))
C_from_omega = sp.pi**2 / omega**2
C_closed = sp.Rational(1, 2) * sp.pi**2 * pc**2 * f2 * tau**2
check("C = pi^2/omega^2 = (pi^2/2) p_c^2 f''(tau) tau^2",
      sp.simplify(C_from_omega - C_closed) == 0)


# ---------------------------------------------------------------------------
# (3) 0F1 / Bessel reductions from the ODE  t phi'' + a phi' + phi = 0.
#     At a critical point (phi'(tau)=0):  phi''(tau) = -phi(tau)/tau = -m/tau,
#     and differentiating: tau phi'''(tau) = -(a+1) phi''(tau).
#     Hence C_{a,r} = (pi^2/2) p^2 (-m) tau  and  beta_{a,1} = (2-a)/3.
#  -> Lean: ExtSinc/BesselNeutral.lean  (bessel_f2_at_crit, bessel_f3_at_crit,
#     scaleConst_bessel, beta1_bessel)
# ---------------------------------------------------------------------------
t, a = sp.symbols('t a', positive=True)
phi = sp.Function('phi')
# Symbolic: enforce ODE and phi'(tau)=0, solve for phi''(tau), phi'''(tau).
m_sym, f2_sym, f3_sym = sp.symbols('m f2 f3', real=True)
# ODE at tau with phi'(tau)=0:  tau*f2 + a*0 + m = 0  => f2 = -m/tau
f2_val = sp.solve(sp.Eq(tau * f2_sym + a * 0 + m_sym, 0), f2_sym)[0]
check("phi''(tau) = -m/tau", sp.simplify(f2_val - (-m_sym / tau)) == 0)
# Differentiated ODE at tau:  f2 + tau*f3 + a*f2 + 0 = 0 => tau*f3 = -(a+1) f2
f3_val = sp.solve(sp.Eq(f2_sym + tau * f3_sym + a * f2_sym + 0, 0), f3_sym)[0]
check("tau phi'''(tau) = -(a+1) phi''(tau)",
      sp.simplify(tau * f3_val - (-(a + 1) * f2_sym)) == 0)
# C_{a,r} = (pi^2/2) p^2 f2 tau^2  with f2 = -m/tau  =>  (pi^2/2) p^2 (-m) tau
p = sp.symbols('p', positive=True)
C_bessel = sp.Rational(1, 2) * sp.pi**2 * p**2 * (-m_sym / tau) * tau**2
C_bessel_closed = sp.Rational(1, 2) * sp.pi**2 * p**2 * (-m_sym) * tau
check("C_{a,r} = (pi^2/2) p^2 (-m) tau",
      sp.simplify(C_bessel - C_bessel_closed) == 0)
# beta_{a,1} = 1 + tau*f3/(3 f2) = 1 + (-(a+1)/3) = (2-a)/3
beta1 = 1 + (tau * f3_val.subs(f2_sym, f2_val)) / (3 * f2_val)
check("beta_{a,1} = (2-a)/3", sp.simplify(beta1 - (2 - a) / 3) == 0)


# ---------------------------------------------------------------------------
# (4) Neutral cosine model f(t)=cos(2 sqrt t).  Paper cor:neutral-staircase-global.
#     a_j=(2j-1)pi/2, tau_r=a_r^2, p_r=1/2, C_r=pi^2 a_r^2/8.
#  -> Lean: ExtSinc/BesselNeutral.lean  (neutral_* )
# ---------------------------------------------------------------------------
f_neu = sp.cos(2 * sp.sqrt(t))
for r in range(1, 5):
    a_r = (2 * r - 1) * sp.pi / 2
    tau_r = a_r**2
    m_r = sp.cos(2 * sp.sqrt(tau_r))          # = cos((2r-1)pi) = -1
    check(f"neutral m_r=-1 (r={r})", sp.simplify(m_r + 1) == 0)
    p_r = 1 / (1 - m_r)
    check(f"neutral p_r=1/2 (r={r})", sp.simplify(p_r - sp.Rational(1, 2)) == 0)
    f2_neu = sp.simplify(sp.diff(f_neu, t, 2).subs(t, tau_r))  # f''(tau_r)
    C_r_formula = sp.Rational(1, 2) * sp.pi**2 * p_r**2 * f2_neu * tau_r**2
    C_r_closed = sp.pi**2 * a_r**2 / 8
    check(f"neutral C_r = pi^2 a_r^2/8 (r={r})",
          sp.simplify(C_r_formula - C_r_closed) == 0)
    # tau f'''/(3 f'') = -1/2
    f3_neu = sp.simplify(sp.diff(f_neu, t, 3).subs(t, tau_r))
    check(f"neutral tau f'''/(3 f'') = -1/2 (r={r})",
          sp.simplify(tau_r * f3_neu / (3 * f2_neu) + sp.Rational(1, 2)) == 0)


# ---------------------------------------------------------------------------
# (5) Finite harmonic-sum identity.  Paper cor:neutral-staircase-global:
#     sum_{s=1}^{r-1} 1/((s-r)(s+r-1)) = -H_{2r-2}/(2r-1).
#  -> Lean: ExtSinc/HarmonicSum.lean  (neutral_partial_fraction_sum)
# ---------------------------------------------------------------------------
def H(m):
    return sum((sp.Rational(1, j) for j in range(1, m + 1)), sp.Integer(0))


for r in range(1, 12):
    lhs = sum((sp.Rational(1, (s - r) * (s + r - 1)) for s in range(1, r)),
              sp.Integer(0))  # empty for r=1
    rhs = -H(2 * r - 2) / sp.Integer(2 * r - 1)
    check(f"harmonic sum identity (r={r})", sp.simplify(lhs - rhs) == 0)

# Also the tau_s - tau_r = pi^2 (s-r)(s+r-1) factorization feeding it.
for r in range(1, 6):
    for s in range(1, r):
        a_s, a_r = (2 * s - 1) * sp.pi / 2, (2 * r - 1) * sp.pi / 2
        check(f"tau_s-tau_r = pi^2 (s-r)(s+r-1)  (r={r},s={s})",
              sp.simplify((a_s**2 - a_r**2) - sp.pi**2 * (s - r) * (s + r - 1)) == 0)


# ---------------------------------------------------------------------------
# (6) Neutral confluent shift beta^neu_{r,2r-1} = 2r - 3/2 - (2r-1) H_{2r-2}.
#     From beta_{r,k}=k + tau f'''/(3 f'') + 2 tau sum_{l} 1/(zeta_l - tau),
#     k=2r-1, each inner tau_s (s<r) occurs TWICE, tau=tau_r=a_r^2.
#  -> Lean: ExtSinc/BesselNeutral.lean  (neutral_beta)
# ---------------------------------------------------------------------------
for r in range(1, 8):
    a_r = (2 * r - 1) * sp.pi / 2
    tau_r = a_r**2
    k = 2 * r - 1
    inner = sp.Integer(0)
    for s in range(1, r):
        a_s = (2 * s - 1) * sp.pi / 2
        tau_s = a_s**2
        inner += 2 * (1 / (tau_s - tau_r))     # double occurrence
    beta = k + sp.Rational(-1, 2) + 2 * tau_r * inner
    beta_closed = 2 * r - sp.Rational(3, 2) - (2 * r - 1) * H(2 * r - 2)
    check(f"neutral beta = 2r-3/2-(2r-1)H_{{2r-2}} (r={r})",
          sp.simplify(beta - beta_closed) == 0)


# ---------------------------------------------------------------------------
# (7) Bessel a=1 numerical table.  Paper cor:0f1-hierarchy:
#     p_{1,r}, C_{1,r} for r=1,2,3, and beta_{1,1}=1/3.
#  -> documents the constants the neutral/Bessel Lean lemmas specialize.
# ---------------------------------------------------------------------------
def phi1(tt):            # 0F1(;1;-t) = J_0(2 sqrt t)
    return mp.besselj(0, 2 * mp.sqrt(tt))


def phi1p(tt):           # phi'(t) = -J_1(2 sqrt t)/sqrt t * sqrt t ... use closed form
    return -mp.besselj(1, 2 * mp.sqrt(tt)) / mp.sqrt(tt) * mp.sqrt(tt)


# critical points tau_{1,r} = j_{1,2r-1}^2/4  (zeros of J_1)
table = {1: (mp.mpf('0.712881'), mp.mpf('3.70743')),
         2: (mp.mpf('0.800189'), mp.mpf('20.4155')),
         3: (mp.mpf('0.835795'), mp.mpf('45.9321'))}
for r in range(1, 4):
    j_1_2rm1 = mp.besseljzero(1, 2 * r - 1)
    tau = j_1_2rm1**2 / 4
    m = phi1(tau)
    p_r = 1 / (1 - m)
    # C = (pi^2/2) p^2 (-m) tau     (a=1 reduction)
    C_r = mp.pi**2 / 2 * p_r**2 * (-m) * tau
    p_ref, C_ref = table[r]
    check(f"Bessel a=1 p_{{1,{r}}} ~ {p_ref}",
          abs(p_r - p_ref) < mp.mpf('1e-5'))
    check(f"Bessel a=1 C_{{1,{r}}} ~ {C_ref}",
          abs(C_r - C_ref) < mp.mpf('1e-3'))
check("Bessel beta_{1,1} = (2-1)/3 = 1/3", sp.simplify((2 - 1) / sp.Integer(3) - sp.Rational(1, 3)) == 0)


# ---------------------------------------------------------------------------
# (8) Moment/Stieltjes normalization identity.  Paper thm:global-staircase:
#     with X(w)=R(1/w),  G(z)=-d/dz log R(z),
#     M(w)=w X'(w)/X(w)  and  G(1/w)=w M(w).
#  -> Lean: ExtSinc/Bridge.lean  (moment_stieltjes_link, stated on abstract R)
# ---------------------------------------------------------------------------
z, ww = sp.symbols('z w', positive=True)
Rfun = sp.Function('R')
G = -sp.diff(sp.log(Rfun(z)), z)
X = Rfun(1 / ww)
M = ww * sp.diff(X, ww) / X
# check M(w) = G(1/w)/w  (i.e. G(1/w) = w M(w))
G_at = G.subs(z, 1 / ww)
check("M(w) = G(1/w)/w  (moment<->Stieltjes normalization)",
      sp.simplify(M - G_at / ww) == 0)


print(f"\nAll {len(ok)} checks passed.")
