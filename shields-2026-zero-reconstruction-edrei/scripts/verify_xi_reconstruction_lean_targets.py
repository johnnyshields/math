r"""Paper section 3.3 (Explicit inverse reconstruction) -- subsec:scalar-reconstruction,
and section 4.1 -- eq:direct-Pick-test.

The section 3.3 statements as `lean/EdreiRecon/XiTransform.lean` formalizes them.  Every
object is rebuilt from the Lean definitions rather than from the displayed formulas:

    lser m   = sum_{l>=1} (m_l / l) w^l
    mser m   = sum_{l>=0} m_l w^l
    xi m     = w * exp(lser m)
    moments hQinv l = [t^l] hQinv^l,        hQ * hQinv = 1,  h = t * hQ

Claims verified:
  L1  X_mul_derivative_lser:  w L'(w) = M(w) - m_0, for an arbitrary sequence m.
  L2  X_mul_derivative_xi:    w Xi'(w) = M(w) Xi(w) when m_0 = 1.
  L3  eq_of_logDeriv_eq:      the log-derivative equation plus [w^1] determines a series;
      the normalization is load-bearing, shown by the family c*Xi.
  L4  lser_moments:           lser (moments hQinv) = log(d_1 chi(w)/w), the second form of
      eq:moments, which is what LagrangeInversion supplies.
  L5  X_mul_derivative_chi:   w chi'(w) = M(w) chi(w) for the compositional inverse chi of
      h, with m computed from h by eq:moments.  This is the hypothesis the reconstruction
      theorems carry, here as a consequence of the germ alone.
  L6  xi_moments_eq_smul:     eq:Xi-chi, Xi = d_1 chi.
  L7  reconstruct_symbol_of_moments: eq:reconstruct-symbol, 1 - Xi^{<-1>}(u) = f(u/d_1),
      i.e. Xi^{<-1>}(u) = h(u/d_1).
  L8  rescale_eq_rescale_of_xi_eq and rescale_normalized: both directions of
      eq:rigidity-equivalence.
  L9  variance_defect_field:  cor:variance-defect, m_1 = d_2/d_1^2,
      m_2 = (3d_2^2 - 2d_1d_3)/d_1^4, Var = 2(d_2^2 - d_1d_3)/d_1^4, symbolically in d.
  L10 direct_pick_test:       eq:direct-Pick-test, (1-w) M(w) R(Xi(w)) = w, with the
      delta_c closed forms as the smallest instance.
  L11 mul_deriv_xiTransform:  the analytic form w Xi_mu'(w) = M_mu(w) Xi_mu(w) for a
      probability measure on [0,1], and the delta_c closed forms of xiTransform_dirac.

Discipline: sympy exact rationals for every formal-series identity; mpmath at dps=40 for
the analytic layer, with an explicit tolerance.  Every check is an assert.  Exit nonzero
on any failure; prints "ALL CHECKS PASSED" only if all pass.
"""

import sys

import mpmath as mp
import sympy as sp
from sympy import Rational as Rat

from verify_pstools import (coeff, ps_add, ps_compose, ps_deriv, ps_exp, ps_inv, ps_log,
                            ps_mul, ps_pow_int, ps_reversion, ps_scal, ps_sub, trunc)

mp.mp.dps = 40
TOL = mp.mpf(10) ** (-25)

failures = []


def check(name, cond, detail=""):
    status = "ok" if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        failures.append(name)


# W is the working degree; every identity is compared only up to N.  Each shift
# `a[1:] + [0]` and each `ps_deriv` costs one degree of validity, so W is kept well
# above N and nothing is ever read where the truncation has eaten it.
W = 18
N = 10
w = sp.Symbol('w')


def lser(m, K):
    """Lean `lser`: coefficient m_l / l in degree l >= 1, zero in degree 0."""
    return [sp.Integer(0)] + [sp.nsimplify(m[l]) / l for l in range(1, K + 1)]


def mser(m, K):
    """Lean `mser`: coefficient m_l in degree l."""
    return [sp.nsimplify(m[l]) for l in range(K + 1)]


def xi(m, K):
    """Lean `xi`: w * exp(lser m)."""
    e = ps_exp(lser(m, K), K)
    return [sp.Integer(0)] + e[:K]


def moments_from_germ(h, K):
    """Lean `moments hQinv l = [t^l] hQinv^l`, where h = t * hQ and hQ * hQinv = 1."""
    hQ = h[1:] + [sp.Integer(0)]
    hQinv = ps_inv(hQ, K)
    return [sp.expand(coeff(ps_pow_int(hQinv, l, K), l)) for l in range(K + 1)], hQinv


def zero(a, K=N):
    """True when the series vanishes through degree K."""
    return all(sp.simplify(x) == 0 for x in trunc(a, K))


# ---------------------------------------------------------------- test germs
# A germ is h = 1 - f with f(t) = D(-t); h = d_1 t - d_2 t^2 + d_3 t^3 - ...
def germ_from_symbol(Dz, K):
    """h = 1 - D(-t), as an exact series."""
    t = sp.Symbol('t')
    f = sp.series(Dz.subs(sp.Symbol('z'), -t), t, 0, K + 1).removeO()
    fs = [sp.nsimplify(sp.expand(f).coeff(t, i)) for i in range(K + 1)]
    return [(-fs[i] if i > 0 else 1 - fs[0]) for i in range(K + 1)]


def moment_from_closed_form(Dz, l):
    """m_l = [t^l] (t / (1 - D(-t)))^l, by sympy series on the closed-form symbol."""
    t = sp.Symbol('t')
    hexpr = 1 - Dz.subs(sp.Symbol('z'), -t)
    ser = sp.series((t / hexpr) ** l, t, 0, l + 1).removeO()
    return sp.nsimplify(sp.expand(ser).coeff(t, l))


z = sp.Symbol('z')
SYMBOLS = {
    "Cayley square  D=((1+z/4)/(1-z/4))^2": ((1 + z / 4) / (1 - z / 4)) ** 2,
    "Mobius         D=(1+z/3)/(1-z/2)": (1 + z / 3) / (1 - z / 2),
    "three-factor   D=(1+z)(1+z/5)/(1-z/4)": (1 + z) * (1 + z / 5) / (1 - z / 4),
}
GERMS = {
    label: germ_from_symbol(Dz, W) for label, Dz in SYMBOLS.items()
}

print("L1  X_mul_derivative_lser:  w L'(w) = M(w) - m_0")
# an arbitrary sequence, no normalization
m_free = [Rat((-1) ** l * (2 * l + 3), l * l + 5) for l in range(W + 1)]
lhs = ps_mul([0, 1] + [0] * (W - 1), ps_deriv(lser(m_free, W), W), W)
rhs = ps_sub(mser(m_free, W), [m_free[0]] + [0] * W, W)
check("w L'(w) = M(w) - m_0 for an arbitrary m", zero(ps_sub(lhs, rhs, W)))

print("\nL2  X_mul_derivative_xi:  w Xi'(w) = M(w) Xi(w)")
for label, h in GERMS.items():
    m, _ = moments_from_germ(h, W)
    assert m[0] == 1
    Xi = xi(m, W)
    lhs = ps_mul([0, 1] + [0] * (W - 1), ps_deriv(Xi, W), W)
    rhs = ps_mul(mser(m, W), Xi, W)
    check(f"w Xi' = M Xi  [{label}]", zero(ps_sub(lhs, rhs, W)))
    check(f"[w^1] Xi = 1  [{label}]", coeff(Xi, 1) == 1)

print("\nL3  eq_of_logDeriv_eq:  the equation plus [w^1] pins the solution")
h = GERMS["Mobius         D=(1+z/3)/(1-z/2)"]
m, _ = moments_from_germ(h, W)
Xi = xi(m, W)
for c in (Rat(3), Rat(-1, 2)):
    G = ps_scal(c, Xi, W)
    lhs = ps_mul([0, 1] + [0] * (W - 1), ps_deriv(G, W), W)
    rhs = ps_mul(mser(m, W), G, W)
    check(f"c*Xi solves the same equation, c={c}", zero(ps_sub(lhs, rhs, W)))
    check(f"and is distinguished only by [w^1], c={c}",
          coeff(G, 1) == c and (c == 1 or not zero(ps_sub(G, Xi, W))))

print("\nL4  lser_moments:  lser(moments) = log(d_1 chi(w)/w)")
for label, h in GERMS.items():
    m, hQinv = moments_from_germ(h, W)
    d1 = coeff(h, 1)
    chi = ps_reversion(h, W)                 # chi = h^{<-1>}
    chiQ = chi[1:] + [sp.Integer(0)]         # chi = w * chiQ
    logside = ps_log(ps_scal(d1, chiQ, W), W)
    check(f"lser(moments) = log(d_1 chi/w)  [{label}]",
          zero(ps_sub(lser(m, W), logside, W)))
    # the moments are eq:moments as printed, computed independently of the toolkit
    check(f"moments l = [t^l] (t/h)^l  [{label}]",
          all(m[l] == moment_from_closed_form(SYMBOLS[label], l) for l in range(1, 7)))

print("\nL5  X_mul_derivative_chi:  w chi'(w) = M(w) chi(w)")
for label, h in GERMS.items():
    m, _ = moments_from_germ(h, W)
    chi = ps_reversion(h, W)
    lhs = ps_mul([0, 1] + [0] * (W - 1), ps_deriv(chi, W), W)
    rhs = ps_mul(mser(m, W), chi, W)
    check(f"w chi' = M chi  [{label}]", zero(ps_sub(lhs, rhs, W)))

print("\nL6  xi_moments_eq_smul:  eq:Xi-chi,  Xi = d_1 chi")
for label, h in GERMS.items():
    m, _ = moments_from_germ(h, W)
    d1 = coeff(h, 1)
    chi = ps_reversion(h, W)
    check(f"Xi = d_1 chi  [{label}]", zero(ps_sub(xi(m, W), ps_scal(d1, chi, W), W)))

print("\nL7  reconstruct_symbol_of_moments:  Xi^{<-1>}(u) = h(u/d_1)")
for label, h in GERMS.items():
    m, _ = moments_from_germ(h, W)
    d1 = coeff(h, 1)
    e = 1 / d1
    eta = ps_reversion(xi(m, W), W)
    rescaled = [coeff(h, i) * e ** i for i in range(W + 1)]     # Lean `rescale e h`
    check(f"Xi^(-1)(u) = h(u/d_1)  [{label}]", zero(ps_sub(eta, rescaled, W)))
    # the paper's form: 1 - Xi^{<-1>} = f(u/d_1)
    f_ser = ps_sub([1] + [0] * W, h, W)
    f_resc = [coeff(f_ser, i) * e ** i for i in range(W + 1)]
    check(f"1 - Xi^(-1)(u) = f(u/d_1)  [{label}]",
          zero(ps_sub(ps_sub([1] + [0] * W, eta, W), f_resc, W)))

print("\nL8  eq:rigidity-equivalence, both directions")
h = GERMS["three-factor   D=(1+z)(1+z/5)/(1-z/4)"]
for c in (Rat(2), Rat(-3, 7), Rat(1, 4)):
    hc = [coeff(h, i) * c ** i for i in range(W + 1)]           # dilated germ h(c u)
    m1, _ = moments_from_germ(h, W)
    m2, _ = moments_from_germ(hc, W)
    check(f"dilation fixes the moments, c={c}", all(m1[l] == m2[l] for l in range(N + 1)))
    e1, e2 = 1 / coeff(h, 1), 1 / coeff(hc, 1)
    n1 = [coeff(h, i) * e1 ** i for i in range(W + 1)]
    n2 = [coeff(hc, i) * e2 ** i for i in range(W + 1)]
    check(f"and the normalized germs agree, c={c}", zero(ps_sub(n1, n2, W)))
# converse: equal Xi forces equal normalized germ
hb = GERMS["Cayley square  D=((1+z/4)/(1-z/4))^2"]
mb, _ = moments_from_germ(hb, W)
ma, _ = moments_from_germ(h, W)
same_xi = zero(ps_sub(xi(ma, W), xi(mb, W), W))
na = [coeff(h, i) * (1 / coeff(h, 1)) ** i for i in range(W + 1)]
nb = [coeff(hb, i) * (1 / coeff(hb, 1)) ** i for i in range(W + 1)]
check("distinct normalized germs have distinct Xi",
      (not same_xi) and (not zero(ps_sub(na, nb, W))))

print("\nL9  variance_defect_field:  cor:variance-defect, symbolically")
d1, d2, d3, d4 = sp.symbols('d1 d2 d3 d4')
NS = 5
hsym = [sp.Integer(0), d1, -d2, d3, -d4, sp.Integer(0)]
hQ = hsym[1:] + [sp.Integer(0)]
q = ps_inv(hQ, NS)                                  # Lean `q` with q * hq = 1
m1v = sp.simplify(coeff(q, 1))
m2v = sp.simplify(coeff(ps_pow_int(q, 2, NS), 2))
varv = sp.simplify(m2v - m1v ** 2)
print(f"      m_1 = {m1v}")
print(f"      m_2 = {sp.factor(m2v)}")
print(f"      Var = {sp.factor(varv)}")
check("m_1 = d_2/d_1^2", sp.simplify(m1v - d2 / d1 ** 2) == 0)
check("m_2 = (3d_2^2 - 2d_1d_3)/d_1^4",
      sp.simplify(m2v - (3 * d2 ** 2 - 2 * d1 * d3) / d1 ** 4) == 0)
check("Var = 2(d_2^2 - d_1d_3)/d_1^4",
      sp.simplify(varv - 2 * (d2 ** 2 - d1 * d3) / d1 ** 4) == 0)
# Lean `coeff_two_inv_germ` / `coeff_one_inv_germ` with e = 1/d_1, over a ring
e = sp.Symbol('e')
sub = {d1: 1 / e}
check("coeff 1 q = e^2 d_2", sp.simplify(coeff(q, 1).subs(sub) - e ** 2 * d2) == 0)
check("coeff 2 q = e^3 d_2^2 - e^2 d_3",
      sp.simplify(coeff(q, 2).subs(sub) - (e ** 3 * d2 ** 2 - e ** 2 * d3)) == 0)
check("coeff 2 (q^2) = 3e^4 d_2^2 - 2e^3 d_3",
      sp.simplify(coeff(ps_pow_int(q, 2, NS), 2).subs(sub)
                  - (3 * e ** 4 * d2 ** 2 - 2 * e ** 3 * d3)) == 0)

print("\nL10 direct_pick_test:  (1-w) M(w) R(Xi(w)) = w")
for label, h in GERMS.items():
    m, _ = moments_from_germ(h, W)
    Xi = xi(m, W)
    eta = ps_reversion(Xi, W)
    K = ps_mul(ps_deriv(eta, W), ps_inv(ps_sub([1] + [0] * W, eta, W), W), W)
    R = [sp.Integer(0)] + K[:W]                      # R = u K
    lhs = ps_mul(ps_mul(ps_sub([1] + [0] * W, [0, 1] + [0] * (W - 1), W), mser(m, W), W),
                 ps_compose(R, Xi, W), W)
    check(f"(1-w) M R(Xi) = w  [{label}]",
          zero(ps_sub(lhs, [0, 1] + [0] * (W - 1), W)))

# smallest instance: mu = delta_c, closed forms
c = sp.Symbol('c')
Xi_d = [sp.Integer(0)] + [c ** (i - 1) for i in range(1, W + 1)]         # w/(1-cw)
eta_d = [sp.Integer(0)] + [(-c) ** (i - 1) for i in range(1, W + 1)]     # u/(1+cu)
M_d = [c ** i for i in range(W + 1)]                                     # 1/(1-cw)
m_d = [c ** l for l in range(W + 1)]
# eq:variance-equality: the symbol the corollary names for mu_f = delta_c really has
# moments c^l, and its variance defect d_2^2 - d_1 d_3 vanishes.
Dhat_c = (1 + (1 - c) * z) / (1 - c * z)
h_c = germ_from_symbol(Dhat_c, W)
m_c, _ = moments_from_germ(h_c, W)
check("delta_c: moments are c^l",
      all(sp.simplify(m_c[l] - c ** l) == 0 for l in range(N + 1)))
check("eq:variance-equality: d_1 = 1, d_2 = c, d_3 = c^2, so d_2^2 - d_1 d_3 = 0",
      sp.simplify(coeff(h_c, 1) - 1) == 0 and sp.simplify(-coeff(h_c, 2) - c) == 0
      and sp.simplify(coeff(h_c, 3) - c ** 2) == 0)
check("delta_c: Xi = w/(1-cw)", zero(ps_sub(xi(m_d, W), Xi_d, W)))
check("delta_c: M = 1/(1-cw)", zero(ps_sub(mser(m_d, W), M_d, W)))
check("delta_c: eta = u/(1+cu)", zero(ps_sub(ps_reversion(Xi_d, W), eta_d, W)))
K_d = ps_mul(ps_deriv(eta_d, W), ps_inv(ps_sub([1] + [0] * W, eta_d, W), W), W)
R_d = [sp.Integer(0)] + K_d[:W]
lhs = ps_mul(ps_mul(ps_sub([1] + [0] * W, [0, 1] + [0] * (W - 1), W), M_d, W),
             ps_compose(R_d, Xi_d, W), W)
check("delta_c: (1-w) M R(Xi) = w", zero(ps_sub(lhs, [0, 1] + [0] * (W - 1), W)))
check("delta_c: K(u) = 1/((1+cu)(1+(c-1)u))",
      zero(ps_sub(K_d, ps_inv(ps_mul([1, c] + [0] * (W - 1),
                                     [1, c - 1] + [0] * (W - 1), W), W), W)))

print("\nL11 mul_deriv_xiTransform:  the analytic layer")


def M_mu(atoms, wv):
    return sum(mp.mpf(pw) / (1 - wv * mp.mpf(p)) for p, pw in atoms)


def Xi_mu(atoms, wv):
    L = -sum(mp.mpf(pw) * mp.log(1 - wv * mp.mpf(p)) for p, pw in atoms)
    return wv * mp.e ** L


MEASURES = {
    "delta_{1/3}": [(mp.mpf(1) / 3, 1)],
    "half delta_{1/3} + half delta_{3/4}": [(mp.mpf(1) / 3, mp.mpf(1) / 2),
                                            (mp.mpf(3) / 4, mp.mpf(1) / 2)],
    "uniform on 5 points of [0,1]": [(mp.mpf(k) / 5, mp.mpf(1) / 5) for k in range(5)],
}
for label, atoms in MEASURES.items():
    tot = sum(pw for _, pw in atoms)
    assert abs(tot - 1) < TOL, label
    for wv in (mp.mpf('0.3'), mp.mpf('-0.55'), mp.mpc('0.2', '0.4'), mp.mpc('-0.1', '0.7')):
        dXi = mp.diff(lambda s: Xi_mu(atoms, s), wv)
        lhs = wv * dXi
        rhs = M_mu(atoms, wv) * Xi_mu(atoms, wv)
        check(f"w Xi_mu'(w) = M_mu(w) Xi_mu(w)  [{label}, w={wv}]",
              abs(lhs - rhs) < TOL, f"|lhs-rhs|={mp.nstr(abs(lhs - rhs), 5)}")
    # the Taylor coefficients of M_mu are the moments (hasSum_mTransform)
    for l in range(6):
        mom = sum(mp.mpf(pw) * mp.mpf(p) ** l for p, pw in atoms)
        taylor = mp.taylor(lambda s: M_mu(atoms, s), 0, l)[l]
        check(f"[w^{l}] M_mu = m_{l}  [{label}]", abs(mom - taylor) < TOL)

# xiTransform_dirac: Xi_{delta_c}(w) = w/(1-cw)
for cv in (mp.mpf('0.25'), mp.mpf('0.9'), mp.mpf(0)):
    for wv in (mp.mpf('0.4'), mp.mpc('-0.3', '0.5')):
        check(f"Xi_delta_c(w) = w/(1-cw)  [c={cv}, w={wv}]",
              abs(Xi_mu([(cv, 1)], wv) - wv / (1 - wv * cv)) < TOL)
        check(f"M_delta_c(w) = 1/(1-cw)  [c={cv}, w={wv}]",
              abs(M_mu([(cv, 1)], wv) - 1 / (1 - wv * cv)) < TOL)

print()
if failures:
    print(f"{len(failures)} FAILED:")
    for name in failures:
        print("   ", name)
    sys.exit(1)
print("ALL CHECKS PASSED")
