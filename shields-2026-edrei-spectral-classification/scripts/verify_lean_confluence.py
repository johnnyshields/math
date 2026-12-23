r"""Paper appendix A (Uniform meromorphic Andréief and residue estimates) -- app:uniform-asymptotics.

Every identity `EdreiClass/Confluence.lean` states, in the exact form the Lean
statements assert it, so that a formal statement cannot silently drift from the
manuscript.  Four groups:

  A  lem:app-quadratic-cancellation / eq:app-quadratic-limit.
     The Morse coordinate psi with f(psi(u)) = f(tau) + kappa*u^2, psi(0)=tau,
     psi'(0)=1, realizing the paper's zeta_pm = tau +- u + O(u^2) exactly as
     psi(+-u); the chain identity f'(psi(w))*psi'(w) = 2*kappa*w that the Lean
     proof runs on; and the limit
         (zeta_+ - zeta_-)^2 / (f'(zeta_+) f'(zeta_-)) -> -4/f''(tau)^2 .
     One symbol where the ratio is exactly -1 for every u (so the limit is not
     an artifact of the numerics) and one where it is only asymptotic.

  B  lem:app-higher-confluence-amplitude, antitriangular core.
     det[ Delta^{d+e} F(s) ]_{d,e<m} = (-1)^{m(m-1)/2} (Delta^{m-1} F(s))^m
     whenever Delta^m F = 0, which is `det_fwdDiff_hankel`.  Also the
     last-row expansion the induction uses: the (m-1,0) cofactor is the only
     surviving entry and its minor is the same matrix one size down for
     Delta F, together with the exponent identity
         (m-1) + (m-1)(m-2)/2 = m(m-1)/2 .

  C  The Gregory-Newton bridge `hankel_eq_binom_mul`: with B[i,d] = C(i,d) and
     W[d,e] = Delta^{d+e}Q(s), the grid Hankel matrix [Q(s+i+j)] equals
     B W B^T entrywise, and det B = 1.  This is what turns the paper's
     "row and column differences reduce det[Q_{i+j}] to an antitriangular
     determinant" into an identity.  Also Delta^{m-1}Q = (m-1)! * lead(Q),
     independent of the shift s -- the n-independence the lemma turns on.

  D  lem:app-infinity / eq:app-R-infinity.  On a rational Edrei symbol: the
     principal inverse branch t_1(w) = w/d_1 + O(w^2), the selected product
     R(w) = w S(w) with S(0) = Q(0)/d_1 nonzero, and R(w) - S(0) w = O(w^2) --
     the conclusions of `exists_principal_branch` and `rootProduct_linear`.

Exact rational/symbolic arithmetic for B and C; mpmath at 60 digits for A and D
(float64 cannot separate an O(u^2) remainder from an O(u^3) one at u = 1e-6).
In B and C the shift s is an indeterminate at every size, since that is the
variable the n-independence claim is about; the polynomial coefficients are
indeterminate through m = 4 and fixed integers above it, where an m x m
determinant in m symbols stops being computable.
"""

import sympy as sp
from mpmath import mp, mpf, mpc, findroot, sqrt as msqrt, exp as mexp, log as mlog

mp.dps = 60

FAIL = []


def check(name, ok, detail=""):
    status = "ok  " if ok else "FAIL"
    print(f"   [{status}] {name}{('   ' + detail) if detail else ''}")
    if not ok:
        FAIL.append(name)


# ----------------------------------------------------------------------------
# A.  lem:app-quadratic-cancellation, eq:app-quadratic-limit
# ----------------------------------------------------------------------------

print("A)  eq:app-quadratic-limit -- the Morse coordinate and the quadratic limit")

# A1.  f(t) = t + 1/t.  Critical point tau = 1, f''(1) = 2, kappa = 1.
#      f(psi) = 2 + u^2 solves in closed form, so the whole statement is exact.
u = sp.Symbol('u')
psi_p = ((2 + u**2) + u * sp.sqrt(u**2 + 4)) / 2      # psi(u)
psi_m = ((2 + u**2) - u * sp.sqrt(u**2 + 4)) / 2      # psi(-u)

f_expr = lambda t: t + 1 / t
fp_expr = lambda t: 1 - 1 / t**2

check("A1 psi(0) = tau", sp.simplify(psi_p.subs(u, 0) - 1) == 0)
check("A1 psi'(0) = 1", sp.simplify(sp.diff(psi_p, u).subs(u, 0) - 1) == 0)
check("A1 f(psi(u)) = f(tau) + kappa u^2",
      sp.simplify(f_expr(psi_p) - (2 + u**2)) == 0)
check("A1 f(psi(-u)) = f(tau) + kappa u^2",
      sp.simplify(f_expr(psi_m) - (2 + u**2)) == 0)
# The chain identity the Lean proof runs on: f'(psi(w)) psi'(w) = 2 kappa w.
check("A1 f'(psi(w)) psi'(w) = 2 kappa w",
      sp.simplify(fp_expr(psi_p) * sp.diff(psi_p, u) - 2 * 1 * u) == 0)
# eq:app-quadratic-limit, here exactly -1 = -4/f''(1)^2 for every u != 0.
ratio = sp.simplify((psi_p - psi_m)**2 / (fp_expr(psi_p) * fp_expr(psi_m)))
check("A1 (z+ - z-)^2 / (f'(z+) f'(z-)) = -4/f''(tau)^2 identically",
      sp.simplify(ratio - sp.Rational(-4, 4)) == 0, f"ratio = {ratio}")
# The paper's normalization zeta_pm = tau +- u + O(u^2) is psi(+-u), not an
# extra hypothesis: the u^1 coefficients are +1 and -1.
ser_p = sp.series(psi_p, u, 0, 3).removeO()
check("A1 psi(u) = tau + u + O(u^2)",
      sp.simplify(sp.diff(ser_p, u).subs(u, 0) - 1) == 0)

# A2.  f(t) = e^t + e^{-2t}.  Critical point tau = log(2)/3; no closed form, so
#      the limit is genuinely asymptotic and is fitted rather than simplified.
tau2 = mlog(2) / 3
f2 = lambda t: mexp(t) + mexp(-2 * t)
f2p = lambda t: mexp(t) - 2 * mexp(-2 * t)
f2pp = lambda t: mexp(t) + 4 * mexp(-2 * t)

check("A2 f'(tau) = 0", abs(f2p(tau2)) < mpf(10) ** (-50))
kap2 = f2pp(tau2) / 2
check("A2 f''(tau) != 0", abs(f2pp(tau2)) > mpf("0.1"))

target2 = -4 / f2pp(tau2) ** 2
prev = None
print(f"      target -4/f''(tau)^2 = {mp.nstr(target2, 20)}")
for k in range(3, 8):
    uu = mpf(10) ** (-k)
    m0 = f2(tau2) + kap2 * uu**2
    # zeta_pm: the two solutions of f(zeta) = f(tau) + kappa u^2 near tau.
    zp = findroot(lambda t: f2(t) - m0, tau2 + uu)
    zm = findroot(lambda t: f2(t) - m0, tau2 - uu)
    val = (zp - zm) ** 2 / (f2p(zp) * f2p(zm))
    err = abs(val - target2)
    if prev is not None:
        # The remainder is O(u), so the error must drop by ~10 per decade.
        check(f"A2 error contracts at u=1e-{k}", err < prev / 5,
              f"err = {mp.nstr(err, 6)}")
    prev = err
check("A2 limit reached", prev < mpf(10) ** (-6), f"final err = {mp.nstr(prev, 6)}")


# ----------------------------------------------------------------------------
# B.  det_fwdDiff_hankel -- the antitriangular core
# ----------------------------------------------------------------------------

print()
print("B)  det_fwdDiff_hankel -- det[Delta^{d+e}F(s)] = (-1)^{m(m-1)/2} (Delta^{m-1}F(s))^m")


def fwd(Q, r, base):
    """r-th iterated forward difference (step 1) of the polynomial Q at `base`.

    Closed form as a binomial sum rather than r nested lambdas: the recursive
    form re-evaluates Q 2^r times and is unusable past r = 8.
    """
    return sp.expand(sum((-1) ** (r - t) * sp.binomial(r, t) * Q.subs(x, base + t)
                         for t in range(r + 1)))


def shift(Q, c):
    """Q(x + c) as a polynomial in x."""
    return sp.expand(Q.subs(x, x + c))


x, s = sp.symbols('x s')

# Coefficient regime.  An m x m determinant in m indeterminate coefficients is
# unusable past m = 4 (7 s at m = 5, minutes at m = 6), so the larger sizes take
# fixed integers instead.  The *shift* s stays an indeterminate at every size --
# that is the variable the n-independence claim is about, and it is the one the
# checks below differentiate in.
SYMBOLIC_UPTO = 4
INTS = [3, -5, 2, 7, -11, 13, -4, 17, 19, -23]


def poly_of_degree_below(m, tag):
    """A generic polynomial of degree < m: indeterminate coefficients while that
    is affordable, fixed integers above it."""
    if m <= SYMBOLIC_UPTO:
        co = sp.symbols(f'{tag}0:{m}')
        return sum(co[i] * x**i for i in range(m)), co
    co = tuple(sp.Integer(INTS[i]) for i in range(m))
    return sum(co[i] * x**i for i in range(m)), co


for m in range(1, 8):
    Q, co = poly_of_degree_below(m, 'b')
    # Delta^m F = 0 for deg F < m.
    check(f"B m={m}: Delta^m F = 0", fwd(Q, m, s) == 0)
    W = sp.Matrix(m, m, lambda d, e: fwd(Q, d + e, s))
    # Antitriangularity: W[d,e] = 0 whenever d+e >= m.
    check(f"B m={m}: W[d,e] = 0 for d+e >= m",
          all(W[d, e] == 0 for d in range(m) for e in range(m) if d + e >= m))
    c = fwd(Q, m - 1, s)
    lhs = sp.expand(W.det())
    rhs = sp.expand((-1) ** (m * (m - 1) // 2) * c**m)
    check(f"B m={m}: determinant value", sp.expand(lhs - rhs) == 0)
    # The last-row expansion the Lean induction performs: drop row m-1 and
    # column 0; the minor is the same matrix one size down for Delta F.
    if m >= 2:
        minor = W.copy()
        minor.row_del(m - 1)
        minor.col_del(0)
        DQ = sp.expand(shift(Q, 1) - Q)
        Wsmall = sp.Matrix(m - 1, m - 1, lambda d, e: fwd(DQ, d + e, s))
        check(f"B m={m}: minor is W_(m-1) for Delta F",
              sp.expand(minor - Wsmall) == sp.zeros(m - 1, m - 1))
        check(f"B m={m}: only entry (m-1,0) survives in the last row",
              all(W[m - 1, e] == 0 for e in range(1, m)))
        check(f"B m={m}: W[m-1,0] = Delta^{m - 1}F(s)", sp.expand(W[m - 1, 0] - c) == 0)

# The exponent bookkeeping of that induction step.
check("B exponent (m-1) + (m-1)(m-2)/2 = m(m-1)/2 for m = 1..200",
      all((m - 1) + (m - 1) * (m - 2) // 2 == m * (m - 1) // 2
          for m in range(1, 201)))


# ----------------------------------------------------------------------------
# C.  hankel_eq_binom_mul -- the Gregory-Newton bridge, and n-independence
# ----------------------------------------------------------------------------

print()
print("C)  Grid Hankel = B W B^T, det B = 1, and Delta^{m-1}Q = (m-1)! lead(Q)")

for m in range(1, 8):
    Q, co = poly_of_degree_below(m, 'c')
    H = sp.Matrix(m, m, lambda i, j: sp.expand(Q.subs(x, s + i + j)))
    Bm = sp.Matrix(m, m, lambda i, d: sp.binomial(i, d))
    W = sp.Matrix(m, m, lambda d, e: fwd(Q, d + e, s))
    check(f"C m={m}: [Q(s+i+j)] = B W B^T",
          sp.expand(H - Bm * W * Bm.T) == sp.zeros(m, m))
    check(f"C m={m}: det B = 1", sp.expand(Bm.det()) == 1)
    # Hence the paper's value, on the grid the lemma actually uses.
    c = fwd(Q, m - 1, s)
    check(f"C m={m}: det[Q(s+i+j)] = (-1)^(m(m-1)/2) (Delta^{m-1}Q)^m",
          sp.expand(sp.expand(H.det()) - (-1) ** (m * (m - 1) // 2) * c**m) == 0)
    # n-independence: Delta^{m-1}Q is the constant (m-1)! * leading coefficient,
    # so the shift s = -n-k drops out of the answer entirely.
    check(f"C m={m}: Delta^{m - 1}Q = (m-1)! lead(Q), free of s",
          sp.expand(c - sp.factorial(m - 1) * co[m - 1]) == 0 and sp.diff(c, s) == 0)

# The manuscript writes the value as (tau^{-(m-1)} phitilde(tau))^m, matching
# because lead(Q_r) = tau^{-(m-1)} phitilde(tau) / (m-1)!.
tau_s, phi_s = sp.symbols('tau phi', nonzero=True)
for m in range(1, 8):
    lead = tau_s ** (-(m - 1)) * phi_s / sp.factorial(m - 1)
    check(f"C m={m}: (m-1)! lead = tau^-(m-1) phi",
          sp.simplify(sp.factorial(m - 1) * lead -
                      tau_s ** (-(m - 1)) * phi_s) == 0)


# ----------------------------------------------------------------------------
# D.  lem:app-infinity / eq:app-R-infinity on a rational Edrei symbol
# ----------------------------------------------------------------------------

print()
print("D)  eq:app-R-infinity -- the principal branch and R(w) = w S(w)")

# f = (1+a1 t)(1+a2 t) / ((1-b1 t)(1-b2 t)), normalized so f(0) = 1.
a1, a2, b1, b2 = mpf("0.7"), mpf("0.25"), mpf("0.4"), mpf("0.15")
fD = lambda t: (1 + a1 * t) * (1 + a2 * t) / ((1 - b1 * t) * (1 - b2 * t))
hD = lambda t: 1 - fD(t)
check("D f(0) = 1 (normalized Edrei symbol)", abs(fD(0) - 1) < mpf(10) ** (-50))
check("D h(0) = 0", abs(hD(0)) < mpf(10) ** (-50))

# d_1 = h'(0) = -(a1 + a2 + b1 + b2), the derivative eq:ak divides by.
d1 = -(a1 + a2 + b1 + b2)
hp0 = (hD(mpf(10) ** (-25)) - hD(-mpf(10) ** (-25))) / (2 * mpf(10) ** (-25))
check("D d_1 = h'(0)", abs(hp0 - d1) < mpf(10) ** (-20),
      f"d_1 = {mp.nstr(d1, 12)}")
check("D d_1 != 0", abs(d1) > mpf("0.1"))


def roots_h(w):
    """All roots of h(t) = w; h(t) - w is a quadratic after clearing poles."""
    t = sp.Symbol('t')
    num = sp.expand((1 - float(b1) * t) * (1 - float(b2) * t)
                    - (1 + float(a1) * t) * (1 + float(a2) * t)
                    - float(w) * (1 - float(b1) * t) * (1 - float(b2) * t))
    return [mpc(complex(r)) for r in sp.Poly(num, t).nroots(n=40)]


# t_1: the branch through 0.  Selected packet for k = 2 is both roots here.
prev_lin, prev_quad = None, None
for kdec in range(2, 7):
    w = mpf(10) ** (-kdec)
    rts = sorted(roots_h(w), key=lambda z: abs(z))
    t1 = rts[0]
    # exists_principal_branch: t_1(w) = w/d_1 + O(w^2).
    lin_err = abs(t1 - w / d1)
    # rootProduct_linear: R(w) = prod of the packet = w S(w), S(0) = Q(0)/d_1.
    R = rts[0] * rts[1]
    Q0 = rts[1] / 1  # the non-vanishing branch tends to Q(0) as w -> 0
    if prev_lin is not None:
        check(f"D t_1(w) - w/d_1 = O(w^2) at w=1e-{kdec}",
              lin_err < prev_lin / 50, f"err = {mp.nstr(lin_err, 6)}")
    prev_lin = lin_err
    last = (t1, R, Q0, w)

t1, R, Q0, w = last
S0 = Q0 / d1
check("D t_1(w)/w -> 1/d_1", abs(t1 / w - 1 / d1) < mpf(10) ** (-4),
      f"t_1/w = {mp.nstr(t1 / w, 12)}, 1/d_1 = {mp.nstr(1 / d1, 12)}")
check("D R(w)/w -> S(0) = Q(0)/d_1 != 0",
      abs(R / w - S0) < mpf(10) ** (-4) and abs(S0) > mpf(10) ** (-6),
      f"R/w = {mp.nstr(R / w, 12)}, S(0) = {mp.nstr(S0, 12)}")
check("D R(w) - S(0) w = O(w^2)", abs(R - S0 * w) < 50 * w**2,
      f"|R - S0 w| = {mp.nstr(abs(R - S0 * w), 6)}, w^2 = {mp.nstr(w**2, 6)}")


# ----------------------------------------------------------------------------

print()
if FAIL:
    raise AssertionError(f"{len(FAIL)} check(s) failed: {FAIL}")
print("PASS  verify_lean_confluence.py")
