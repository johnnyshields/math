#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) -- subsec:operators-q,
q:rank-order; and section 8 (Phase and Cauchy-transform laws) -- subsec:riesz-phase,
cor:phase-density.

q:rank-order asks whether the limiting measures of the geometric q-Edrei model
D_q are CONVEXLY ordered in the rank.  Both are symmetric about 1/2, so the means
agree and one crossing sits at 1/2; with equal means and a single crossing the cut
criterion (Shaked and Shanthikumar, Stochastic Orders, Thm. 3.A.44, condition
(3.A.59)) gives mu_{f,k} <=_cx mu_{f,k+2}.  The only missing sub-statement is

    (T)   F_{k+2} >= F_k   on (0, 1/2),   equivalently  vartheta_{k+2} <= vartheta_k,

with F_k the distribution function of mu_{f,k} and vartheta_k the phase function of
cor:phase-density, F_k = 1 - vartheta_k/pi by the phase law eq:phase-law.

This script verifies (T) and every step of a proof of it.  The proof runs in the
chart of thm:q-rank-order's own proof, continued off the real axis.  With
q = e^{-a}, A_m = (m+1/2)a, ell(x) = log tanh(x/2) and

    t = q^{-k+1/2} e^u,   f_q(t) = -exp L_k(u),
    L_k(u) = sum_{m<k} ell(A_m+u) + sum_{m>=0} ell(A_m-u),

the level equation f_q(t) = -(1-p)/p reads L_k(u) = log((1-p)/p) =: g, and
vartheta_k = arg t = Im u.  Writing u = sigma + i vartheta, s = sin vartheta,
c = cos vartheta, the real and imaginary parts of ell separate:

    Re ell(xi + i vartheta) = R_c(xi) = (1/2) log[(cosh xi - c)/(cosh xi + c)],
    Im ell(xi + i vartheta) = I_s(xi) = arccot(sinh xi / s)  in (0, pi).

So the trajectory of the active pair is the curve Im L_k = 0, i.e.

    Theta_k(sigma) = sum_{m<k} alpha_m - sum_{i>=0} beta_i = 0,
    alpha_m = I_s(A_m + sigma),   beta_i = I_s(A_i - sigma),

and g_k(vartheta) = Re L_k = sum_{m<k} R_c(A_m+sigma) + sum_i R_c(A_i-sigma).
Two consequences are immediate: R_c vanishes identically at c = 0, so
g_k(pi/2) = 0 for every k, which is F_k(1/2) = 1/2 exactly; and
g_k(pi - vartheta) = -g_k(vartheta), which is self-duality.

THE PROOF OF (T).  Interpolate one term at a time, L_{j,eta} = L_j + eta ell(A_j+u),
eta in [0,1], so that eta: 0 -> 1 carries L_j to L_{j+1}.  Along the curve

    d g / d eta = R_c(A_j+sigma) + I_s(A_j+sigma) * Re L' / |Im L'|.

For vartheta in (pi/2, pi) one has c < 0, hence R_c > 0, and I_s > 0 always, and
Im L' < 0 always, so the sign turns entirely on Re L' >= 0.  Now
Re L' = (c/2s) [sum_m w_m sin 2 alpha_m - sum_i sin 2 beta_i], so with c < 0 the
needed sign is the KEY LEMMA

    (K)   sum_m w_m sin 2 alpha_m <= sum_{i>=0} sin 2 beta_i
          whenever the same weighted sums of alpha and beta agree,

with weights w_m = 1 for m < j and w_j = eta.  (K) holds because sigma < 0 forces
alpha_m > beta_m termwise, and

    sum_i sin 2 beta_i - sum_m w_m sin 2 alpha_m
        = 2 [ Int cos 2x d nu_2 - Int cos 2x d nu_1 ]

with nu_1 = sum_m w_m 1_[beta_m, alpha_m] and nu_2 = (1-eta) 1_[0,beta_j] +
sum_{i>j} 1_[0,beta_i] of EQUAL mass; nu_2 is carried by [0, beta_j] where
cos 2x >= cos 2 beta_j, and nu_1 by [beta_j, alpha_0] where cos 2x <= cos 2 beta_j,
the right end because alpha_0 + beta_j <= pi (that is I_s(A_0+sigma) <=
I_s(sigma-A_j), i.e. A_0 + A_j >= 0).

Equivalently (K) says Re L' > 0, i.e. sigma_k is nonincreasing in s: the modulus
|zeta_k(p)| of the active branch falls as p decreases to 1/2 and rises after, so it
is unimodal on the band with its minimum at the self-dual point.  That is the
geometric content, and it is what the right panel of fig:collision-filter draws.

Asserted here:
  A1  the chart identity f_q(q^{-k+1/2} e^u) = -exp L_k(u) at complex u.
  A2  the closed forms R_c, I_s for Re ell, Im ell, and sin(2 I_s)/(2s) for
      d I_s / d s.
  A3  g_k(pi/2) = 0 to working precision for every k and q  (F_k(1/2) = 1/2).
  A4  g_k(pi - vartheta) = -g_k(vartheta)  (self-duality of D_q).
  A5  g_k(0+) = log M_{q,k} and g_k(pi-) = -log M_{q,k}: the chart's endpoints are
      the band endpoints of thm:q-rank-order.
  A6  dg_k/dvartheta = |L'|^2/|Im L'| > 0, matching cor:phase-density's vartheta' < 0.
  B1  F_k from the chart agrees with F_k computed independently, by polynomial
      root-finding on the truncated rational symbol prod_{m<M}(1-q^m t)/(1+q^m t),
      which also certifies that the chart root has MODULUS RANK k.
  C1  sigma_k < 0, and sigma_k strictly increasing in k.
  C2  alpha_m > beta_m termwise; alpha_0 + beta_j < pi; equal masses of nu_1, nu_2.
  C3  the key lemma (K): sum sin 2 beta > sum w sin 2 alpha on the curve.
  C4  Re L' > 0 for vartheta > pi/2 and < 0 for vartheta < pi/2; equivalently
      sigma_k nonincreasing in s, equivalently |zeta_k(p)| unimodal on the band
      with its minimum at p = 1/2.
  C5  d g / d eta > 0 along the one-term homotopy, at eta = 0, 1/2, 1.
  D1  THE TARGET: g_{k+2}(vartheta) > g_k(vartheta) for vartheta in (pi/2, pi) and
      < for vartheta in (0, pi/2), over a wide q sweep and several k.
  D2  the ONE-STEP form g_{k+1} > g_k, k even included: the parity step is not
      essential to the inequality (it is essential only to the existence of a band).
  D3  F_{k+2}(p) >= F_k(p) on (0, 1/2) read in the p variable, saturation included.
  D4  no reversal at the q* ~ 0.0898 of BANK-126: the sign is the same on both sides.
  D5  the second moment is increasing in the rank while the mean stays 1/2: the
      variance ordering that the convex order forces.
  E   refutation hunt: q down to 0.004 and up to 0.98, ranks to 23, and vartheta
      within 1e-6 of pi/2 and of pi, with every sign re-checked one precision up.
  F1  the SECOND derivation's engine, symbolically in sympy: with t = e^(x+i theta),
      delta(y) the phase loss of one Cayley factor and h(s) = arsinh(cot(theta) sin s),
      one has -log|g| = h(delta), h(0) = h(pi) = 0, and
      h''(s) = -c(1+c^2) sin s/(1+c^2 sin^2 s)^{3/2} < 0 on (0,pi), c = cot(theta).
  F2  the ray chart and the L_k chart are the same curve: x = (k-1/2)a + sigma_k,
      S(x) = k pi - Im L_k, and Lambda_k = exp(g_k) computed three ways.
  F3  the majorization: x_(j+1) > x_j + a, delta^(j+1)_m > delta^(j)_(m-1)
      termwise, the prefix sums of A = (pi, delta^(j)) minus B = delta^(j+1) are
      positive and strictly decreasing wherever they are above the truncation
      floor and tend to 0, and Lambda_(j+1) < Lambda_j, at five q and four rays.
  F4  that inequality REVERSES on (pi/2,pi), which is the half (T) asks about.
  H1  the quantile coupling: P_k = 1/(1+Lambda_k) inverts vartheta_k, is self-dual,
      fixes 1/2, and the curves move strictly outward in k at every phase -- the
      pointwise form of (T), with the CDF form's saturation case split gone.
  G1  the centered tail G_k(u) = mu_{f,k}(|p-1/2| > u) equals 2 F_{f,k}(1/2-u) by
      self-duality and atomlessness, so the dominance statement G_{k+2} >= G_k is
      (T) itself read at p = 1/2-u, not a strengthening of it.

mpmath throughout: dps 30 for the sweeps, 40-50 for the identity and formula checks,
and 40-170 in Part E; sympy 1.14 for F1.  The precision is not a formality: the
quantities that decide the sign collapse like q^(k+1/2) sin^2(vartheta), so at
q = 0.004, k = 5, vartheta = pi - 1e-6 the key lemma's margin is about 1e-32
against summands of order
one; dps 30 returns it NEGATIVE, and dps 60 and 120 agree on the positive value.
float64 would manufacture sign changes near p = 1/2 in every case.  Everything
printed is asserted; exit 1 on any failure.
"""
import sys

import mpmath as mp

mp.mp.dps = 30

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def fmt(x, d=12):
    return mp.nstr(x, d)


# ===========================================================================
# the chart:  t = q^{-k+1/2} e^u,   f_q(t) = -exp L_k(u)
# ===========================================================================
def ell(x):
    return mp.log(mp.tanh(x / 2))


def fq(t, q, M=None):
    """f_q(t) = D_q(-t) = prod_{m>=0} (1-q^m t)/(1+q^m t), truncated where the
    factors are 1 to working precision"""
    if M is None:
        M = int(mp.mpf(mp.mp.dps + 12) / (-mp.log10(q))) + 10
    return mp.fprod([(1 - q**m * t) / (1 + q**m * t) for m in range(M)])


_A = {}


def Ams(q, n):
    """A_m = (m+1/2) a, a = -log q, cached and extended on demand"""
    key = (mp.mp.dps, mp.nstr(q, 30))
    a, lst = -mp.log(q), _A.get(key, [])
    while len(lst) < n:
        lst.append(a * (len(lst) + mp.mpf(1) / 2))
    _A[key] = lst
    return lst


def _tailcut(q):
    """I_s and R_c are both bounded by 4 e^{-xi}, so terms past this contribute
    less than 10^{-(dps-8)} in total"""
    return mp.log(4 / ((1 - q) * mp.mpf(10) ** (-(mp.mp.dps - 8))))


class Chart:
    """the trajectory data of L_{j,eta} = L_j + eta ell(A_j + u) at u = sigma + i theta.
    light=True skips the Re parts, which the sigma-solve does not need."""

    def __init__(self, q, j, sigma, theta, eta=0, light=False):
        a = -mp.log(q)
        s, c = mp.sin(theta), mp.cos(theta)
        self.q, self.j, self.a, self.sigma, self.theta = q, j, a, sigma, theta
        self.s, self.c, self.eta = s, c, eta
        xi_max = _tailcut(q) + abs(sigma)
        nb = max(int(xi_max / a) + 2, j + 2)
        A = Ams(q, max(nb, j + 1))

        self.w = [mp.mpf(1)] * j + ([eta] if eta > 0 else [])
        self.alpha, self.Ra, self.pha, self.psa = [], [], [], []
        for m in range(len(self.w)):
            sh = mp.sinh(A[m] + sigma)
            ch = mp.sqrt(1 + sh**2)
            d = sh**2 + s**2
            self.alpha.append(mp.atan2(s, sh))                 # I_s in (0, pi)
            self.pha.append(ch / d)                            # -Im ell'/s
            if not light:
                self.Ra.append(mp.log((ch - c) / (ch + c)) / 2)  # R_c
                self.psa.append(sh / d)                        # Re ell'/c
        self.beta, self.Rb, self.phb, self.psb = [], [], [], []
        for i in range(nb):
            sh = mp.sinh(A[i] - sigma)
            ch = mp.sqrt(1 + sh**2)
            d = sh**2 + s**2
            self.beta.append(mp.atan2(s, sh))
            self.phb.append(ch / d)
            if not light:
                self.Rb.append(mp.log((ch - c) / (ch + c)) / 2)
                self.psb.append(sh / d)

    def Theta(self):
        """Im L"""
        return mp.fsum(w * x for w, x in zip(self.w, self.alpha)) - mp.fsum(self.beta)

    def dTheta(self):
        """Im L'  ( < 0 )"""
        return -self.s * (mp.fsum(w * x for w, x in zip(self.w, self.pha))
                          + mp.fsum(self.phb))

    def P(self):
        """Re L, i.e. g = log((1-p)/p) once Theta = 0"""
        return (mp.fsum(w * x for w, x in zip(self.w, self.Ra)) + mp.fsum(self.Rb))

    def ReLp(self):
        """Re L'"""
        return self.c * (mp.fsum(w * x for w, x in zip(self.w, self.psa))
                         - mp.fsum(self.psb))

    def sinsum(self):
        """(sum_i sin 2 beta_i) - (sum_m w_m sin 2 alpha_m): the key lemma's quantity"""
        return (mp.fsum(mp.sin(2 * b) for b in self.beta)
                - mp.fsum(w * mp.sin(2 * x) for w, x in zip(self.w, self.alpha)))

    def dg_dtheta(self):
        return (self.ReLp() ** 2 + self.dTheta() ** 2) / abs(self.dTheta())

    def dg_deta(self):
        """d g / d eta of the one-term homotopy (needs eta > 0 so the term is present)"""
        return self.Ra[-1] + self.alpha[-1] * self.ReLp() / abs(self.dTheta())


_SIG = {}


def solve_sigma(q, j, theta, eta=0, seed=None):
    """the unique sigma with Theta(sigma) = 0.  Theta is strictly decreasing from
    (j+eta) pi at -infinity to -infinity, and Theta(0) < 0, so bracket then run a
    safeguarded Newton."""
    tol = mp.mpf(10) ** (-mp.mp.dps + 8)
    lo, hi = mp.mpf('-0.25'), mp.mpf(0)
    while Chart(q, j, lo, theta, eta, light=True).Theta() < 0:
        lo *= 2
        assert lo > -mp.mpf(10) ** 5, "no bracket"
    key = (mp.nstr(q, 20), j, mp.nstr(eta, 20))
    sig = seed if seed is not None else _SIG.get(key, (lo + hi) / 2)
    if not lo < sig < hi:
        sig = (lo + hi) / 2
    for _ in range(60):
        ch = Chart(q, j, sig, theta, eta, light=True)
        T = ch.Theta()
        if T > 0:
            lo = sig
        else:
            hi = sig
        if abs(T) < tol:
            break
        nxt = sig - T / ch.dTheta()
        sig = nxt if lo < nxt < hi else (lo + hi) / 2
    ch = Chart(q, j, sig, theta, eta)
    assert abs(ch.Theta()) < mp.mpf(10) ** (-mp.mp.dps + 12), \
        ("Theta not solved", fmt(q, 4), j, fmt(theta, 6), fmt(ch.Theta(), 4))
    _SIG[key] = sig
    return sig, ch


def g_of_theta(q, j, theta, eta=0):
    _, ch = solve_sigma(q, j, theta, eta)
    return ch.P(), ch


def theta_of_g(q, j, g):
    """invert the strictly increasing g_j: safeguarded Newton on the analytic
    derivative |L'|^2/|Im L'| > 0, inside a bracket in vartheta"""
    eps = mp.mpf(10) ** (-mp.mp.dps + 6)
    lo, hi = eps, mp.pi - eps
    assert g_of_theta(q, j, lo)[0] < g < g_of_theta(q, j, hi)[0], \
        ("g outside the band", fmt(q, 4), j, fmt(g, 8))
    th = mp.pi / 2 + mp.atan(g) / 2
    for _ in range(80):
        gg, ch = g_of_theta(q, j, th)
        if gg < g:
            lo = th
        else:
            hi = th
        if abs(gg - g) < mp.mpf(10) ** (-mp.mp.dps + 12):
            break
        nxt = th - (gg - g) / ch.dg_dtheta()
        th = nxt if lo < nxt < hi else (lo + hi) / 2
    assert abs(g_of_theta(q, j, th)[0] - g) < mp.mpf(10) ** (-mp.mp.dps + 14), \
        ("theta not solved", fmt(q, 4), j, fmt(g, 8))
    return th


def Mqk(q, k):
    """M_{q,k} = max Phi_{q,k} = exp L_k(u_k), from the real critical point"""
    a = -mp.log(q)
    N = int(mp.mpf(mp.mp.dps + 20) / (-mp.log10(q))) + 20
    A = Ams(q, N)[:N]

    def Lp(u):
        return (mp.fsum(1 / mp.sinh(A[m] + u) for m in range(k))
                - mp.fsum(1 / mp.sinh(x - u) for x in A))

    lo, hi = -a / 2 + a * mp.mpf(10) ** -25, a / 2 - a * mp.mpf(10) ** -25
    assert Lp(lo) > 0 > Lp(hi)
    for _ in range(160):
        mid = (lo + hi) / 2
        if Lp(mid) > 0:
            lo = mid
        else:
            hi = mid
    u = (lo + hi) / 2
    return mp.exp(mp.fsum([ell(A[m] + u) for m in range(k)] + [ell(x - u) for x in A])), u


print("=" * 78)
print("q:rank-order -- the convex order of the geometric q-Edrei measures.")
print("Target (T):  F_{k+2} >= F_k on (0,1/2), i.e. vartheta_{k+2} <= vartheta_k.")
print("=" * 78)

# ---------------------------------------------------------------------------
print("\n== Part A: the chart, and the two exact symmetries ==")

mp.mp.dps = 50
for q, k, sg, th in [(mp.mpf(1) / 2, 1, mp.mpf('-0.3'), mp.mpf('1.1')),
                     (mp.mpf(1) / 2, 3, mp.mpf('-0.05'), mp.mpf('2.4')),
                     (mp.mpf('0.09'), 5, mp.mpf('-0.7'), mp.mpf('0.4')),
                     (mp.mpf('0.9'), 1, mp.mpf('-1.5'), mp.mpf('1.9'))]:
    t = q ** (-k + mp.mpf(1) / 2) * mp.exp(mp.mpc(sg, th))
    ch = Chart(q, k, sg, th)
    L = ch.P() + mp.mpc(0, 1) * ch.Theta()
    lhs, rhs = fq(t, q), -mp.exp(L)
    check(f"A1 chart identity  q={fmt(q,3)} k={k}: f_q(q^(-k+1/2) e^u) = -exp L_k(u)",
          abs(lhs - rhs) < mp.mpf(10) ** (-mp.mp.dps + 12) * abs(rhs),
          f"|lhs-rhs|/|rhs| = {fmt(abs(lhs - rhs) / abs(rhs), 4)}")
    m0 = min(1, k - 1)
    xi = -mp.log(q) * (m0 + mp.mpf(1) / 2) + sg
    e = ell(mp.mpc(xi, th))
    check(f"A2 Re/Im ell closed forms, and sin(2 I_s)/(2s) = dI_s/ds, at "
          f"xi={fmt(xi,6)}",
          abs(mp.re(e) - ch.Ra[m0]) < mp.mpf('1e-44')
          and abs(mp.im(e) - ch.alpha[m0]) < mp.mpf('1e-44')
          and abs(ch.psa[m0] - mp.sin(2 * ch.alpha[m0]) / (2 * mp.sin(th)))
          < mp.mpf('1e-44'))

for q in [mp.mpf(1) / 2, mp.mpf('0.09'), mp.mpf('0.85')]:
    for k in (1, 3, 5):
        g_half, _ = g_of_theta(q, k, mp.pi / 2)
        check(f"A3 g_k(pi/2) = 0 exactly  q={fmt(q,3)} k={k}   (F_k(1/2) = 1/2)",
              abs(g_half) < mp.mpf(10) ** (-mp.mp.dps + 12), f"g = {fmt(g_half,6)}")
        th = mp.mpf('0.77')
        g1, _ = g_of_theta(q, k, th)
        g2, _ = g_of_theta(q, k, mp.pi - th)
        check(f"A4 g_k(pi-vartheta) = -g_k(vartheta)  q={fmt(q,3)} k={k}",
              abs(g1 + g2) < mp.mpf(10) ** (-mp.mp.dps + 12) * max(1, abs(g1)),
              f"g1+g2 = {fmt(g1 + g2,4)}")

mp.mp.dps = 30
for q in [mp.mpf(1) / 2, mp.mpf('0.2')]:
    for k in (1, 3, 5):
        M, uk = Mqk(q, k)
        g0, ch0 = g_of_theta(q, k, mp.mpf(10) ** -8)
        gpi, _ = g_of_theta(q, k, mp.pi - mp.mpf(10) ** -8)
        check(f"A5 chart endpoints are the band endpoints  q={fmt(q,3)} k={k}",
              abs(g0 - mp.log(M)) < mp.mpf('1e-14')
              and abs(gpi + mp.log(M)) < mp.mpf('1e-14'),
              f"g(0+)={fmt(g0,10)}  log M_qk={fmt(mp.log(M),10)}  "
              f"p_(k,+)={fmt(1 / (1 + M),10)}")
        # A6: g increasing, i.e. cor:phase-density's vartheta' < 0, by finite difference
        h = mp.mpf('1e-8')
        gA, cA = g_of_theta(q, k, mp.mpf('2.0'))
        gB, _ = g_of_theta(q, k, mp.mpf('2.0') + h)
        check(f"A6 dg/dvartheta = |L'|^2/|Im L'| > 0  q={fmt(q,3)} k={k}",
              cA.dg_dtheta() > 0
              and abs((gB - gA) / h - cA.dg_dtheta()) < mp.mpf('1e-6') * cA.dg_dtheta(),
              f"analytic={fmt(cA.dg_dtheta(),10)}  difference={fmt((gB - gA) / h,10)}")

# ---------------------------------------------------------------------------
print("\n== Part B: independent route -- polynomial roots of the truncated symbol ==")
print("   f_M(t) = prod_{m<M} (1-q^m t)/(1+q^m t);  level roots of p A + (1-p) C = 0,")
print("   sorted by modulus.  This certifies the MODULUS RANK of the chart root.")

QT = mp.mpf(1) / 2
MT = 34


def _poly(lin):
    co = [mp.mpf(1)]
    for cc in lin:
        new = [mp.mpf(0)] * (len(co) + 1)
        for i, v in enumerate(co):
            new[i] += v
            new[i + 1] += v * cc
        co = new
    return list(reversed(co))


A_CO = _poly([-QT**m for m in range(MT)])
C_CO = _poly([QT**m for m in range(MT)])


def phase_trunc(p, k):
    co = [(1 - p) * cc + p * aa for aa, cc in zip(A_CO, C_CO)]
    r = sorted(mp.polyroots(co, maxsteps=250, extraprec=600), key=abs)
    t1, t2 = r[k - 1], r[k]
    eq = abs(abs(t1) - abs(t2)) < mp.mpf('1e-12') * abs(t1)
    z = t1 if mp.im(t1) > 0 else t2
    smaller = sum(1 for w in r if abs(w) < abs(t1) * (1 - mp.mpf('1e-12')))
    return mp.arg(z), eq, smaller


for k in (1, 3, 5):
    ok_all, rows = True, []
    for th in [mp.mpf('0.6'), mp.mpf('1.4'), mp.pi / 2, mp.mpf('2.0'), mp.mpf('2.7')]:
        g, ch = g_of_theta(QT, k, th)
        p = 1 / (1 + mp.exp(g))
        thT, eq, smaller = phase_trunc(p, k)
        good = eq and smaller == k - 1 and abs(thT - th) < 40 * QT ** (MT - k)
        ok_all = ok_all and good
        rows.append(f"th={fmt(th,6)} p={fmt(p,10)} |d|={fmt(abs(thT - th),3)} "
                    f"rank={smaller + 1}")
    check(f"B1 k={k}: chart phase = truncated-symbol phase, and modulus rank is k",
          ok_all, f"tol = 40 q^(M-k) = {fmt(40 * QT ** (MT - k), 3)}  " + "  ".join(rows))

# ---------------------------------------------------------------------------
print("\n== Part C: the proof's steps ==")
print("\n-- C0: the three formulas the proof leans on, each against an independent")
print("   route: a central difference, and for Re L' the Cauchy-Riemann partner --")
mp.mp.dps = 40
for q, j, th, eta in [(mp.mpf('0.5'), 3, mp.mpf('2.0'), mp.mpf('0.4')),
                      (mp.mpf('0.5'), 1, mp.mpf('1.7'), mp.mpf('0.9')),
                      (mp.mpf('0.9'), 5, mp.mpf('2.6'), mp.mpf('0.2')),
                      (mp.mpf('0.05'), 3, mp.mpf('2.9'), mp.mpf('0.6'))]:
    h = mp.mpf(10) ** -18
    rel = mp.mpf(10) ** -15
    _, ch = solve_sigma(q, j, th, eta)
    sg = ch.sigma
    # (a) the homotopy derivative
    dg_num = (g_of_theta(q, j, th, eta + h)[0] - g_of_theta(q, j, th, eta - h)[0]) / (2 * h)
    a_ok = abs(ch.dg_deta() - dg_num) < rel * abs(dg_num)
    # (b) Re L', three ways: the term sum, d/dsigma Re L, the sin-2 form, and CR
    dP = (Chart(q, j, sg + h, th, eta).P() - Chart(q, j, sg - h, th, eta).P()) / (2 * h)
    dT = (Chart(q, j, sg, th + h, eta).Theta()
          - Chart(q, j, sg, th - h, eta).Theta()) / (2 * h)
    sin2 = (mp.cos(th) / (2 * mp.sin(th))) * (
        mp.fsum(w * mp.sin(2 * a) for w, a in zip(ch.w, ch.alpha))
        - mp.fsum(mp.sin(2 * b) for b in ch.beta))
    r = ch.ReLp()
    b_ok = all(abs(r - v) < rel * abs(r) for v in (dP, dT, sin2))

    # (c) the key lemma's integral decomposition, with the intervals written out
    def Icos(lo, hi):
        return (mp.sin(2 * hi) - mp.sin(2 * lo)) / 2

    nu1 = mp.fsum(w * Icos(b, a) for w, a, b in zip(ch.w, ch.alpha, ch.beta))
    nu2 = ((1 - eta) * Icos(0, ch.beta[j])
           + mp.fsum(Icos(0, b) for b in ch.beta[j + 1:]))
    mass1 = mp.fsum(w * (a - b) for w, a, b in zip(ch.w, ch.alpha, ch.beta))
    mass2 = (1 - eta) * ch.beta[j] + mp.fsum(ch.beta[j + 1:])
    c_ok = (abs(ch.sinsum() - 2 * (nu2 - nu1)) < rel * abs(ch.sinsum())
            and abs(mass1 - mass2) < mp.mpf('1e-30')
            and ch.alpha[0] + ch.beta[j] < mp.pi
            and all(mp.cos(2 * x) <= mp.cos(2 * ch.beta[j])
                    for x in ch.beta[:j + 1] + ch.alpha)
            and all(mp.cos(2 * x) >= mp.cos(2 * ch.beta[j]) for x in ch.beta[j:]))
    check(f"C0 q={fmt(q,3)} j={j} eta={fmt(eta,2)}: dg/deta, Re L' (4 routes), and "
          f"the nu_1/nu_2 decomposition", a_ok and b_ok and c_ok,
          f"dg/deta={fmt(ch.dg_deta(),14)} vs {fmt(dg_num,14)};  "
          f"Re L'={fmt(r,14)} vs {fmt(dP,14)} vs {fmt(dT,14)} vs {fmt(sin2,14)};  "
          f"sinsum={fmt(ch.sinsum(),14)} vs {fmt(2 * (nu2 - nu1),14)}")
mp.mp.dps = 30
_SIG.clear()

QS = [mp.mpf(x) for x in ('0.02', '0.05', '0.07', '0.0898', '0.093', '0.15',
                          '0.3', '0.5', '0.7', '0.9')]
TH_UP = [mp.mpf(x) for x in ('1.5709', '1.6', '1.8', '2.0', '2.4', '2.8', '3.1',
                             '3.1415')]

for q in QS:
    bad, sigs = [], {}
    for k in (1, 3, 5):
        prev = None
        for n, th in enumerate(TH_UP):
            sig, ch = solve_sigma(q, k, th, seed=prev)
            sigs[(k, n)] = sig
            if not sig < 0:
                bad.append(f"C1 sigma>=0 k={k} th={fmt(th,5)}")
            if not all(a > b for a, b in zip(ch.alpha, ch.beta)):
                bad.append(f"C2 alpha_m<=beta_m k={k}")
            if not ch.alpha[0] + ch.beta[k] < mp.pi:
                bad.append(f"C2 alpha_0+beta_j>=pi k={k}")
            # the two masses differ by exactly Im L, which the solve drove to zero:
            # this checks the bookkeeping identity, not a second numerical fact
            m1 = mp.fsum(a - b for a, b in zip(ch.alpha, ch.beta))
            m2 = mp.fsum(ch.beta[k:])
            if not abs(m1 - m2 - ch.Theta()) < mp.mpf('1e-26'):
                bad.append(f"C2 mass identity k={k} ({fmt(m1 - m2 - ch.Theta(),3)})")
            if not abs(m1 - m2) < mp.mpf('1e-20'):
                bad.append(f"C2 masses differ k={k} ({fmt(m1 - m2,3)})")
            if not ch.sinsum() > 0:
                bad.append(f"C3 key lemma fails k={k} th={fmt(th,5)}")
            if not ch.ReLp() > 0:
                bad.append(f"C4 Re L'<=0 k={k} th={fmt(th,5)}")
            if prev is not None and not sig >= prev - mp.mpf('1e-20'):
                bad.append(f"C4 sigma not monotone in s k={k} th={fmt(th,5)}")
            prev = sig
        # the mirror: sigma is even in vartheta -> pi - vartheta, Re L' odd
        for n in (1, 4):
            th = mp.pi - TH_UP[n]
            sigd, chd = solve_sigma(q, k, th)
            if not (abs(sigd - sigs[(k, n)]) < mp.mpf('1e-20') * max(1, abs(sigd))
                    and chd.ReLp() < 0 and chd.sinsum() > 0):
                bad.append(f"C4 mirror k={k} th={fmt(th,5)}")
        # C5 the homotopy derivative, at three eta and three phases
        for n in (0, 3, 6):
            th = TH_UP[n]
            for eta in (mp.mpf('1e-30'), mp.mpf(1) / 2, mp.mpf(1)):
                _, c2 = solve_sigma(q, k, th, eta)
                if not (c2.dg_deta() > 0 and c2.sinsum() > 0 and c2.ReLp() > 0):
                    bad.append(f"C5 dg/deta<=0 k={k} eta={fmt(eta,3)}")
    for k in (1, 3):
        if not sigs[(k, 3)] < sigs[(k + 2, 3)]:
            bad.append(f"C1 sigma not increasing in k at k={k}")
    check(f"C1-C5 all proof steps hold at q={fmt(q,4)}  (k=1,3,5)", not bad,
          "; ".join(bad[:3]) if bad else "sigma<0 and increasing in k, alpha>beta "
          "termwise, alpha_0+beta_j<pi, equal masses, key lemma, Re L'>0, dg/deta>0")

print("\n-- C4 restated: |zeta_k(p)| is unimodal on the band, minimal at p = 1/2 --")
for q, k in [(mp.mpf(1) / 2, 3), (mp.mpf('0.15'), 1), (mp.mpf('0.8'), 5)]:
    rows, mods = [], []
    for th in [mp.mpf(x) for x in ('0.2', '0.6', '1.0', '1.4', '1.5707963')]:
        g, ch = g_of_theta(q, k, th)
        mods.append(q ** (-k + mp.mpf(1) / 2) * mp.exp(ch.sigma))
        rows.append(f"p={fmt(1 / (1 + mp.exp(g)),8)} |zeta|={fmt(mods[-1],8)}")
    check(f"C4' q={fmt(q,3)} k={k}: |zeta_k| strictly decreasing as p falls to 1/2",
          all(mods[i] > mods[i + 1] for i in range(len(mods) - 1)), "  ".join(rows))

# ---------------------------------------------------------------------------
print("\n== Part D: the target inequality ==")

for q in QS:
    bad, rows = [], []
    for k in (1, 3, 5, 7):
        for th in TH_UP:
            g_lo, _ = g_of_theta(q, k, th)
            g_hi, _ = g_of_theta(q, k + 2, th)
            if not g_hi > g_lo:
                bad.append(f"k={k} th={fmt(th,6)} d={fmt(g_hi - g_lo,4)}")
            if k == 1 and th in (TH_UP[1], TH_UP[4]):
                rows.append(f"th={fmt(th,5)}: g_3-g_1={fmt(g_hi - g_lo,6)}")
        for th in [mp.pi - TH_UP[1], mp.pi - TH_UP[4]]:
            g_lo, _ = g_of_theta(q, k, th)
            g_hi, _ = g_of_theta(q, k + 2, th)
            if not g_hi < g_lo:
                bad.append(f"mirror k={k} th={fmt(th,6)}")
    check(f"D1 q={fmt(q,4)}: g_(k+2) > g_k above pi/2 and < below, k=1,3,5,7",
          not bad, ("; ".join(bad[:3]) if bad else "  ".join(rows)))

for q in [mp.mpf('0.05'), mp.mpf(1) / 2, mp.mpf('0.9')]:
    bad = []
    for k in range(1, 9):
        for th in TH_UP[:6]:
            g_lo, _ = g_of_theta(q, k, th)
            g_hi, _ = g_of_theta(q, k + 1, th)
            if not g_hi > g_lo:
                bad.append(f"k={k}->{k + 1} th={fmt(th,6)} d={fmt(g_hi - g_lo,4)}")
    check(f"D2 q={fmt(q,3)}: the ONE-step g_(k+1) > g_k holds too, k=1..8 "
          f"(parity is not what drives it)", not bad, "; ".join(bad[:3]))

print("\n-- D3: in the p variable, saturation included --")
print("   g runs over the two bands' half-widths -log M_{q,r}: p is below the")
print("   rank-k band for g > G1, below the rank-(k+2) band for g > G2 > G1.")
for q, k in [(mp.mpf(1) / 2, 1), (mp.mpf(1) / 2, 3), (mp.mpf('0.09'), 1),
             (mp.mpf('0.9'), 3)]:
    G1 = -mp.log(Mqk(q, k)[0])
    G2 = -mp.log(Mqk(q, k + 2)[0])
    rows, ok = [], G2 > G1
    for g in [G1 * mp.mpf(x) for x in ('0.3', '0.9', '0.999')] + \
             [(G1 + G2) / 2, G2 * mp.mpf('0.9999'), G2 * mp.mpf('1.001')]:
        p = 1 / (1 + mp.exp(g))

        def F(kk, G):
            return mp.mpf(0) if g >= G else 1 - theta_of_g(q, kk, g) / mp.pi

        Fk, Fk2 = F(k, G1), F(k + 2, G2)
        ok = ok and Fk2 >= Fk
        rows.append(f"p={fmt(p,8)}: F_{k}={fmt(Fk,8)} F_{k + 2}={fmt(Fk2,8)}")
    check(f"D3 q={fmt(q,3)}: F_(k+2) >= F_k on (0,1/2), k={k}", ok,
          f"G1={fmt(G1,8)} G2={fmt(G2,8)}  " + "  ".join(rows))

print("\n-- D4: the q* ~ 0.0898 of BANK-126 is not a turning point for this sign --")
qstar = mp.mpf('0.089801885064822')
bad, rows = [], []
for q in [qstar * mp.mpf('0.5'), qstar * mp.mpf('0.99'), qstar,
          qstar * mp.mpf('1.01'), qstar * 2]:
    for k in (1, 3):
        for th in (mp.mpf('1.9'), mp.mpf('2.9')):
            g_lo, _ = g_of_theta(q, k, th)
            g_hi, _ = g_of_theta(q, k + 2, th)
            if not g_hi > g_lo:
                bad.append(f"q={fmt(q,8)} k={k}")
            if k == 1 and th == mp.mpf('1.9'):
                rows.append(f"q={fmt(q,8)}: {fmt(g_hi - g_lo,6)}")
check("D4 same sign on both sides of q* (the edge-constant reversal does not "
      "touch the CDF order)", not bad, "g_3-g_1 at vartheta=1.9:  " + "  ".join(rows))

print("\n-- D5: the variance ordering the convex order forces --")
for q, k in [(mp.mpf(1) / 2, 1), (mp.mpf('0.2'), 3)]:
    def mom2(kk):
        # p(pi-vartheta) = 1-p(vartheta), so integrate over the upper half only
        def h(t):
            g, _ = g_of_theta(q, kk, t)
            p = 1 / (1 + mp.exp(g))
            return p**2 + (1 - p) ** 2
        return mp.quad(h, [mp.mpf('1e-25'), mp.pi / 2], method='gauss-legendre',
                       maxdegree=3) / mp.pi

    m2a, m2b = mom2(k), mom2(k + 2)
    check(f"D5 q={fmt(q,3)} k={k}: mean 1/2 by A4, and Var_(k+2) > Var_k",
          m2b > m2a,
          f"Var_k={fmt(m2a - mp.mpf(1) / 4,10)}  Var_(k+2)={fmt(m2b - mp.mpf(1) / 4,10)}")

# ---------------------------------------------------------------------------
print("\n== Part E: refutation hunt -- extremes of q, k, and vartheta ==")
print("   The deciding quantities collapse like q^(k+1/2) sin^2(vartheta): at")
print("   q = 0.004, k = 5, vartheta = pi - 1e-6 the key lemma's margin is ~1e-32,")
print("   so dps is raised per case and every sign is re-checked one precision up.")


def probe(q, k, th, dps):
    """(g_(k+2)-g_k, key-lemma margin, Re L') at working precision dps"""
    old_dps = mp.mp.dps
    mp.mp.dps = dps
    _A.clear()
    _SIG.clear()
    g_lo, ch = g_of_theta(q, k, th)
    g_hi, _ = g_of_theta(q, k + 2, th)
    out = (g_hi - g_lo, ch.sinsum(), ch.ReLp())
    mp.mp.dps = old_dps
    _A.clear()
    _SIG.clear()
    return out


bad, rows = [], []
for q, dps in [(mp.mpf('0.004'), 130), (mp.mpf('0.01'), 110),
               (mp.mpf('0.95'), 40), (mp.mpf('0.98'), 40)]:
    for k in (1, 5):
        ths = [(mp.pi / 2 + mp.mpf(10) ** -e, f"pi/2+1e-{e}") for e in (2, 4, 6)] \
            + [(mp.pi - mp.mpf(10) ** -e, f"pi-1e-{e}") for e in (2, 5)]
        for th, lab in ths:
            v = probe(q, k, th, dps)
            w = probe(q, k, th, dps + 40)
            stable = all(abs(x - y) < mp.mpf(10) ** -8 * abs(y) for x, y in zip(v, w))
            if not (all(x > 0 for x in v) and stable):
                bad.append(f"q={fmt(q,4)} k={k} th={lab} "
                           f"({fmt(v[0],3)},{fmt(v[1],3)},{fmt(v[2],3)})"
                           + ("" if stable else " UNSTABLE"))
            if k == 5 and lab == "pi-1e-5":
                rows.append(f"q={fmt(q,4)}: dg={fmt(v[0],3)} key={fmt(v[1],3)}")
check("E1 no counterexample at q in {0.004, 0.01, 0.95, 0.98}, k in {1,5}, "
      "vartheta within 1e-6 of pi/2 and 1e-5 of pi", not bad,
      ("; ".join(bad[:4]) if bad else "k=5 at vartheta=pi-1e-5:  " + "  ".join(rows)))

bad, rows = [], []
for k in (11, 15, 21):
    for th in (mp.mpf('1.58'), mp.mpf('2.5'), mp.mpf('3.1')):
        v = probe(mp.mpf(1) / 2, k, th, 60)
        w = probe(mp.mpf(1) / 2, k, th, 100)
        stable = all(abs(x - y) < mp.mpf(10) ** -8 * abs(y) for x, y in zip(v, w))
        if not (all(x > 0 for x in v) and stable):
            bad.append(f"k={k} th={fmt(th,4)} d={fmt(v[0],4)} key={fmt(v[1],4)}"
                       + ("" if stable else " UNSTABLE"))
        if th == mp.mpf('2.5'):
            rows.append(f"k={k}: {fmt(v[0],4)}")
check("E2 no counterexample at large rank, q=1/2, k in {11,15,21}", not bad,
      "g_(k+2)-g_k at vartheta=2.5:  " + "  ".join(rows))

# ===========================================================================
# Part F: the ray chart -- an independent parametrization of the same curve,
# in which the log-modulus is an explicit CONCAVE function of the phase loss
# ===========================================================================
print("\n== Part F: the ray chart, and the concavity that replaces a TP kernel ==")
print("   t = e^(x+i theta);  each Cayley factor loses phase")
print("   delta(y) = -arg[(1-e^(y+i theta))/(1+e^(y+i theta))] in (0,pi), increasing;")
print("   S(x) = sum_m delta(x - m a) = -arg f_q(e^(x+i theta)) unwrapped, and at the")
print("   turn S(x_j) = j pi the symbol is real of sign (-1)^j and modulus Lambda_j.")
print("   The engine is  -log|g| = h(delta),  h(s) = arsinh(cot(theta) sin s),")
print("   h(0) = h(pi) = 0,  h'' < 0:  Lambda_j is a CONCAVE functional of a phase")
print("   budget of j pi, and one turn to the next is a strict majorization.")


def delta_ray(y, theta):
    """phase loss of one Cayley factor, in (0, pi), strictly increasing in y"""
    return mp.atan2(mp.sin(theta), -mp.sinh(y))


def dprime_ray(y, theta):
    s = mp.sin(theta)
    return s * mp.cosh(y) / (mp.sinh(y) ** 2 + s**2)


def h_ray(s, theta):
    return mp.asinh(mp.cos(theta) / mp.sin(theta) * mp.sin(s))


def _ray_terms(q, x, theta):
    """the delta_m = delta(x - m a) that carry mass, and the count"""
    a = -mp.log(q)
    cut = _tailcut(q)
    out, m = [], 0
    while True:
        y = x - m * a
        if -y > cut and m > 1:
            break
        out.append(delta_ray(y, theta))
        m += 1
    return out, a


def S_ray(q, x, theta):
    return mp.fsum(_ray_terms(q, x, theta)[0])


def solve_xj(q, j, theta):
    """the unique x with S(x) = j pi, by safeguarded Newton"""
    a = -mp.log(q)
    lo, hi = (j - mp.mpf(1) / 2) * a - 1, (j - mp.mpf(1) / 2) * a
    target = j * mp.pi
    while S_ray(q, lo, theta) > target:
        lo -= 1
    while S_ray(q, hi, theta) < target:
        hi += 1
    x = (lo + hi) / 2
    for _ in range(80):
        terms, _ = _ray_terms(q, x, theta)
        F = mp.fsum(terms) - target
        if F > 0:
            hi = x
        else:
            lo = x
        if abs(F) < mp.mpf(10) ** (-mp.mp.dps + 10):
            break
        d = mp.fsum(dprime_ray(x - m * a, theta) for m in range(len(terms)))
        nxt = x - F / d
        x = nxt if lo < nxt < hi else (lo + hi) / 2
    assert abs(S_ray(q, x, theta) - target) < mp.mpf(10) ** (-mp.mp.dps + 12), \
        ("S not solved", fmt(q, 4), j)
    return x


def Lambda_ray(q, j, theta):
    """(x_j, Lambda_j via sum h(delta_m), Lambda_j via the raw product, the deltas)"""
    x = solve_xj(q, j, theta)
    terms, a = _ray_terms(q, x, theta)
    lam_h = mp.exp(-mp.fsum(h_ray(s, theta) for s in terms))
    lam_raw = abs(fq(mp.exp(mp.mpc(x, theta)), q))
    return x, lam_h, lam_raw, terms


# --- F1: (A) the concavity, symbolically ---
import sympy as sp                                                    # noqa: E402

# S = sinh y > 0, s0 = sin theta, c0 = cos theta, so cosh y = sqrt(1+S^2).  The
# sinh-identity is checked by reducing it to a polynomial identity plus two
# positivity facts, rather than asking simplify to undo a sinh of a log.
S, s0, ss, cs = sp.symbols('S s0 s c', positive=True)
c0 = sp.sqrt(1 - s0**2)
C = sp.sqrt(1 + S**2)
# (i) cosh^2 y - cos^2 theta = sinh^2 y + sin^2 theta, so every radicand below is
#     a sum of squares and positive
id_i = sp.simplify((C**2 - c0**2) - (S**2 + s0**2))
# (ii) with X = cos theta/sqrt(sinh^2 y + sin^2 theta) > 0, arsinh X = h means
#     exp(h) = X + sqrt(1+X^2), and exp(2h) = (cosh y + cos theta)/(cosh y - cos theta),
#     which is -2 log|g| = 2h
X = c0 / sp.sqrt(S**2 + s0**2)
id_ii = sp.simplify((X + sp.sqrt(1 + X**2))**2 - (C + c0) / (C - c0))
# (iii) sin(delta) = sin theta/sqrt(sinh^2 y + sin^2 theta), delta = pi - arccot(S/s0)
ys, ts = sp.symbols('y theta', positive=True)
sin_delta = sp.sin(sp.pi - sp.acot(sp.sinh(ys) / sp.sin(ts)))
id_iii = sp.simplify(sp.simplify(sin_delta)
                     - sp.sin(ts) / sp.sqrt(sp.sinh(ys)**2 + sp.sin(ts)**2))
# (iv) the second derivative, and the two vanishing endpoints
hsym = sp.asinh(cs * sp.sin(ss))
hpp_claim = -cs * (1 + cs**2) * sp.sin(ss) / (1 + cs**2 * sp.sin(ss)**2) ** sp.Rational(3, 2)
id_iv = sp.simplify(sp.diff(hsym, ss, 2) - hpp_claim)
ends = (sp.simplify(hsym.subs(ss, 0)), sp.simplify(hsym.subs(ss, sp.pi)))
check("F1 (A) sinh h = cot(theta) sin(delta), h(s) = arsinh(cot(theta) sin s), "
      "h(0) = h(pi) = 0, and h''(s) = -c(1+c^2) sin s/(1+c^2 sin^2 s)^{3/2} < 0",
      id_i == 0 and id_ii == 0 and id_iii == 0 and id_iv == 0 and ends == (0, 0),
      f"sympy residuals: cosh^2-cos^2 {id_i}, exp(2h) {id_ii}, sin(delta) {id_iii}, "
      f"h'' {id_iv}; h(0),h(pi) = {ends}.  h'' < 0 on (0,pi) since sin s > 0 and "
      f"c = cot(theta) > 0 for theta in (0,pi/2)")

# --- F2: the two charts describe the same curve ---
for q, k, th in [(mp.mpf(1) / 2, 3, mp.mpf('1.2')), (mp.mpf('0.09'), 1, mp.mpf('0.7')),
                 (mp.mpf('0.9'), 5, mp.mpf('1.4'))]:
    a = -mp.log(q)
    x, lam_h, lam_raw, terms = Lambda_ray(q, k, th)
    g, ch = g_of_theta(q, k, th)
    # x = (k-1/2) a + sigma_k, S = k pi - Im L_k, Lambda_k = exp(g_k)
    tol = mp.mpf('1e-18')          # the two routes truncate independently
    check(f"F2 q={fmt(q,3)} k={k} theta={fmt(th,4)}: the ray chart and the L_k chart "
          f"are the same curve, and Lambda_k = exp(g_k) three ways",
          abs(x - ((k - mp.mpf(1) / 2) * a + ch.sigma)) < tol * max(1, abs(x))
          and abs(lam_h - lam_raw) < tol * lam_raw
          and abs(lam_h - mp.exp(g)) < tol * lam_h,
          f"x={fmt(x,14)} vs (k-1/2)a+sigma={fmt((k - mp.mpf(1) / 2) * a + ch.sigma,14)};  "
          f"Lambda: sum h(delta)={fmt(lam_h,14)}  |f_q| product={fmt(lam_raw,14)}  "
          f"exp(g_k)={fmt(mp.exp(g),14)}")

# --- F3: (B) the shift bound, the majorization prefix sums, and Lambda_{j+1} < Lambda_j ---
for q in [mp.mpf(x) for x in ('0.02', '0.05', '0.09', '0.5', '0.9')]:
    bad, rows = [], []
    a = -mp.log(q)
    for th in [mp.mpf(x) for x in ('0.2', '0.7', '1.2', '1.5707')]:
        for j in (1, 2, 3, 5):
            xj, lam_j, raw_j, dj = Lambda_ray(q, j, th)
            xj1, lam_j1, raw_j1, dj1 = Lambda_ray(q, j + 1, th)
            if not xj1 > xj + a:
                bad.append(f"shift j={j} th={fmt(th,4)}")
            if not lam_j1 < lam_j:
                bad.append(f"Lambda j={j} th={fmt(th,4)} "
                           f"({fmt(lam_j1 - lam_j,3)})")
            # A = (pi, dj...) against B = dj1..., padded, sorted decreasing already
            n = max(len(dj) + 1, len(dj1)) + 2
            A = ([mp.pi] + list(dj) + [mp.mpf(0)] * n)[:n]
            B = (list(dj1) + [mp.mpf(0)] * n)[:n]
            if not (abs(mp.fsum(A) - (j + 1) * mp.pi) < mp.mpf('1e-20')
                    and abs(mp.fsum(B) - (j + 1) * mp.pi) < mp.mpf('1e-20')):
                bad.append(f"masses j={j} th={fmt(th,4)}")
            if not (A[0] > B[0] and all(B[m] > A[m] for m in range(1, len(dj1)))):
                bad.append(f"termwise j={j} th={fmt(th,4)}")
            # D_N decreases strictly to 0, so positivity is testable only while
            # D_N stays above the truncation floor; past it the proof, not the
            # arithmetic, carries the claim
            floor = mp.mpf('1e-18')
            D, prev, tested = mp.mpf(0), None, 0
            for m in range(n):
                D += A[m] - B[m]
                if abs(D) > floor:
                    if not D > 0:
                        bad.append(f"prefix D_{m}<=0 j={j} th={fmt(th,4)}")
                    if prev is not None and not D < prev:
                        bad.append(f"prefix not decreasing j={j} th={fmt(th,4)}")
                    prev, tested = D, tested + 1
            if not (tested >= 1 and abs(D) < mp.mpf('1e-18')):
                bad.append(f"prefix limit j={j} th={fmt(th,4)} ({fmt(D,3)})")
            if j == 1 and th == mp.mpf('1.2'):
                rows.append(f"th=1.2: Lambda_1={fmt(lam_j,8)} Lambda_2={fmt(lam_j1,8)}")
    check(f"F3 q={fmt(q,4)}: x_(j+1) > x_j + a, A majorizes B strictly, and "
          f"Lambda_(j+1) < Lambda_j  (j=1,2,3,5; four rays)", not bad,
          "; ".join(bad[:3]) if bad else "  ".join(rows))

# --- F4: the inequality REVERSES above pi/2, which is the half (T) needs ---
bad, rows = [], []
for q in [mp.mpf('0.05'), mp.mpf(1) / 2, mp.mpf('0.9')]:
    for th in [mp.pi - mp.mpf(x) for x in ('0.2', '0.7', '1.2')]:
        for j in (1, 3):
            _, lam_j, _, _ = Lambda_ray(q, j, th)
            _, lam_j1, _, _ = Lambda_ray(q, j + 1, th)
            if not (lam_j1 > lam_j and lam_j > 1):
                bad.append(f"q={fmt(q,3)} j={j} th={fmt(th,4)}")
            if j == 1 and th == mp.pi - mp.mpf('1.2'):
                rows.append(f"q={fmt(q,3)}: Lambda_1={fmt(lam_j,8)} "
                            f"Lambda_2={fmt(lam_j1,8)}")
check("F4 on (pi/2,pi) the ray-chart inequality REVERSES to Lambda_(j+1) > Lambda_j, "
      "with Lambda_j > 1 (p < 1/2): that is the half (T) asks about", not bad,
      "; ".join(bad[:3]) if bad else "  ".join(rows))

# ===========================================================================
# Part G: the centered-tail reading of (T) -- is it a STRONGER statement?
# ===========================================================================
print("\n== Part G: the centered tails ==")
print("   mu_{f,k} is atomless on its band (thm:compact-band), so the tail outside")
print("   (1/2-u, 1/2+u) is  G_k(u) = F_{f,k}(1/2-u) + 1 - F_{f,k}(1/2+u), and")
print("   self-duality F_{f,k}(1/2+u) = 1 - F_{f,k}(1/2-u) collapses it to")
print("   G_k(u) = 2 F_{f,k}(1/2-u).  So G_{k+2} >= G_k is (T) at p = 1/2-u:")
print("   the two are EQUIVALENT, not one stronger than the other.")

for q, k in [(mp.mpf(1) / 2, 1), (mp.mpf('0.09'), 1), (mp.mpf('0.7'), 3)]:
    G1 = -mp.log(Mqk(q, k)[0])
    G2 = -mp.log(Mqk(q, k + 2)[0])

    def F_at(kk, pp, G):
        g = mp.log((1 - pp) / pp)
        if g >= G:
            return mp.mpf(0)
        if -g >= G:
            return mp.mpf(1)
        return 1 - theta_of_g(q, kk, g) / mp.pi

    rows, bad = [], []
    for frac in [mp.mpf(x) for x in ('0.15', '0.5', '0.9', '0.99')]:
        u = (mp.mpf(1) / 2) * frac
        lo, hi = mp.mpf(1) / 2 - u, mp.mpf(1) / 2 + u
        for kk, G in ((k, G1), (k + 2, G2)):
            Flo, Fhi = F_at(kk, lo, G), F_at(kk, hi, G)
            if not abs(Fhi - (1 - Flo)) < mp.mpf('1e-20'):
                bad.append(f"duality k={kk} u={fmt(u,5)} ({fmt(Fhi - 1 + Flo,3)})")
            tail_two = Flo + 1 - Fhi
            if not abs(tail_two - 2 * Flo) < mp.mpf('1e-20'):
                bad.append(f"tail identity k={kk} u={fmt(u,5)}")
        Ga = 2 * F_at(k, lo, G1)
        Gb = 2 * F_at(k + 2, lo, G2)
        if not Gb >= Ga:
            bad.append(f"G_(k+2)<G_k u={fmt(u,5)} ({fmt(Gb - Ga,3)})")
        rows.append(f"u={fmt(u,6)}: G_{k}={fmt(Ga,8)} G_{k + 2}={fmt(Gb,8)}")
    check(f"G1 q={fmt(q,3)} k={k}: tail identity G_k(u) = 2 F_(f,k)(1/2-u), and "
          f"G_(k+2) >= G_k -- the same inequality as (T)", not bad,
          "; ".join(bad[:3]) if bad else "  ".join(rows))

# ===========================================================================
# Part H: the quantile-coupling reading -- P_k = 1/(1+Lambda_k) = vartheta_k^{-1}
# ===========================================================================
print("\n== Part H: the quantile coupling ==")
print("   P_k(vartheta) = 1/(1 + Lambda_k(vartheta)) is the inverse of the phase, so")
print("   eq:phase-law reads mu_{f,k} = (P_k)_# dvartheta/pi: one uniform phase")
print("   couples every odd rank.  The pointwise statement |P_(k+2)-1/2| >")
print("   |P_k-1/2| off pi/2 is g_(k+2) > g_k transported by p = 1/(1+e^g), so it")
print("   carries no case split -- the saturation region of the CDF form vanishes.")

for q in [mp.mpf('0.05'), mp.mpf(1) / 2, mp.mpf('0.9')]:
    bad, rows = [], []
    for k in (1, 3, 5):
        half = p_of_theta(q, k, mp.pi / 2)[0] if False else None
        gh, _ = g_of_theta(q, k, mp.pi / 2)
        if not abs(1 / (1 + mp.exp(gh)) - mp.mpf(1) / 2) < mp.mpf('1e-25'):
            bad.append(f"P_k(pi/2)!=1/2 k={k}")
        for th in [mp.mpf(x) for x in ('0.05', '0.6', '1.4', '1.75', '2.5', '3.09')]:
            gk, _ = g_of_theta(q, k, th)
            gk2, _ = g_of_theta(q, k + 2, th)
            Pk = 1 / (1 + mp.exp(gk))
            Pk2 = 1 / (1 + mp.exp(gk2))
            # pointwise outward motion, with no case split anywhere on (0,pi)
            if not abs(Pk2 - mp.mpf(1) / 2) > abs(Pk - mp.mpf(1) / 2):
                bad.append(f"not outward k={k} th={fmt(th,5)}")
            # the coupling is a genuine reparametrization: P_k inverts vartheta_k
            # theta_of_g stops at |g - target| < 10^-(dps-12); dividing by
            # dg/dvartheta that is a few times 1e-19 in vartheta, so 1e-16 here
            if not (mp.mpf(0) < Pk < 1 and abs(theta_of_g(q, k, gk) - th)
                    < mp.mpf('1e-16')):
                bad.append(f"P_k not the inverse k={k} th={fmt(th,5)}")
            # self-duality of the curve
            gm, _ = g_of_theta(q, k, mp.pi - th)
            if not abs(1 / (1 + mp.exp(gm)) - (1 - Pk)) < mp.mpf('1e-22'):
                bad.append(f"P_k(pi-th)!=1-P_k(th) k={k} th={fmt(th,5)}")
            if k == 1 and th == mp.mpf('2.5'):
                rows.append(f"th=2.5: P_1={fmt(Pk,8)} P_3={fmt(Pk2,8)}")
    check(f"H1 q={fmt(q,3)}: P_k(pi/2)=1/2, P_k(pi-th)=1-P_k(th), P_k inverts "
          f"vartheta_k, and the curves move strictly outward with k", not bad,
          "; ".join(bad[:3]) if bad else "  ".join(rows))

print("\n" + "=" * 78)
if FAIL:
    print(f"FAILED {len(FAIL)}:")
    for f in FAIL:
        print("   " + f)
    sys.exit(1)
print("ALL PASS.  (T) holds wherever tested, and two independent derivations of it")
print("hold step by step:")
print("  L_k chart:   sigma_k < 0  =>  alpha_m > beta_m  =>  key lemma (K)")
print("               =>  Re L' > 0  =>  dg/deta > 0  =>  g_(k+2) > g_k above pi/2")
print("  ray chart:   x_(j+1) > x_j + a  =>  A majorizes B strictly, h concave with")
print("               h(0) = h(pi) = 0  =>  Lambda_(j+1) < Lambda_j below pi/2,")
print("               reversing above it")
print("  either one:  =>  |P_(k+2)-1/2| > |P_k-1/2| pointwise off pi/2, hence")
print("               F_(f,k+2) >= F_(f,k) on (0,1/2), hence mu_(f,k) <=_cx")
print("               mu_(f,k+2), by symmetrizing a convex test function.")
print("The uncentered laws stay unordered: their CDFs cross at 1/2 (Part A3).")
print("=" * 78)
