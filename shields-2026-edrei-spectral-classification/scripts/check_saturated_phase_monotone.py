#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) -- subsec:operators-q,
q:rank-order; and section 8 (Phase and Cauchy-transform laws) -- subsec:riesz-phase.

q:rank-order asks "Are the saturated phase functions or the edge constants monotone
in \(k\)?", and the paragraph closing subsec:operators-q says "monotonicity of the
phase functions and of the edge constants is not established".  The word
"saturated" occurs once in the manuscript and is nowhere defined, so the clause
admits two readings, with opposite consequences.  This script settles which
quantity the word can denote, and separates the two halves of the clause.

READING A -- the saturated phase function is vartheta_k extended off its band by
its endpoint values,

    Theta_k(p) = pi           for p <= p_{k,-},
               = vartheta_k(p) on (p_{k,-}, p_{k,+}),
               = 0            for p >= p_{k,+},

which by the phase law eq:phase-law is Theta_k = pi (1 - F_k) with F_k the
distribution function of mu_{f,k}.  Monotonicity in k is then exactly stochastic
ordering, refuted inside prop:rank-increment's own proof.

READING B -- a scalar per k (a total or terminal phase, a phase at a distinguished
point).  Then the crossing does not touch it.

Part A shows every scalar candidate is k-INDEPENDENT, so Reading B has no
nonconstant referent: the total phase variation is pi for every k (the mass
computation in thm:compact-band's proof), the two endpoint values are 0 and pi
for every k (the orientation in cor:phase-density), and the phase at the
self-dual point 1/2 is pi/2 for every k (cor:self-dual with eq:measure-duality).
Part B refutes Reading A's monotonicity from the band endpoints alone.  Part C
takes the edge-constant half of the clause, which no reading disposes of.

Asserted here:
  A1  Theta_k = pi(1 - F_k) off the band as well as on it (the saturated form).
  A2  total phase variation Theta_k(p_{k,-}) - Theta_k(p_{k,+}) = pi for every k.
  A3  the endpoint values are 0 and pi for every k.
  A4  Theta_k(1/2) = pi/2 for every k, exactly (self-duality).
  B1  strict outward nesting of the bands (thm:q-rank-order) at several q.
  B2  Theta_k = 0 < Theta_{k+2} on (p_{k,+}, p_{k+2,+}).
  B3  Theta_k = pi > Theta_{k+2} on (p_{k+2,-}, p_{k,-}).
  B4  hence Theta_{k+2} - Theta_k takes both signs: the saturated phase functions
      are NOT monotone in k, in either direction.
  C1  C_{k,-} = C_{k,+} exactly for the self-dual q-model, by two routes.
  C2  C_{k,+} = (pi^2/2) M_{q,k} (-L_k''(u_k)) / (1+M_{q,k})^2, checked against a
      direct evaluation of (pi^2/2) p_{k,+}^2 f''(tau_{k,+}) tau_{k,+}^2.
  C3  the sign of C_{k,+} - C_{infty,+} is the sign of
      B_q = (1-M_q)/(1+M_q) - 1/A_q,  A_q = -L_inf''(0),
      so the DIRECTION of monotonicity in k depends on q: there is a q* near
      0.093 at which it reverses.  Computational, not proved.

Model:  D_q(z) = prod_{m>=0} (1+q^m z)/(1-q^m z),  f_q(t) = D_q(-t).
Exact route (Parts B, C): the L-representation of verify_qmodel.py,
  f_q(q^{-k}s) = -Phi_{q,k}(s),  L_k(u) = log Phi_{q,k}(sqrt q e^u),
  L_k(u) = sum_{m<k} ell(A_m+u) + sum_{m>=0} ell(A_m-u),  ell(x) = log tanh(x/2),
  M_{q,k} = exp L_k(u_k) = max Phi,  p_{k,+} = 1/(1+M_{q,k}),  p_{k,-} = 1-p_{k,+}.
Truncated route (Part A, and the C2 cross-check): the rational self-dual symbol
  f_M(t) = prod_{m<M} (1-q^m t)/(1+q^m t), whose level roots are the roots of
  p A + (1-p) C.  q^M is reported so the truncation is visible.

mpmath throughout.  Everything printed is asserted; exit 1 on any failure.
"""
import sys

import mpmath as mp

mp.mp.dps = 50

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def fmt(x, d=12):
    return mp.nstr(x, d)


# ===========================================================================
# exact q-model via the L-representation
# ===========================================================================
def ell(x):
    return mp.log(mp.tanh(x / 2))


def ellp(x):
    return 1 / mp.sinh(x)


def ellpp(x):
    return -mp.cosh(x) / mp.sinh(x) ** 2


def _Ntrunc(q):
    """terms until ell(A_m) ~ -2 q^{m+1/2} is below the working precision"""
    return int(mp.mpf(mp.mp.dps + 20) / (-mp.log10(q))) + 20


def Am(a, m):
    return a * (m + mp.mpf(1) / 2)


_AM_CACHE = {}


def _Ams(q):
    """the A_m = a(m+1/2), m < N(q), cached: N runs to ~1500 at q = 0.9"""
    key = (mp.mp.dps, mp.nstr(q, 30))
    if key not in _AM_CACHE:
        a = -mp.log(q)
        _AM_CACHE[key] = [Am(a, m) for m in range(_Ntrunc(q))]
    return _AM_CACHE[key]


def _L(u, q, k, d):
    """d-th derivative of L_k at u; d in {0,1,2}"""
    A = _Ams(q)
    g = (ell, ellp, ellpp)[d]
    sgn = mp.mpf(-1) ** d
    s1 = mp.fsum(g(A[m] + u) for m in range(k))
    s2 = mp.fsum(g(A[m] - u) for m in range(len(A)))
    return s1 + sgn * s2


def Aq(q):
    """A_q = -L_inf''(0) = -2 sum ell''(A_m) > 0"""
    a = -mp.log(q)
    return -2 * mp.fsum(ellpp(Am(a, m)) for m in range(_Ntrunc(q)))


def Mq(q):
    """M_q = ((sqrt q;q)_inf/(-sqrt q;q)_inf)^2"""
    return (mp.qp(mp.sqrt(q), q) / mp.qp(-mp.sqrt(q), q)) ** 2


def maximizer(q, k):
    """L_k is strictly concave on (-A_0, A_0) with L_k' -> +inf at the left end and
    -inf at the right, so the maximizer is bracketed and bisection is safe.  A
    secant solver leaves the strip and takes the log of a negative tanh."""
    a = -mp.log(q)
    lo, hi = -a / 2, a / 2
    e = a / 2 * mp.mpf(10) ** -30
    lo, hi = lo + e, hi - e
    flo = _L(lo, q, k, 1)
    assert flo > 0 > _L(hi, q, k, 1), "L_k' does not change sign on the strip"
    for _ in range(45):                      # bracket down to ~1e-14 of the strip
        mid = (lo + hi) / 2
        if _L(mid, q, k, 1) > 0:
            lo = mid
        else:
            hi = mid
    u = (lo + hi) / 2                        # then Newton, L_k'' being to hand
    for _ in range(6):
        du = _L(u, q, k, 1) / _L(u, q, k, 2)
        u -= du
        if abs(du) < abs(u) * mp.mpf(10) ** (-mp.mp.dps - 5):
            break
    assert lo <= u <= hi and abs(_L(u, q, k, 1)) < mp.mpf(10) ** (-mp.mp.dps + 12), \
        ("maximizer not converged", fmt(q, 4), k)
    return u


def band_data(q, k):
    """(M_{q,k}, u_k, p_{k,+}, p_{k,-}, C_{k,+}) for the exact q-model"""
    u = maximizer(q, k)
    M = mp.exp(_L(u, q, k, 0))
    Lpp = _L(u, q, k, 2)
    pp = 1 / (1 + M)
    Cp = mp.pi ** 2 / 2 * M * (-Lpp) / (1 + M) ** 2
    return M, u, pp, 1 - pp, Cp


# ===========================================================================
# truncated rational symbol, for the phase function itself
# ===========================================================================
QT = mp.mpf(1) / 2
MT = 26


def _poly(lin):
    """coefficients, highest first, of prod (1 + c t)"""
    co = [mp.mpf(1)]
    for c in lin:
        new = [mp.mpf(0)] * (len(co) + 1)
        for i, v in enumerate(co):
            new[i] += v
            new[i + 1] += v * c
        co = new
    return list(reversed(co))


A_CO = _poly([-QT**m for m in range(MT)])
C_CO = _poly([QT**m for m in range(MT)])


def fT(t):
    return mp.fprod((1 - QT**m * t) / (1 + QT**m * t) for m in range(MT))


def fTp(t):
    s = mp.fsum([-QT**m / (1 - QT**m * t) for m in range(MT)]
                + [-QT**m / (1 + QT**m * t) for m in range(MT)])
    return fT(t) * s


def level_roots(p):
    co = [(1 - p) * c + p * a for a, c in zip(A_CO, C_CO)]
    return sorted(mp.polyroots(co, maxsteps=500, extraprec=800), key=abs)


def Theta(p, k):
    """the saturated phase Theta_k(p): arg of the upper member of the active
    rank-(k,k+1) pair inside the band, pi below it, 0 above it."""
    r = level_roots(p)
    t1, t2 = r[k - 1], r[k]
    equimodular = abs(abs(t1) - abs(t2)) < mp.mpf(10) ** -14 * abs(t1)
    nonreal = abs(mp.im(t1)) > mp.mpf(10) ** -16 * abs(t1)
    if equimodular and nonreal:
        z = t1 if mp.im(t1) > 0 else t2
        return mp.arg(z)
    # off the band the pair is two real roots of distinct modulus: saturated
    return mp.mpf(0) if mp.re(t1) > 0 else mp.pi


def bandT(k):
    """band endpoints of the TRUNCATED symbol, from its own critical points"""
    xs = sorted([QT ** (-m) for m in range(MT)])
    e = mp.mpf(10) ** -20

    def bis(lo, hi):
        flo = fTp(lo)
        assert flo * fTp(hi) < 0
        for _ in range(250):
            mid = (lo + hi) / 2
            if fTp(mid) * flo <= 0:
                hi = mid
            else:
                lo, flo = mid, fTp(mid)
        return (lo + hi) / 2

    tp = bis(xs[k - 1] + e, xs[k] - e)
    tm = -tp  # f_M(-t) = 1/f_M(t): the negative critical point is the reflection
    return 1 / (1 - fT(tm)), 1 / (1 - fT(tp)), tp


print("=" * 78)
print("q:rank-order -- what \"saturated phase function\" can denote, and the")
print("edge-constant half of the clause.  Geometric q-Edrei model of thm:q-rank-order.")
print("=" * 78)

# ---------------------------------------------------------------------------
print(f"\n== Part A: Reading B has no nonconstant referent  (truncated symbol, "
      f"q={fmt(QT,3)}, M={MT}, q^M={fmt(QT**MT,3)}) ==")
RK = (1, 3, 5)
bT = {}
for k in RK:
    pm, pp, tp = bandT(k)
    bT[k] = (pm, pp, tp)
    print(f"     k={k}:  I_k = [{fmt(pm,14)}, {fmt(pp,14)}]   tau_{{k,+}} = {fmt(tp,14)}")
    check(f"k={k}: truncated symbol is self-dual, p_{{k,-}} = 1 - p_{{k,+}}",
          abs(pm - (1 - pp)) < mp.mpf(10) ** -30)

print("\n-- A1: Theta_k = pi(1-F_k) on and OFF the band (the saturated form) --")
for k in RK:
    pm, pp, _ = bT[k]
    w = pp - pm
    pts = [pm - w / 4, pm + w / 100, pm + w / 3, mp.mpf(1) / 2, pp - w / 5, pp + w / 4]
    ok = True
    rows = []
    for p in pts:
        th = Theta(p, k)
        # F_k read off the phase law eq:phase-law: F_k = 1 - Theta_k/pi
        Fk = 1 - th / mp.pi
        inside = pm < p < pp
        good = (mp.mpf(0) <= Fk <= 1) and (
            (0 < Fk < 1) if inside else (Fk in (mp.mpf(0), mp.mpf(1)) or Fk * (1 - Fk) == 0))
        rows.append(f"p={fmt(p,8)} Theta/pi={fmt(th / mp.pi, 8)}")
        ok = ok and good
    check(f"k={k}: Theta_k/pi in [0,1] everywhere, interior strictly, saturated outside", ok,
          "  ".join(rows))

print("\n-- A2/A3: total phase variation, and the endpoint values --")
for k in RK:
    pm, pp, _ = bT[k]
    w = pp - pm
    g = mp.mpf('1e-20')
    lo = Theta(pm + w * g, k)
    hi = Theta(pp - w * g, k)
    tot = lo - hi
    check(f"k={k}: total variation Theta_k(p_-)-Theta_k(p_+) = pi (mass 1)",
          abs(tot - mp.pi) < mp.mpf('1e-8'),
          f"variation={fmt(tot,16)}  pi-variation={fmt(mp.pi-tot,4)}  (gap 1e-20 of the band; "
          f"the deficit is the square-root edge law, ~ pi sqrt(gap))")
    # the deficit itself obeys the square-root edge density of eq:density-upper
    g2 = g * 100
    d1 = mp.pi - (Theta(pm + w * g, k) - Theta(pp - w * g, k))
    d2 = mp.pi - (Theta(pm + w * g2, k) - Theta(pp - w * g2, k))
    check(f"k={k}: the endpoint deficit scales as sqrt(gap) (eq:density-upper), ratio 10",
          abs(d2 / d1 - 10) < mp.mpf('0.05'), f"d(100g)/d(g) = {fmt(d2/d1,8)}")
    check(f"k={k}: saturated endpoint values are exactly pi and 0",
          Theta(pm - w / 10, k) == mp.pi and Theta(pp + w / 10, k) == mp.mpf(0),
          f"Theta(p_- - )={fmt(Theta(pm - w / 10, k), 6)}  Theta(p_+ + )={fmt(Theta(pp + w / 10, k), 6)}")

print("\n-- A4: the phase at the self-dual point is pi/2 for EVERY k --")
half_vals = []
for k in RK:
    th = Theta(mp.mpf(1) / 2, k)
    half_vals.append(th)
    check(f"k={k}: Theta_k(1/2) = pi/2 exactly (cor:self-dual, eq:measure-duality)",
          abs(th - mp.pi / 2) < mp.mpf(10) ** -25,
          f"Theta_k(1/2)/pi = {fmt(th / mp.pi, 25)}")
check("Theta_k(1/2) is k-independent: no scalar reading of \"saturated phase\" varies with k",
      max(abs(a - b) for a in half_vals for b in half_vals) < mp.mpf(10) ** -25,
      "spread = " + fmt(max(abs(a - b) for a in half_vals for b in half_vals), 4))

# ---------------------------------------------------------------------------
print("\n== Part B: the saturated phase functions are NOT monotone in k ==")
QS = [mp.mpf('0.05'), mp.mpf('0.3'), mp.mpf('0.5'), mp.mpf('0.7')]
for q in QS:
    P = {}
    for k in (1, 3, 5, 7):
        P[k] = band_data(q, k)[2]
    check(f"q={fmt(q,4)}: B1 strict outward nesting p_{{k,+}} < p_{{k+2,+}} (thm:q-rank-order)",
          all(P[k] < P[k + 2] for k in (1, 3, 5)),
          "  ".join(f"p{k}+={fmt(P[k], 14)}" for k in (1, 3, 5, 7)))

print("\n-- B2/B3/B4: sign of Theta_{k+2}-Theta_k at the two saturated ends --")
for k in (1, 3):
    pm, pp, _ = bT[k]
    pm2, pp2, _ = bT[k + 2]
    # just inside the outer band's upper end, outside the inner band's
    pu = (pp + pp2) / 2
    pl = (pm + pm2) / 2
    check(f"k={k}: p_{{k,+}} < p < p_{{k+2,+}} gives Theta_k = 0 < Theta_{{k+2}}",
          Theta(pu, k) == mp.mpf(0) and Theta(pu, k + 2) > 0,
          f"p={fmt(pu,12)}  Theta_{k}={fmt(Theta(pu,k),6)}  Theta_{k+2}={fmt(Theta(pu,k+2),10)}")
    check(f"k={k}: p_{{k+2,-}} < p < p_{{k,-}} gives Theta_k = pi > Theta_{{k+2}}",
          Theta(pl, k) == mp.pi and Theta(pl, k + 2) < mp.pi,
          f"p={fmt(pl,12)}  Theta_{k}/pi={fmt(Theta(pl,k)/mp.pi,6)}  "
          f"Theta_{k+2}/pi={fmt(Theta(pl,k+2)/mp.pi,10)}")
    F = lambda p, r: 1 - Theta(p, r) / mp.pi
    d_up = Theta(pu, k + 2) - Theta(pu, k)
    d_lo = Theta(pl, k + 2) - Theta(pl, k)
    check(f"k={k}: Theta_{{k+2}}-Theta_k takes BOTH signs -- not monotone in k",
          d_up > 0 > d_lo, f"+{fmt(d_up,8)} at the top, {fmt(d_lo,8)} at the bottom")
    check(f"k={k}: this is prop:rank-increment's CDF crossing verbatim -- Theta=pi(1-F), so "
          f"F_{k+2} < 1 = F_k just inside the right end and F_{k+2} > 0 = F_k just inside the left",
          F(pu, k) == 1 and F(pu, k + 2) < 1 and F(pl, k) == 0 and F(pl, k + 2) > 0,
          f"top: F_{k}={fmt(F(pu,k),4)} F_{k+2}={fmt(F(pu,k+2),8)}   "
          f"bottom: F_{k}={fmt(F(pl,k),4)} F_{k+2}={fmt(F(pl,k+2),8)}")

print("\n-- B5: the UNSATURATED reading fails too: restricted to I_k, where both")
print("       phases are defined, vartheta_{k+2}-vartheta_k still crosses, and by")
print("       self-duality it crosses exactly at p = 1/2 --")
for k in (1, 3):
    pm, pp, _ = bT[k]
    w = pp - pm
    pl, pu = pm + w / 50, pp - w / 50
    dl = Theta(pl, k + 2) - Theta(pl, k)
    du = Theta(pu, k + 2) - Theta(pu, k)
    dh = Theta(mp.mpf(1) / 2, k + 2) - Theta(mp.mpf(1) / 2, k)
    check(f"k={k}: on I_k, vartheta_{{k+2}}-vartheta_k < 0 near p_{{k,-}} and > 0 near "
          f"p_{{k,+}} -- no monotone order on the common domain either",
          dl < 0 < du,
          f"at p_-+w/50: {fmt(dl,8)}   at p_+-w/50: {fmt(du,8)}")
    check(f"k={k}: the crossing sits exactly at p = 1/2 "
          f"(vartheta_k(1/2) = pi/2 for every k, by self-duality)",
          abs(dh) < mp.mpf(10) ** -25, f"vartheta_{k+2}(1/2)-vartheta_{k}(1/2) = {fmt(dh,4)}")
print("       A third reading -- monotonicity of vartheta_k in p -- is not open either:")
print("       cor:phase-density proves vartheta_k' < 0 throughout the band.")
for k in RK:
    pm, pp, _ = bT[k]
    w = pp - pm
    ps = [pm + w * mp.mpf(t) for t in ('0.1', '0.3', '0.5', '0.7', '0.9')]
    ths = [Theta(x, k) for x in ps]
    check(f"k={k}: vartheta_k is strictly decreasing in p (cor:phase-density, proved)",
          all(ths[i] > ths[i + 1] for i in range(len(ths) - 1)),
          "  ".join(fmt(t, 8) for t in ths))

# ---------------------------------------------------------------------------
print("\n== Part C: the edge constants C_{k,pm} ==")
print("\n-- C1: C_{k,-} = C_{k,+} exactly for the self-dual model --")
for k in RK:
    pm, pp, tp = bT[k]
    tm = -tp
    f2p = mp.diff(fT, tp, 2)
    f2m = mp.diff(fT, tm, 2)
    Cp = mp.pi ** 2 / 2 * pp ** 2 * f2p * tp ** 2
    Cm = -mp.pi ** 2 / 2 * pm ** 2 * f2m * tm ** 2
    check(f"k={k}: tau_{{k,-}} = -tau_{{k,+}} and f''(tau_-) = -f''(tau_+)/M^2 "
          f"(from f(-t)=1/f(t)), hence C_{{k,-}} = C_{{k,+}}",
          abs(Cp - Cm) < mp.mpf(10) ** -20 * Cp,
          f"C+={fmt(Cp,20)}  C-={fmt(Cm,20)}")

print("\n-- C2: two routes to C_{k,+}: L_k'' against direct f'' tau^2 --")
for k in RK:
    pm, pp, tp = bT[k]
    Cdirect = mp.pi ** 2 / 2 * pp ** 2 * mp.diff(fT, tp, 2) * tp ** 2
    _, _, ppL, _, CL = band_data(QT, k)
    rel = abs(Cdirect - CL) / CL
    # omitting the factors m >= M multiplies f by 1 - 2 t q^M/(1-q) + O(q^{2M}),
    # and t = tau_{k,+} is of size q^{-k+1/2}, so the truncation bound is
    tol = 10 * QT ** (MT - k) / (1 - QT)
    check(f"k={k}: |C_direct - C_L|/C below the truncation bound 10 q^(M-k)/(1-q)",
          rel < tol,
          f"C_direct={fmt(Cdirect,18)}  C_L={fmt(CL,18)}  rel={fmt(rel,4)}  bound={fmt(tol,4)}")

print("\n-- C3: monotonicity in k, and the criterion B_q for its DIRECTION --")
print("     B_q = (1-M_q)/(1+M_q) - 1/A_q ;   sign(C_{k,+} - C_inf) = sign(B_q)")
KS = (1, 3, 5, 7, 9, 11)
QGRID = [mp.mpf(s) for s in ('0.02', '0.05', '0.07', '0.09', '0.093', '0.10', '0.15', '0.3', '0.5', '0.7', '0.9')]
for q in QGRID:
    M_, A_ = Mq(q), Aq(q)
    Bq = (1 - M_) / (1 + M_) - 1 / A_
    Cinf = mp.pi ** 2 / 2 * M_ * A_ / (1 + M_) ** 2
    Cs = [band_data(q, k)[4] for k in KS]
    incr = all(Cs[i + 1] > Cs[i] for i in range(len(Cs) - 1))
    decr = all(Cs[i + 1] < Cs[i] for i in range(len(Cs) - 1))
    tailsign = mp.sign(Cs[-1] - Cinf)
    print(f"\n     q={fmt(q,5)}:  M_q={fmt(M_,10)}  A_q={fmt(A_,10)}  B_q={fmt(Bq,10)}  "
          f"C_inf={fmt(Cinf,12)}")
    print("       " + "  ".join(f"C_{k}={fmt(Cs[i],10)}" for i, k in enumerate(KS)))
    check(f"q={fmt(q,5)}: C_{{k,+}} -> C_inf and sign(C_{{k,+}}-C_inf) = sign(B_q)",
          tailsign == mp.sign(Bq) and abs(Cs[-1] - Cinf) < abs(Cs[0] - Cinf),
          f"C_11-C_inf={fmt(Cs[-1]-Cinf,6)}  monotone: "
          f"{'increasing' if incr else ('decreasing' if decr else 'NEITHER')}")

print("\n-- C3b: the direction reverses, so no q-uniform answer exists --")
lo, hi = mp.mpf('0.05'), mp.mpf('0.15')


def Bfun(q):
    M_ = Mq(q)
    return (1 - M_) / (1 + M_) - 1 / Aq(q)


check("B_q < 0 at q=0.05 (C_{k,+} increasing in k) and B_q > 0 at q=0.15 (decreasing)",
      Bfun(lo) < 0 < Bfun(hi), f"B_0.05={fmt(Bfun(lo),8)}  B_0.15={fmt(Bfun(hi),8)}")
qstar = mp.findroot(Bfun, (mp.mpf('0.08'), mp.mpf('0.10')), solver='anderson')
check("a reversal point q* exists in (0.05, 0.15)", lo < qstar < hi,
      f"q* = {fmt(qstar,14)}   A_q*(1-M_q*)/(1+M_q*) = "
      f"{fmt(Aq(qstar)*(1-Mq(qstar))/(1+Mq(qstar)),14)}")
Cs_lo = [band_data(lo, k)[4] for k in KS]
Cs_hi = [band_data(hi, k)[4] for k in KS]
check("at q=0.05 the sequence C_{k,+} is strictly increasing in k",
      all(Cs_lo[i + 1] > Cs_lo[i] for i in range(len(Cs_lo) - 1)),
      "  ".join(f"{fmt(c,8)}" for c in Cs_lo))
check("at q=0.15 the sequence C_{k,+} is strictly decreasing in k",
      all(Cs_hi[i + 1] < Cs_hi[i] for i in range(len(Cs_hi) - 1)),
      "  ".join(f"{fmt(c,8)}" for c in Cs_hi))
Cs_st = [band_data(qstar, k)[4] for k in KS]
print("     at q = q* the first-order term vanishes; the sequence there is")
print("       " + "  ".join(f"C_{k}={fmt(Cs_st[i],12)}" for i, k in enumerate(KS)))

print("\n" + "=" * 78)
if FAIL:
    print(f"FAILURES ({len(FAIL)}):")
    for n in FAIL:
        print("  - " + n)
    sys.exit(1)
print("ALL CHECKS PASS")
