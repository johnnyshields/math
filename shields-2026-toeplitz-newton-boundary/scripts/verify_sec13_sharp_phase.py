r"""Paper section 4 (Möbius collapse and universal point-to-band opening) -- sec:mobius-opening.

Sharp uniform phase exponent in lem:mobius-quadratic-packet.

Paper: section 4 (sec:mobius-opening) -- lem:mobius-quadratic-packet,
eq:mobius-raw-normal-form, eq:mobius-centered-normal-form,
eq:mobius-root-phase-estimate, eq:mobius-cdf-estimate, thm:square-root-opening.

The lemma proves  arg zeta_D(x) = arccos x + O(E^{1/4})  uniformly on [-1,1].
This script verifies the sharp form

    arg zeta_D(x) - arccos x = -(K + N) sqrt(1 - x^2) + O(E),          (*)
    K = (a1 EA - b1 EC)/r,      N = c_3(p_0)/r^3,      both O(E^{1/2}),

so the uniform exponent is 1/2, with an endpoint-degenerate profile, and every
step of the proposed proof:

  A  band endpoints and endpoint exactness.  p = p_+ (resp. p_-) carries a
     REAL double zero of H_p at tau_+ > 0 (resp. tau_- < 0).  Since x = +-1
     means p = p_+- by the definition of m and eta, arg zeta_D(+-1) = 0, pi
     EXACTLY.  Checked through the contour route, which never sees tau_+-.

  B  the elementary symmetric functions sigma = s_+ + s_-, pi_0 = s_+ s_- of
     the two small zeros of Phi_x(s) = H_{m+eta x}(s/r) obey
         sigma = 2x + O(E^{1/2}),  pi_0 = 1 + O(E^{1/2}),
     TOGETHER with their x-derivatives, uniformly through x = +-1: no E^{1/4}
     loss.  Two independent routes (Cauchy contour on |s| = 2 vs. root finding).

  C  Psi := sigma/(2 sqrt(pi_0)) satisfies Psi(+-1) = +-1 exactly, and hence
     |Psi(x) - x| <= C E^{1/2} (1 - |x|)  by the mean value theorem.

  D  cos(arg zeta_D(x)) = Psi(x) identically on the conjugate range, and
         |cos u - cos v| >= (2/pi^2) min(v, pi - v) |u - v|
     converts C into (*) with no square-root loss.

  E  centering orders  eta = 2r + O(E^{3/2})  and
     m = p_0 + c_3(p_0)/r^2 + 2(a1 EA - b1 EC) + O(E^{3/2}).

  F  density  d mu~/dx = (1 + O(E^{1/2}))/(pi sqrt(1 - x^2))  uniformly on
     (-1,1), and the absolute O(E^{1/2}) form on compact subsets.

  G  the same rates on configurations that break every degeneracy the earlier
     scripts inherited: alpha_1 = A + sqrt(E) (not A + O(E)), gamma > 0, one
     residual factor, long residual tails, strongly asymmetric a1/b1.

  H  crossed family: K + N = 0 and the phase error vanishes identically.
"""

import mpmath as mp

mp.mp.dps = 60

TOL = mp.mpf(10) ** (-30)
NCONT = 160  # trapezoid points on |s| = 2; error ~ 2^{-NCONT}


def hdr(s):
    print("\n" + "=" * 74)
    print(s)
    print("=" * 74)


def loglog_slope(pts):
    (x1, y1), (x2, y2) = pts[0], pts[-1]
    return (mp.log(y2) - mp.log(y1)) / (mp.log(x2) - mp.log(x1))


# ------------------------------------------------------------------ symbols
def make(E, split=mp.mpf("0.5"), gfrac=0, aw=(7, 3), bw=(6, 4),
         du=None, A0=mp.mpf("0.6"), B0=mp.mpf("0.4")):
    """A symbol on the slice gamma + sum alpha + sum beta = 1 with E(D) = E.

    split: fraction of E carried by E_A.  gfrac: fraction of E_A carried by
    gamma.  aw, bw: weights of the residual factors.  du(E): the O(sqrt E)
    deviation of the alpha_1 : beta_1 ratio from A0 : B0.
    """
    E = mp.mpf(E)
    split = mp.mpf(split)
    EA, EC = E * split, E * (1 - split)
    gamma = EA * mp.mpf(gfrac)
    rest = EA - gamma
    al_res, be_res = [], []
    if rest > 0 and aw:
        sw = mp.fsum([mp.mpf(w) for w in aw])
        al_res = [rest * mp.mpf(w) / sw for w in aw]
    if EC > 0 and bw:
        sw = mp.fsum([mp.mpf(w) for w in bw])
        be_res = [EC * mp.mpf(w) / sw for w in bw]
    u = A0 + (du(E) if du else mp.mpf(0))
    v = B0
    a1 = (1 - E) * u / (u + v)
    b1 = (1 - E) * v / (u + v)
    cfg = dict(gamma=gamma, alphas=[a1] + al_res, betas=[b1] + be_res,
               a1=a1, b1=b1)
    cfg["EA"] = gamma + mp.fsum(al_res) if al_res else gamma
    cfg["EC"] = mp.fsum(be_res) if be_res else mp.mpf(0)
    cfg["E"] = cfg["EA"] + cfg["EC"]
    cfg["p0"] = b1 + cfg["EC"]
    cfg["r"] = mp.sqrt(a1 * b1 * cfg["E"] + (1 - cfg["E"]) * cfg["EA"] * cfg["EC"])
    tot = cfg["gamma"] + mp.fsum(cfg["alphas"]) + mp.fsum(cfg["betas"])
    assert abs(tot - 1) < mp.mpf(10) ** (-45), tot
    assert abs(cfg["E"] - E) < E * mp.mpf(10) ** (-40), (cfg["E"], E)
    assert a1 >= max([mp.mpf(0)] + al_res) and b1 >= max([mp.mpf(0)] + be_res)
    return cfg


def _prod(vals):
    out = mp.mpf(1)
    for v in vals:
        out = out * v
    return out


def AC(cfg, t):
    """A(t), C(t), A'(t), C'(t) with no divisions (t may be complex)."""
    g, al, be = cfg["gamma"], cfg["alphas"], cfg["betas"]
    ea = mp.exp(-g * t) if g else mp.mpf(1)
    fa = [1 - a * t for a in al]
    fc = [1 + b * t for b in be]
    pa, pc = _prod(fa), _prod(fc)
    dpa = mp.mpf(0)
    for i, a in enumerate(al):
        dpa = dpa - a * _prod(fa[:i] + fa[i + 1:])
    dpc = mp.mpf(0)
    for j, b in enumerate(be):
        dpc = dpc + b * _prod(fc[:j] + fc[j + 1:])
    return ea * pa, pc, ea * (dpa - g * pa), dpc


def Hval(cfg, p, t):
    A, C, dA, dC = AC(cfg, t)
    return (1 - p) * C + p * A, (1 - p) * dC + p * dA


def h_taylor(cfg, K=4):
    """Exact Taylor coefficients c_0..c_{K-1} of A and C at t = 0."""
    def conv(u, v):
        w = [mp.mpf(0)] * K
        for i in range(K):
            if u[i] == 0:
                continue
            for j in range(K - i):
                w[i + j] += u[i] * v[j]
        return w

    g = cfg["gamma"]
    ea = [(-g) ** k / mp.factorial(k) for k in range(K)]
    pa = [mp.mpf(1)] + [mp.mpf(0)] * (K - 1)
    for a in cfg["alphas"]:
        pa = conv(pa, [mp.mpf(1), -a] + [mp.mpf(0)] * (K - 2))
    Ac = conv(ea, pa)
    Cc = [mp.mpf(1)] + [mp.mpf(0)] * (K - 1)
    for b in cfg["betas"]:
        Cc = conv(Cc, [mp.mpf(1), b] + [mp.mpf(0)] * (K - 2))
    return Ac, Cc


def c_of_p(cfg, p, k):
    Ac, Cc = h_taylor(cfg, k + 1)
    return (1 - p) * Cc[k] + p * Ac[k]


# ------------------------------------------------------- band and endpoints
def band(cfg):
    """tau_-, tau_+, p_-, p_+, m, eta from the two rank-one critical points."""
    r = cfg["r"]

    def L(t):  # (log f)'(t) = A'/A - C'/C
        A, C, dA, dC = AC(cfg, t)
        return dA / A - dC / C

    taus = []
    for sgn in (1, -1):
        lo, hi, val_lo = None, None, None
        grid = [mp.mpf("0.3") + mp.mpf("22") * k / mp.mpf("400") for k in range(41)]
        prev = None
        for sv in grid:
            t = sgn * sv / r
            v = L(t)
            if prev is not None and mp.sign(v) != mp.sign(prev[1]):
                lo, hi = prev[0], t
                val_lo = prev[1]
                break
            prev = (t, v)
        assert lo is not None, "no critical-point bracket in 0.3 <= |s| <= 2.5"
        a, b = (lo, hi) if lo < hi else (hi, lo)
        taus.append(mp.findroot(L, (a, b), solver="bisect", tol=TOL**2))
    tp, tm = taus
    assert tp > 0 > tm, (tp, tm)

    def fval(t):
        A, C, _, _ = AC(cfg, t)
        return A / C

    pp, pm = 1 / (1 - fval(tp)), 1 / (1 - fval(tm))
    assert pp > pm, (pp, pm)  # positive critical point carries the RIGHT edge
    return tm, tp, pm, pp, (pp + pm) / 2, (pp - pm) / 2


# ---------------------------------------------- symmetric functions of the pair
def sym_contour(cfg, p, N=NCONT):
    """sigma, pi_0 of the zeros of Phi(s) = H_p(s/r) in |s| < 2, by contour."""
    r = cfg["r"]
    P1 = mp.mpc(0)
    P2 = mp.mpc(0)
    for j in range(N):
        s = 2 * mp.expjpi(2 * mp.mpf(j) / N)
        H, dH = Hval(cfg, p, s / r)
        w = (dH / r) / H
        P1 += s**2 * w
        P2 += s**3 * w
    P1, P2 = P1 / N, P2 / N
    assert abs(mp.im(P1)) < mp.mpf(10) ** (-25) * max(1, abs(P1)), P1
    P1, P2 = mp.re(P1), mp.re(P2)
    return P1, (P1**2 - P2) / 2


def sym_roots(cfg, p, x):
    """sigma, pi_0 from direct root finding (interior x only)."""
    r = cfg["r"]
    z0 = mp.expjpi(mp.acos(x) / mp.pi)
    s = mp.findroot(lambda z: Hval(cfg, p, z / r)[0], z0, tol=TOL)
    return 2 * mp.re(s), abs(s) ** 2


def Psi(cfg, m, eta, x, N=NCONT):
    sg, pi0 = sym_contour(cfg, m + eta * x, N)
    assert pi0 > 0, pi0
    return sg / (2 * mp.sqrt(pi0))


def dPsi(cfg, m, eta, x, d=mp.mpf(10) ** (-18)):
    return (Psi(cfg, m, eta, x + d) - Psi(cfg, m, eta, x - d)) / (2 * d)


def theta(cfg, m, eta, x):
    """arg zeta_D(x) = arccos Psi(x), exact on the conjugate range."""
    v = Psi(cfg, m, eta, x)
    return mp.acos(max(mp.mpf(-1), min(mp.mpf(1), v)))


def KN(cfg, p0):
    """The first-order coefficients K and N of the prediction (*)."""
    r = cfg["r"]
    K = (cfg["a1"] * cfg["EA"] - cfg["b1"] * cfg["EC"]) / r
    N = c_of_p(cfg, p0, 3) / r**3
    return K, N


# --------------------------------------------------------------------- grids
def xgrid(E, near=True):
    g = [mp.mpf(k) / 10 for k in range(-9, 10)]
    if near:
        for off in [mp.sqrt(E), E, E / 4, E**mp.mpf("0.25")]:
            g += [1 - off, -1 + off]
    return [x for x in g if -1 < x < 1]


# ------------------------------------------------------------------------- A
def part_A():
    hdr("A. endpoint exactness: p_+- carries a real double zero, so "
        "arg zeta_D(+-1) = 0, pi")
    for name, kw in CASES[:4]:
        for k in (3, 6):
            E = mp.mpf(10) ** (-k)
            cfg = make(E, **kw)
            tm, tp, pm, pp, m, eta = band(cfg)
            r = cfg["r"]
            # H_{p_+}(tau_+) = 0 by construction; the double-zero content is H' = 0
            H, dH = Hval(cfg, pp, tp)
            scale = max(abs(c_of_p(cfg, pp, 1)), r)
            assert abs(H) < TOL, (name, abs(H))
            assert abs(dH) < mp.mpf(10) ** (-25) * scale, (name, abs(dH), scale)
            H, dH = Hval(cfg, pm, tm)
            assert abs(H) < TOL and abs(dH) < mp.mpf(10) ** (-25) * scale
            # contour route at x = +-1: sigma^2 = 4 pi_0 (double zero) and
            # Psi(+-1) = +-1, both to full precision
            s1, q1 = sym_contour(cfg, m + eta)
            s2, q2 = sym_contour(cfg, m - eta)
            d1 = abs(s1**2 - 4 * q1) / abs(q1)
            d2 = abs(s2**2 - 4 * q2) / abs(q2)
            e1 = abs(s1 / (2 * mp.sqrt(q1)) - 1)
            e2 = abs(s2 / (2 * mp.sqrt(q2)) + 1)
            # the double zeros are r tau_+-
            f1 = abs(s1 / 2 - r * tp) / abs(r * tp)
            f2 = abs(s2 / 2 - r * tm) / abs(r * tm)
            print(f"  {name:34s} E=1e-{k}  |sig^2-4pi_0|/pi_0 = "
                  f"{mp.nstr(max(d1, d2), 3):>9}  |Psi(+-1)-(+-1)| = "
                  f"{mp.nstr(max(e1, e2), 3):>9}  sig/2 vs r tau: "
                  f"{mp.nstr(max(f1, f2), 3):>9}")
            assert max(d1, d2) < mp.mpf(10) ** (-24), (name, d1, d2)
            assert max(e1, e2) < mp.mpf(10) ** (-12), (name, e1, e2)
            assert max(f1, f2) < mp.mpf(10) ** (-22), (name, f1, f2)
    print("=> x = +-1 <=> p = p_+- (definition of m, eta), and there the pair is a")
    print("   real double zero at tau_+ > 0 / tau_- < 0.  The phase error vanishes")
    print("   at x = +-1 identically: structural, not a numerical coincidence.")


# ------------------------------------------------------------------------- B
def part_B():
    hdr("B. sigma, pi_0 and their x-derivatives: O(E^{1/2}), uniformly through "
        "x = +-1")
    for name, kw in CASES[:4]:
        rows_s, rows_q, rows_ds, rows_dq = [], [], [], []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            cfg = make(E, **kw)
            tm, tp, pm, pp, m, eta = band(cfg)
            ws = wq = wds = wdq = mp.mpf(0)
            for x in [mp.mpf(-1), mp.mpf("-0.5"), mp.mpf(0), mp.mpf("0.5"),
                      mp.mpf(1), 1 - mp.sqrt(E), -1 + E / 4]:
                sg, q = sym_contour(cfg, m + eta * x)
                ws = max(ws, abs(sg - 2 * x))
                wq = max(wq, abs(q - 1))
                d = mp.mpf(10) ** (-18)
                sg1, q1 = sym_contour(cfg, m + eta * (x + d))
                sg2, q2 = sym_contour(cfg, m + eta * (x - d))
                wds = max(wds, abs((sg1 - sg2) / (2 * d) - 2))
                wdq = max(wdq, abs((q1 - q2) / (2 * d)))
            rows_s.append((E, ws))
            rows_q.append((E, wq))
            rows_ds.append((E, wds))
            rows_dq.append((E, wdq))
        print(f"  {name:34s} slopes: sigma {mp.nstr(loglog_slope(rows_s), 4):>7}"
              f"  pi_0 {mp.nstr(loglog_slope(rows_q), 4):>7}"
              f"  sigma' {mp.nstr(loglog_slope(rows_ds), 4):>7}"
              f"  pi_0' {mp.nstr(loglog_slope(rows_dq), 4):>7}")
        for rows in (rows_s, rows_q, rows_ds, rows_dq):
            sl = float(loglog_slope(rows))
            assert 0.45 < sl < 0.56, (name, sl)
            for E, v in rows:
                assert v < 20 * mp.sqrt(E), (name, E, v)

    # independent route: root finding vs contour, interior x
    E = mp.mpf("1e-6")
    cfg = make(E, **CASES[1][1])
    tm, tp, pm, pp, m, eta = band(cfg)
    worst = mp.mpf(0)
    for x in [mp.mpf("-0.7"), mp.mpf(0), mp.mpf("0.4"), mp.mpf("0.9")]:
        sg, q = sym_contour(cfg, m + eta * x)
        sg2, q2 = sym_roots(cfg, m + eta * x, x)
        worst = max(worst, abs(sg - sg2) / abs(sg), abs(q - q2) / abs(q))
    print(f"  contour vs root finding, relative disagreement: {mp.nstr(worst, 3)}")
    assert worst < mp.mpf(10) ** (-24), worst
    print("=> the symmetric functions carry the FULL E^{1/2}, with no")
    print("   square-root loss at the coalescence.")


# ------------------------------------------------------------------------- C
def part_C():
    hdr("C. |Psi(x) - x| <= C E^{1/2}(1 - |x|)  and  |Psi' - 1| = O(E^{1/2})")
    for name, kw in CASES:
        rows_abs, rows_rel, rows_der = [], [], []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            cfg = make(E, **kw)
            tm, tp, pm, pp, m, eta = band(cfg)
            wa = wr = wd = mp.mpf(0)
            for x in xgrid(E):
                v = Psi(cfg, m, eta, x)
                wa = max(wa, abs(v - x))
                wr = max(wr, abs(v - x) / (1 - abs(x)))
                wd = max(wd, abs(dPsi(cfg, m, eta, x) - 1))
            rows_abs.append((E, wa))
            rows_rel.append((E, wr))
            rows_der.append((E, wd))
        sa, sr, sd = (loglog_slope(rows_abs), loglog_slope(rows_rel),
                      loglog_slope(rows_der))
        c = max(v / mp.sqrt(E) for E, v in rows_rel)
        K, N = KN(cfg, cfg["p0"])
        gen = abs(K + N) / mp.sqrt(cfg["E"]) > mp.mpf("0.05")
        print(f"  {name:34s} slope |Psi-x| {mp.nstr(sa, 4):>7}"
              f"   slope |Psi-x|/(1-|x|) {mp.nstr(sr, 4):>7}"
              f"   slope |Psi'-1| {mp.nstr(sd, 4):>7}   C = {mp.nstr(c, 3):>8}"
              f"   |K+N|/sqrt(E) = {mp.nstr(abs(K + N) / mp.sqrt(cfg['E']), 3)}")
        for sl in (sa, sr, sd):
            # the bound is one-sided: E^{1/2} may be beaten where K + N ~ 0
            assert float(sl) > 0.45, (name, sl)
            if gen:
                assert float(sl) < 0.56, (name, sl)
        assert c < 30, (name, c)
    print("=> Psi is a C^1 O(E^{1/2}) perturbation of the identity that fixes")
    print("   +-1, hence |Psi(x) - x| <= C E^{1/2}(1 - |x|) by the MVT.")
    print("   Where K + N ~ 0 the leading term cancels and the rate is better;")
    print("   the E^{1/2} bound is attained exactly when K + N is bounded below.")


# ------------------------------------------------------------------------- D
def part_D():
    hdr("D. sharp phase estimate: sup |theta - arccos x| ~ E^{1/2}, profile "
        "sqrt(1-x^2), coefficient -(K+N)")
    for name, kw in CASES:
        rows_sup, rows_prof, rows_coef, rows_root = [], [], [], []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            cfg = make(E, **kw)
            tm, tp, pm, pp, m, eta = band(cfg)
            K, N = KN(cfg, cfg["p0"])
            wsup = wprof = wcoef = wroot = mp.mpf(0)
            for x in xgrid(E):
                sg, e2 = sym_contour(cfg, m + eta * x)
                th = mp.acos(max(mp.mpf(-1), min(mp.mpf(1), sg / (2 * mp.sqrt(e2)))))
                err = th - mp.acos(x)
                wsup = max(wsup, abs(err))
                wprof = max(wprof, abs(err) / mp.sqrt(1 - x**2))
                wcoef = max(wcoef, abs(err / mp.sqrt(1 - x**2) + (K + N)))
                # first display of eq:mobius-root-phase-estimate
                wroot = max(wroot, abs(mp.sqrt(e2) * mp.expj(th) - mp.expj(mp.acos(x))))
            rows_sup.append((E, wsup))
            rows_prof.append((E, wprof))
            rows_coef.append((E, wcoef))
            rows_root.append((E, wroot))
            assert wroot < 30 * mp.sqrt(E), (name, E, wroot)
            # the E^{1/4} claim of the paper holds, and is not attained
            assert wsup < 5 * E ** mp.mpf("0.25")
            # the sharp bound, with a constant stable along the ladder
            assert wprof < 30 * mp.sqrt(E), (name, E, wprof)
        ss, sp_, sc = (loglog_slope(rows_sup), loglog_slope(rows_prof),
                       loglog_slope(rows_coef))
        gen = abs(K + N) / mp.sqrt(cfg["E"]) > mp.mpf("0.05")
        print(f"  {name:34s} slope sup {mp.nstr(ss, 4):>7}"
              f"   slope sup/sqrt(1-x^2) {mp.nstr(sp_, 4):>7}"
              f"   slope |r zeta - e^{{i arccos}}| "
              f"{mp.nstr(loglog_slope(rows_root), 4):>7}"
              f"   slope |err/sqrt + (K+N)| {mp.nstr(sc, 4):>7}"
              f"   {'generic' if gen else 'K+N ~ 0'}")
        assert float(loglog_slope(rows_root)) > 0.45, (name, rows_root)
        assert float(ss) > 0.45 and float(sp_) > 0.45, (name, ss, sp_)
        if gen:
            assert float(ss) < 0.56 and float(sp_) < 0.56, (name, ss, sp_)
        assert float(sc) > 0.9, (name, sc)  # the residual after (*) is O(E)
    # absolute coefficient table for the reference configurations
    print("\n  measured -(K+N)/sqrt(E) against the closed form, x = 0.5 and "
          "x = 1 - E/4:")
    for name, kw in CASES[:4]:
        E = mp.mpf("1e-7")
        cfg = make(E, **kw)
        tm, tp, pm, pp, m, eta = band(cfg)
        K, N = KN(cfg, cfg["p0"])
        out = []
        for x in [mp.mpf("0.5"), 1 - E / 4, -1 + mp.sqrt(E)]:
            err = theta(cfg, m, eta, x) - mp.acos(x)
            out.append(err / (mp.sqrt(1 - x**2) * mp.sqrt(E)))
        print(f"  {name:34s} closed form -(K+N)/sqrt(E) = "
              f"{mp.nstr(-(K + N) / mp.sqrt(E), 6):>10}   measured "
              + "  ".join(mp.nstr(v, 6) for v in out))
        for v in out:
            assert abs(v + (K + N) / mp.sqrt(E)) < mp.mpf("1e-3"), (name, v)
    print("=> the uniform exponent is 1/2, not 1/4, with the endpoint-degenerate")
    print("   profile sqrt(1-x^2) and the closed-form coefficient -(K+N).")


# ------------------------------------------------------------------------- E
def part_E():
    hdr("E. centering orders  eta = 2r + O(E^{3/2}),  m = p_0 + c_3/r^2 + "
        "2(a1 EA - b1 EC) + O(E^{3/2})")
    for name, kw in CASES[:4]:
        rows_eta, rows_m, rows_m0 = [], [], []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            cfg = make(E, **kw)
            tm, tp, pm, pp, m, eta = band(cfg)
            r, p0 = cfg["r"], cfg["p0"]
            pred = c_of_p(cfg, p0, 3) / r**2 + 2 * (cfg["a1"] * cfg["EA"]
                                                    - cfg["b1"] * cfg["EC"])
            rows_eta.append((E, abs(eta - 2 * r)))
            rows_m.append((E, abs(m - p0 - pred)))
            rows_m0.append((E, abs(m - p0)))
        print(f"  {name:34s} slope |eta-2r| {mp.nstr(loglog_slope(rows_eta), 4):>7}"
              f"   slope |m-p_0| {mp.nstr(loglog_slope(rows_m0), 4):>7}"
              f"   slope |m-p_0-pred| {mp.nstr(loglog_slope(rows_m), 4):>7}")
        assert float(loglog_slope(rows_eta)) > 1.4, name
        assert 0.9 < float(loglog_slope(rows_m0)) < 1.15, name
        assert float(loglog_slope(rows_m)) > 1.4, name
    print("=> the centering is pinned to order E^{3/2}: eta = 2r + O(E^{3/2}) and the")
    print("   O(E) part of m - p_0 is exactly c_3/r^2 + 2(a1 E_A - b1 E_C).")
    print("   This is the mechanism that forces the phase error to vanish at +-1.")


# ------------------------------------------------------------------------- F
def part_F():
    hdr("F. density:  d mu~/dx = (1 + O(E^{1/2}))/(pi sqrt(1-x^2))")
    for name, kw in CASES[:4]:
        rows_rel, rows_abs, rows_two = [], [], []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            cfg = make(E, **kw)
            tm, tp, pm, pp, m, eta = band(cfg)
            wr = wa = wt = mp.mpf(0)
            for x in xgrid(E):
                v = Psi(cfg, m, eta, x)
                dens = dPsi(cfg, m, eta, x) / (mp.pi * mp.sqrt(1 - v**2))
                model = 1 / (mp.pi * mp.sqrt(1 - x**2))
                wr = max(wr, abs(dens / model - 1))
                if abs(x) <= mp.mpf("0.8"):
                    wa = max(wa, abs(dens - model))
                    # independent route: -theta'/pi by differencing theta
                    d = mp.mpf(10) ** (-18)
                    dth = (theta(cfg, m, eta, x + d) - theta(cfg, m, eta, x - d)) / (2 * d)
                    wt = max(wt, abs(-dth / mp.pi - dens) / dens)
            rows_rel.append((E, wr))
            rows_abs.append((E, wa))
            rows_two.append((E, wt))
        print(f"  {name:34s} slope relative {mp.nstr(loglog_slope(rows_rel), 4):>7}"
              f"   slope absolute on |x|<=.8 {mp.nstr(loglog_slope(rows_abs), 4):>7}"
              f"   two-route disagreement {mp.nstr(max(v for _, v in rows_two), 3):>9}")
        assert 0.45 < float(loglog_slope(rows_rel)) < 0.56, name
        assert 0.45 < float(loglog_slope(rows_abs)) < 0.56, name
        assert max(v for _, v in rows_two) < mp.mpf(10) ** (-20), name
    print("=> relative O(E^{1/2}) uniformly on (-1,1), absolute O(E^{1/2}) on")
    print("   compact subsets; both routes for the density agree.")


# ------------------------------------------------------------------------- H
def part_H():
    hdr("H. crossed family: K + N = 0 and the phase error vanishes identically")
    al, be = mp.mpf("0.7"), mp.mpf("0.45")
    for k in (3, 5, 7):
        eps = mp.mpf(10) ** (-k)
        nrm = (al + be) * (1 + eps)
        a1, b1 = al / nrm, be / nrm
        a2, b2 = eps * be / nrm, eps * al / nrm
        cfg = dict(gamma=mp.mpf(0), alphas=[a1, a2], betas=[b1, b2], a1=a1, b1=b1,
                   EA=a2, EC=b2)
        cfg["E"] = a2 + b2
        cfg["p0"] = b1 + b2
        cfg["r"] = mp.sqrt(a1 * b1 * cfg["E"] + (1 - cfg["E"]) * a2 * b2)
        assert abs(cfg["gamma"] + mp.fsum(cfg["alphas"])
                   + mp.fsum(cfg["betas"]) - 1) < mp.mpf(10) ** (-45)
        m_eps = (be + eps * al) / nrm
        eta_eps = 2 * mp.sqrt(eps * al * be) / nrm
        assert abs(cfg["p0"] - m_eps) < mp.mpf(10) ** (-45)
        assert abs(cfg["r"] - eta_eps / 2) < mp.mpf(10) ** (-45)
        K, N = KN(cfg, cfg["p0"])
        tm, tp, pm, pp, m, eta = band(cfg)
        worst = max(abs(theta(cfg, m, eta, x) - mp.acos(x)) for x in xgrid(cfg["E"]))
        print(f"  eps=1e-{k}:  K = {mp.nstr(K, 3):>10}  N = {mp.nstr(N, 3):>10}"
              f"  K+N = {mp.nstr(K + N, 3):>10}"
              f"  sup |theta - arccos x| = {mp.nstr(worst, 3)}")
        assert abs(K + N) < mp.mpf(10) ** (-40), (k, K, N)
        assert worst < mp.mpf(10) ** (-25), (k, worst)
    print("=> on the exactly-quadratic family both first-order terms vanish and the")
    print("   phase law is an identity, consistent with (*).")


# ------------------------------------------------------------------------- G
def part_G():
    hdr("G. the inputs the proof consumes: centered normal form on |s| = 2 with "
        "its x- and s-derivatives, and inf |Phi_x| >= 1/2")
    for name, kw in CASES[:6]:
        rows = {tag: [] for tag in ("Phi", "d_s", "d_x", "d_x d_s")}
        lows = []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            cfg = make(E, **kw)
            tm, tp, pm, pp, m, eta = band(cfg)
            r = cfg["r"]
            w = {tag: mp.mpf(0) for tag in rows}
            low = mp.inf
            for jx in range(9):
                x = mp.mpf(-1) + mp.mpf(2) * jx / 8
                p = m + eta * x
                for js in range(24):
                    s = 2 * mp.expjpi(2 * mp.mpf(js) / 24)
                    H, dH = Hval(cfg, p, s / r)
                    A, C, dA, dC = AC(cfg, s / r)
                    q = 1 - 2 * x * s + s**2
                    low = min(low, abs(H))
                    w["Phi"] = max(w["Phi"], abs(H - q))
                    w["d_s"] = max(w["d_s"], abs(dH / r - (-2 * x + 2 * s)))
                    # d/dx H_{m+eta x}(s/r) = eta (A - C)(s/r);  model: -2s
                    w["d_x"] = max(w["d_x"], abs(eta * (A - C) + 2 * s))
                    w["d_x d_s"] = max(w["d_x d_s"], abs(eta * (dA - dC) / r + 2))
            for tag in rows:
                rows[tag].append((E, w[tag]))
            lows.append(low)
        sl = {tag: loglog_slope(rows[tag]) for tag in rows}
        print(f"  {name:34s} slopes  " + "  ".join(
            f"{tag} {mp.nstr(sl[tag], 4):>7}" for tag in
            ("Phi", "d_s", "d_x", "d_x d_s"))
            + f"   min |Phi| on |s|=2 = {mp.nstr(min(lows), 4)}")
        for tag in rows:
            assert float(sl[tag]) > 0.45, (name, tag, sl[tag])
            for E, v in rows[tag]:
                assert v < 40 * mp.sqrt(E), (name, tag, E, v)
        assert min(lows) > mp.mpf("0.5"), (name, min(lows))
    print("=> the centered normal form and its (j<=1, l<=1) derivatives are")
    print("   O(E^{1/2}) on |s| = 2, and |Phi_x| >= 1/2 there: Rouche applies and")
    print("   the contour functionals inherit the O(E^{1/2}).")


# ------------------------------------------------------------------------- I
def part_I():
    hdr("I. the two elementary inequalities used in the conversion")
    # (1) |cos u - cos v| >= (2/pi^2) min(v, pi-v) |u - v|  for u, v in [0, pi]
    worst = mp.inf
    for i in range(0, 121):
        v = mp.pi * mp.mpf(i) / 120
        for j in range(0, 121):
            u = mp.pi * mp.mpf(j) / 120
            if u == v:
                continue
            lhs = abs(mp.cos(u) - mp.cos(v))
            rhs = 2 / mp.pi**2 * min(v, mp.pi - v) * abs(u - v)
            if rhs > 0:
                worst = min(worst, lhs / rhs)
    print(f"  min over the grid of |cos u - cos v| / [(2/pi^2) min(v,pi-v)|u-v|]"
          f" = {mp.nstr(worst, 6)}")
    assert worst >= 1, worst
    # (2) min(phi, pi - phi) >= sqrt(2) sqrt(1 - |cos phi|), and
    #     1 - |x| <= 1 - x^2 on [-1, 1]
    worst2 = mp.inf
    for i in range(1, 240):
        phi = mp.pi * mp.mpf(i) / 240
        x = mp.cos(phi)
        worst2 = min(worst2, min(phi, mp.pi - phi) / (mp.sqrt(2 * (1 - abs(x)))))
        assert 1 - abs(x) <= 1 - x**2 + mp.mpf(10) ** (-40)
    print(f"  min over the grid of min(phi,pi-phi)/sqrt(2(1-|cos phi|)) "
          f"= {mp.nstr(worst2, 6)}")
    assert worst2 >= 1, worst2
    print("=> both inequalities hold with the stated constants.")


CASES = [
    ("EA only, 2 residual factors", dict(split=1)),
    ("even split, 2+2 factors", dict(split=mp.mpf("0.5"))),
    ("EC only, 2 residual factors", dict(split=0)),
    ("even, gamma = EA/2, 3+3 tails",
     dict(split=mp.mpf("0.5"), gfrac=mp.mpf("0.5"), aw=(5, 3, 2), bw=(6, 3, 1))),
    ("alpha_1 = A + sqrt(E) drift",
     dict(split=mp.mpf("0.3"), du=lambda E: mp.sqrt(E))),
    ("single residual factor each side",
     dict(split=mp.mpf("0.7"), aw=(1,), bw=(1,))),
    ("asymmetric a1/b1 = 0.05/0.95",
     dict(split=mp.mpf("0.4"), A0=mp.mpf("0.05"), B0=mp.mpf("0.95"))),
    ("long tail, 6+6 factors, gamma>0",
     dict(split=mp.mpf("0.5"), gfrac=mp.mpf("0.25"),
          aw=(32, 16, 8, 4, 2, 1), bw=(1, 2, 4, 8, 16, 32))),
]


if __name__ == "__main__":
    part_I()
    part_G()
    part_A()
    part_B()
    part_C()
    part_D()
    part_E()
    part_F()
    part_H()
    print("\nall checks passed")
