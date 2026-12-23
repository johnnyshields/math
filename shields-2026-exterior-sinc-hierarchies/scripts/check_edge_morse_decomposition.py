#!/usr/bin/env python3
r"""Paper section 5 (\label{sec:edge}): the exponential decomposition of Phi_n inside the
proof of Lemma 19 (lem:weighted-divdiff).

For f edge-admissible at tau, with kappa = f''(tau)/2, psi the local Morse inverse
(f(psi(w)) = m + kappa w^2, psi(0) = tau, psi'(0) = 1), p(w) = 1/(p_c^{-1} - kappa w^2),
H holomorphic near (tau,p_c) with H(tau,p_c) != 0, alpha in Z and N_n = n + alpha, the
proof writes

    Phi_n(w) = psi'(w) psi(w)^{-N_n} H(psi(w),p(w)) = A_n e^{-c_n w}(1 + eps_n(w)),
    A_n = tau^{-N_n} H(tau,p_c),        c_n = N_n/tau,

and then uses only

    sup_{|w| <= R/n} |eps_n(w)|  = O_R(1/n),
    sup_{|w| <= R/n} |eps_n'(w)| = O_R(1).

Checked here at 60 digits on two edge-admissible symbols -- the neutral cosine
f(t) = cos(2 sqrt t), where the chart is the closed form psi(w) = arccos(-w/pi)^2 and
supplies an independent route to every psi value, and Bessel f(t) = J_0(2 sqrt t), where
psi exists only numerically.  psi is obtained by solving f(psi(w)) = m + kappa w^2 with
mpmath.findroot, continued outward along the ray from w = 0 and then around each circle,
so the branch is the one with psi(0) = tau; psi' and psi'' come from differentiating that
equation.  Sups are taken on the boundary circle |w| = R/n, which by the maximum-modulus
principle is where an analytic eps_n and eps_n' attain them.

Route:

 1. The chart.  Edge-admissibility of each symbol; psi'(0) = 1 (the opposite branch gives
    -1), so d/dw log psi at 0 is 1/tau; psi''(0) = -f'''(tau)/(3 f''(tau)); the closed
    form on the cosine, on circles out to |w| = 3.

 2. The three brackets, separately, since a failure should localize:
    psi'(w) = 1 + O(w);  H(psi(w),p(w))/H(tau,p_c) = 1 + O(w);  and
    psi(w)^{-N_n} tau^{N_n} e^{N_n w/tau} = exp(-N_n w^2 g(w)) with
    g(w) = (log(psi(w)/tau) - w/tau)/w^2 analytic on a fixed disk |w| <= R carrying no n.
    Analyticity there is tested by closing the continuation loop and by the vanishing of
    the negative-index Laurent coefficients; M = sup_{|w|<=R}|g| is finite, and the
    exponent it bounds is N_n R^2 M/n^2 -> 0.

 3. The rates, as log-log slopes over n = 8,16,32,64,128,256 at R = 1 and R = 2, in four
    (H,alpha) configurations spanning H = 1 and an H with both partials nonzero: slope -1
    for the sup of |eps_n| and slope 0 for the sup of |eps_n'|, the latter also bounded
    away from zero, so the O(1) is attained rather than vacuous.  The leading constant is
    pinned as well -- n sup|eps_n| converges to R(|psi''(0) + H_t/H| + R|g(0)|), which a
    slope says nothing about -- and it lands within 0.3 percent in all 16 cases.  The
    proof's own route from the first bound to the second, Cauchy's estimate on the doubled
    disk |w| <= 2R/n, is checked as an inequality rather than only in its conclusion.  The
    O(1) on the derivative is tight and never o(1): eps_n'(0) = psi''(0) + H_t/H at
    (tau,p_c) exactly, carrying no n, which is read off the contour here.

 4. Negative controls.  Three deliberate breaks -- c_n tilted by 10 percent, A_n without
    its H(tau,p_c) factor, and psi replaced by w -> psi(rho w), which drops the
    psi'(0) = 1 normalization -- each leaves a sup that does not decay, establishing that
    the O(1/n) rate is a statement about these constants and not about any exponential
    fit.  A fourth variant, c_n = n/tau with alpha dropped, still gives slope -1: the rate
    is destroyed by an O(n) error in c_n and survives an O(1) one, which is what fixes how
    much of c_n the decomposition actually needs.

Run:  python3 check_edge_morse_decomposition.py
"""

import mpmath as mp

mp.mp.dps = 60

TOL = mp.mpf(10) ** (-40)
LADDER = (8, 16, 32, 64, 128, 256)
K_FINE = 120        # circle samples for a sup
K_COARSE = 48       # a control needs only a lower bound on the sup, so a coarse circle does


# =====================================================================  the symbols

def make_model(name, f, fp, fpp, tau, rfix, psi_closed=None):
    """Definition 15 (def:edge-admissible) checked, plus the constants it fixes."""
    m, f2 = f(tau), fpp(tau)
    assert abs(f(mp.mpf(0)) - 1) < TOL, name                    # f(0) = 1
    assert m < 0, name                                          # f(tau) = m < 0
    assert abs(fp(tau)) < TOL, name                             # f'(tau) = 0
    assert f2 > 0, name                                         # f''(tau) > 0
    # the hand-coded derivatives against Cauchy-integral differentiation of f itself
    x = tau + mp.mpf("0.37")
    assert abs(fp(x) - mp.diff(f, x, 1, method="quad", radius=mp.mpf(1))) < mp.mpf("1e-35")
    assert abs(fpp(x) - mp.diff(f, x, 2, method="quad", radius=mp.mpf(1))) < mp.mpf("1e-35")
    return dict(name=name, f=f, fp=fp, fpp=fpp, tau=tau, m=m, kappa=f2 / 2, f2=f2,
                f3=mp.diff(f, tau, 3, method="quad", radius=mp.mpf(1)),
                pc=1 / (1 - m), rfix=rfix, psi_closed=psi_closed)


def cosine_model():
    """f(t) = cos(2 sqrt t) = 0F1(;1/2;-t), tau = pi^2/4, m = -1, kappa = 2/pi^2.

    Here (f(t)-m)/kappa = pi^2 cos^2(sqrt t), so the chart inverts in closed form:
    w = -pi cos(sqrt t) is the branch with derivative 1 at tau, and psi(w) = arccos(-w/pi)^2
    is analytic on |w| < pi.
    """
    def f(t):
        return mp.cos(2 * mp.sqrt(t))

    def fp(t):
        s = mp.sqrt(t)
        return -mp.sin(2 * s) / s

    def fpp(t):
        s = mp.sqrt(t)
        return (mp.sin(2 * s) - 2 * s * mp.cos(2 * s)) / (2 * s ** 3)

    return make_model("cos", f, fp, fpp, mp.pi ** 2 / 4, mp.mpf(2),
                      psi_closed=lambda w: mp.acos(-w / mp.pi) ** 2)


def bessel_model():
    """f(t) = J_0(2 sqrt t) = 0F1(;1;-t), tau = j_{1,1}^2/4, m = J_0(j_{1,1})."""
    def f(t):
        return mp.besselj(0, 2 * mp.sqrt(t))

    def fp(t):
        s = mp.sqrt(t)
        return -mp.besselj(1, 2 * s) / s

    def fpp(t):
        s = mp.sqrt(t)
        return (mp.besselj(1, 2 * s) - s * mp.besselj(0, 2 * s)) / s ** 3

    return make_model("bessel", f, fp, fpp, (mp.besseljzero(1, 1) / 2) ** 2, mp.mpf(2))


# =====================================================================  the Morse chart

def morse_root(M, w, seed):
    """The root of f(t) = m + kappa w^2 nearest `seed`, by Newton on f' = fp.

    Newton with the explicit derivative rather than the default secant: the two roots at
    height w are psi(w) and psi(-w), separated by 2|w| + O(w^2), and a secant that opens
    with a fixed step of that size converges to the wrong one.  The guard below is what
    says which root came back -- a residual test alone cannot tell the two apart.
    """
    rhs = M["m"] + M["kappa"] * w ** 2
    t = mp.findroot(lambda t: M["f"](t) - rhs, seed, solver="newton", df=M["fp"])
    assert abs(M["f"](t) - rhs) < mp.mpf("1e-45"), (M["name"], mp.nstr(w, 10))
    assert abs(t - seed) < abs(w) / 2, (M["name"], "branch", mp.nstr(w, 10))
    return t


def morse_at(M, w, steps=12):
    """psi(w), psi'(w) by continuation out along the ray from 0, so the branch is psi(0)=tau."""
    if w == 0:
        return M["tau"], mp.mpf(1)          # the two roots merge here; psi(0)=tau, psi'(0)=1
    t, tp, prev = M["tau"], mp.mpf(1), mp.mpf(0)
    for j in range(1, steps + 1):
        wj = w * mp.mpf(j) / steps
        t = morse_root(M, wj, t + tp * (wj - prev))
        tp = 2 * M["kappa"] * wj / M["fp"](t)
        prev = wj
    return t, tp


def chart_samples(M, radius, K):
    """[(w, psi, psi', psi'')] on |w| = radius, psi continued around the circle.

    psi' and psi'' come from differentiating f(psi(w)) = m + kappa w^2 twice:
    f'(psi) psi' = 2 kappa w and f''(psi) psi'^2 + f'(psi) psi'' = 2 kappa.
    """
    ws = [radius * mp.expjpi(2 * mp.mpf(j) / K) for j in range(K)]
    t, tp = morse_at(M, ws[0])
    out = []
    for j, w in enumerate(ws):
        if j:
            t = morse_root(M, w, t + tp * (w - ws[j - 1]))
            tp = 2 * M["kappa"] * w / M["fp"](t)
        tpp = (2 * M["kappa"] - M["fpp"](t) * tp ** 2) / M["fp"](t)
        out.append((w, t, tp, tpp))
    return out


def pofw(M, w):
    return 1 / (1 / M["pc"] - M["kappa"] * w ** 2)


def loglog_slope(ns, vals):
    """Least-squares slope over the whole ladder; carries the small-n transient."""
    xs = [mp.log(n) for n in ns]
    ys = [mp.log(v) for v in vals]
    xb, yb = sum(xs) / len(xs), sum(ys) / len(ys)
    return (sum((x - xb) * (y - yb) for x, y in zip(xs, ys))
            / sum((x - xb) ** 2 for x in xs))


def top_slope(vals):
    """Slope across the last doubling, where a C/n law is clean of its 1/n^2 correction."""
    return mp.log(vals[-1] / vals[-2]) / mp.log(mp.mpf(2))


# =====================================================================  1. the chart

def check_chart(M):
    tau, kappa = M["tau"], M["kappa"]
    h = mp.mpf(10) ** (-12)

    # psi(0) = tau, and psi'(0) = 1 on this branch -- the normalization the whole
    # decomposition turns on, since it is what makes d/dw log psi equal 1/tau at 0.
    tp, tm = morse_at(M, h)[0], morse_at(M, -h)[0]
    assert abs(morse_at(M, mp.mpf(0))[0] - tau) < TOL
    dpsi = (tp - tm) / (2 * h)
    assert abs(dpsi - 1) < mp.mpf("1e-20"), (M["name"], mp.nstr(dpsi, 15))
    assert abs((mp.log(tp / tau) - mp.log(tm / tau)) / (2 * h) - 1 / tau) < mp.mpf("1e-20")

    # f(t) = m + kappa w^2 has a second branch through tau, reached by seeding on the far
    # side of tau, and its derivative at 0 is -1: the normalization is a choice among the
    # two roots, and the other choice would replace c_n by -c_n.
    other = mp.findroot(lambda t: M["f"](t) - M["m"] - kappa * h ** 2, tau - h,
                        solver="newton", df=M["fp"])
    assert abs(M["f"](other) - M["m"] - kappa * h ** 2) < mp.mpf("1e-45"), M["name"]
    assert abs(other - tm) < mp.mpf("1e-30"), M["name"]          # it is psi(-w)
    assert abs((other - tau) / h + 1) < mp.mpf("1e-10"), (M["name"], mp.nstr(other, 15))

    # psi''(0) = -f'''(tau)/(3 f''(tau)), the reversion identity behind eq:weighted-beta
    psi2 = (tp - 2 * tau + tm) / h ** 2
    assert abs(psi2 - (-M["f3"] / (3 * M["f2"]))) < mp.mpf("1e-12"), (M["name"],
                                                                     mp.nstr(psi2, 15))

    # g(0) = (tau psi''(0) - 1)/(2 tau^2) is nonzero, so the third bracket's O(1/n) is
    # attained and the rate of step 2 is not accidentally faster than claimed.
    g0 = (tau * psi2 - 1) / (2 * tau ** 2)
    assert abs(g0) > mp.mpf("1e-3"), (M["name"], mp.nstr(g0, 15))

    assert kappa > 0 and M["pc"] > 0
    M["psi2"], M["g0"] = psi2, g0
    return g0


def check_closed_form(M, K=60):
    """On the cosine, psi(w) = arccos(-w/pi)^2 -- an independent route to every chart value."""
    for radius in (mp.mpf("0.05"), mp.mpf(1), mp.mpf(2), mp.mpf(3)):
        for w, t, tp, tpp in chart_samples(M, radius, K):
            assert abs(t - M["psi_closed"](w)) < mp.mpf("1e-40"), (mp.nstr(w, 10),
                                                                   mp.nstr(t, 20))
            d1 = mp.diff(M["psi_closed"], w, 1)
            d2 = mp.diff(M["psi_closed"], w, 2)
            assert abs(tp - d1) < mp.mpf("1e-30"), (mp.nstr(w, 10),)
            assert abs(tpp - d2) < mp.mpf("1e-25"), (mp.nstr(w, 10),)


# =====================================================================  2. the brackets

def gvals(M, S):
    """g(w) = (log(psi(w)/tau) - w/tau)/w^2 on a sampled circle."""
    out = []
    for w, t, _, _ in S:
        q = t / M["tau"]
        assert abs(mp.arg(q)) < mp.pi / 2, (M["name"], mp.nstr(w, 10))   # principal log valid
        out.append((mp.log(q) - w / M["tau"]) / w ** 2)
    return out


def check_fixed_disk(M, K=180):
    """g is analytic and bounded on |w| <= rfix, a disk carrying no n."""
    R = M["rfix"]
    S = chart_samples(M, R, K)

    # closing the continuation loop: a branch point inside |w| < R would move the value
    w0, t0 = S[0][0], S[0][1]
    wl, tl, tpl = S[-1][0], S[-1][1], S[-1][2]
    assert abs(morse_root(M, w0, tl + tpl * (w0 - wl)) - t0) < mp.mpf("1e-35"), M["name"]

    g = gvals(M, S)
    # the negative-index Laurent coefficients of g on |w| = R vanish.  The K-point
    # trapezoid returns each contaminated by the Taylor coefficient of index K-k, whose
    # size is (R/r)^{K-k} for r the distance to the nearest singularity of g; both R sit
    # far enough inside that this is below the threshold.
    for k in (1, 2, 3):
        c = sum(g[j] * mp.expjpi(2 * mp.mpf(k * j) / K) for j in range(K)) / K
        assert abs(c) < mp.mpf("1e-25"), (M["name"], k, mp.nstr(abs(c), 10))

    Mg = max(abs(v) for v in g)
    assert Mg < mp.mpf(10), (M["name"], mp.nstr(Mg, 10))
    assert Mg > 0

    # M is n-free by construction; the exponent it bounds on |w| <= R/n is N_n R^2 M/n^2,
    # and the measured exponent respects that bound for every n on the ladder.
    for n in LADDER:
        Sn = chart_samples(M, R / n, K_COARSE)
        gn = [abs(w ** 2 * gv) for (w, _, _, _), gv in zip(Sn, gvals(M, Sn))]
        for alpha in (0, 1, -2):
            N = n + alpha
            bound = N * R ** 2 * Mg / mp.mpf(n) ** 2
            assert N * max(gn) <= bound * (1 + mp.mpf("1e-20")), (M["name"], alpha, n)
            assert bound < mp.mpf(3) * R ** 2 * Mg / n
    return Mg


def brackets(M, s, n, alpha, H):
    """(psi'(w), H(psi,p)/H(tau,p_c), psi(w)^{-N} tau^N e^{Nw/tau}) at one sample."""
    w, t, tp, _ = s
    N = n + alpha
    b2 = H["h"](t, pofw(M, w)) / H["h"](M["tau"], M["pc"])
    b3 = mp.exp(-N * (mp.log(t) - mp.log(M["tau"])) + N * w / M["tau"])
    return tp, b2, b3


def check_bracket_rates(M, H, alpha, R):
    """Each bracket is 1 + O(1/n) on |w| = R/n, separately."""
    sups = [[], [], []]
    for n in LADDER:
        S = chart_samples(M, R / mp.mpf(n), K_FINE)
        vals = [brackets(M, s, n, alpha, H) for s in S]
        for i in range(3):
            sups[i].append(max(abs(v[i] - 1) for v in vals))
    out = []
    for i in range(3):
        sl = loglog_slope(LADDER, sups[i])
        assert abs(sl + 1) < mp.mpf("0.10"), (M["name"], i, mp.nstr(sl, 8))
        assert abs(top_slope(sups[i]) + 1) < mp.mpf("0.03"), (M["name"], i)
        out.append(sl)
    return out


# =====================================================================  3. the rates

def eps_on_circle(M, S, n, alpha, H, amp=None, rate=None):
    """eps(w) = Phi_n(w)/(amp e^{-rate w}) - 1, with the paper's constants by default."""
    N = n + alpha
    if amp is None:
        amp = M["tau"] ** (-N) * H["h"](M["tau"], M["pc"])
    if rate is None:
        rate = mp.mpf(N) / M["tau"]
    out = []
    for s in S:
        w, t, tp, _ = s
        phi = tp * t ** (-N) * H["h"](t, pofw(M, w))
        out.append(phi / (amp * mp.exp(-rate * w)) - 1)
    return out


def epsp_on_circle(M, S, n, alpha, H, eps):
    """eps_n'(w) from the logarithmic derivative of psi' * bracket3 * H(psi,p)/H(tau,p_c)."""
    N, tau = n + alpha, M["tau"]
    out = []
    for s, e in zip(S, eps):
        w, t, tp, tpp = s
        p = pofw(M, w)
        pp = 2 * M["kappa"] * w * p ** 2
        dlog = (tpp / tp - N * tp / t + N / tau
                + (H["ht"](t, p) * tp + H["hp"](t, p) * pp) / H["h"](t, p))
        out.append((1 + e) * dlog)
    return out


def check_epsilon_rates(M, H, alpha, R):
    sup_e, sup_d = [], []
    for n in LADDER:
        S = chart_samples(M, R / mp.mpf(n), K_FINE)
        eps = eps_on_circle(M, S, n, alpha, H)
        # the decomposition is exactly the product of the three brackets
        for s, e in zip(S, eps):
            b1, b2, b3 = brackets(M, s, n, alpha, H)
            assert abs(b1 * b2 * b3 - (1 + e)) < mp.mpf("1e-35"), (M["name"], n)
        sup_e.append(max(abs(e) for e in eps))
        sup_d.append(max(abs(d) for d in epsp_on_circle(M, S, n, alpha, H, eps)))

    se = loglog_slope(LADDER, sup_e)
    assert abs(se + 1) < mp.mpf("0.10"), (M["name"], H["name"], alpha, mp.nstr(se, 8))
    assert abs(top_slope(sup_e) + 1) < mp.mpf("0.03"), (M["name"], H["name"], alpha)

    sd = loglog_slope(LADDER, sup_d)
    assert abs(sd) < mp.mpf("0.10"), (M["name"], H["name"], alpha, mp.nstr(sd, 8))
    lo, hi = min(sup_d), max(sup_d)
    assert hi < mp.mpf(30) * lo, (M["name"], mp.nstr(lo, 8), mp.nstr(hi, 8))
    assert lo > mp.mpf("0.01"), (M["name"], mp.nstr(lo, 8))   # the O(1) is attained

    # The constant, not only the rate.  Expanding the three brackets,
    #   eps_n(w) = (psi''(0) + H_t/H)(tau,p_c) w - N_n g(0) w^2 + O(w^3, N_n w^4),
    # and max_th |a e^{i th} - b e^{2 i th}| = |a| + |b|, so on |w| = R/n
    #   n sup|eps_n| -> R(|psi''(0) + H_t(tau,p_c)/H(tau,p_c)| + R|g(0)|).
    # A slope of -1 says nothing about which constants sit in A_n and c_n; this does.
    h0 = H["h"](M["tau"], M["pc"])
    lead = R * (abs(M["psi2"] + H["ht"](M["tau"], M["pc"]) / h0) + R * abs(M["g0"]))
    ratio = LADDER[-1] * sup_e[-1] / lead
    assert abs(ratio - 1) < mp.mpf("0.05"), (M["name"], H["name"], alpha,
                                             mp.nstr(ratio, 10))

    # sampling only |w| = R/n is the maximum-modulus principle, and eps_n is analytic
    # there: the sup on any interior circle is smaller.
    n = LADDER[-2]
    inner = eps_on_circle(M, chart_samples(M, R / mp.mpf(2 * n), K_COARSE), n, alpha, H)
    assert max(abs(e) for e in inner) < sup_e[-2], (M["name"], H["name"], alpha)
    return se, sd, sup_e, sup_d, ratio


def check_cauchy_estimate(M, H, alpha, R):
    """The step the proof takes from eps_n = O(1/n) to eps_n' = O(1).

    Cauchy on the doubled disk: for eps_n analytic on |w| <= 2R/n,
        sup_{|w| <= R/n} |eps_n'| <= (2R/n) sup_{|w| = 2R/n}|eps_n| / (R/n)^2
                                   = (2n/R) sup_{|w| = 2R/n}|eps_n|,
    so an O(1/n) sup on the doubled disk gives an O(1) derivative there.  Both the
    inequality and the boundedness of its right side are asserted across the ladder.
    """
    bounds = []
    for n in LADDER:
        outer = eps_on_circle(M, chart_samples(M, 2 * R / mp.mpf(n), K_COARSE),
                              n, alpha, H)
        S = chart_samples(M, R / mp.mpf(n), K_COARSE)
        got = max(abs(d) for d in epsp_on_circle(M, S, n, alpha, H,
                                                 eps_on_circle(M, S, n, alpha, H)))
        bound = (2 * mp.mpf(n) / R) * max(abs(e) for e in outer)
        assert got <= bound, (M["name"], n, mp.nstr(got, 8), mp.nstr(bound, 8))
        bounds.append(bound)
    assert max(bounds) < mp.mpf(30) * min(bounds), (M["name"],)      # the bound is O(1)
    assert max(bounds) < mp.mpf(20), (M["name"], mp.nstr(max(bounds), 8))
    return bounds


def check_derivative_route(M, H, alpha, R, ns):
    """eps_n' again, from the Taylor coefficients of eps_n read off the same circle.

    Also pins the two coefficients that carry no n at all: eps_n(0) = 0 and
    eps_n'(0) = psi''(0) + H_t(tau,p_c)/H(tau,p_c), which follow from psi'(0) = 1 and
    p'(0) = 0.  The second is why sup|eps_n'| = O(1) is tight and never o(1) -- the
    derivative at the center does not move with n.  Read here off the contour rather
    than off the differentiated formula, so the two routes are independent.
    """
    at_zero = M["psi2"] + H["ht"](M["tau"], M["pc"]) / H["h"](M["tau"], M["pc"])
    for n in ns:
        rho = R / mp.mpf(n)
        S = chart_samples(M, rho, K_FINE)
        eps = eps_on_circle(M, S, n, alpha, H)
        coeff = [sum(eps[j] * mp.expjpi(-2 * mp.mpf(k * j) / K_FINE) for j in range(K_FINE))
                 / (K_FINE * rho ** k) for k in range(20)]
        assert abs(coeff[0]) < mp.mpf("1e-30"), (M["name"], n, mp.nstr(coeff[0], 10))
        assert abs(coeff[1] - at_zero) < mp.mpf("1e-12"), (M["name"], n,
                                                           mp.nstr(coeff[1], 15))
        direct = epsp_on_circle(M, S, n, alpha, H, eps)
        for (w, _, _, _), d in zip(S, direct):
            series = sum(k * coeff[k] * w ** (k - 1) for k in range(1, 20))
            assert abs(series - d) < mp.mpf("1e-25") * max(1, abs(d)), (M["name"], n)
    return at_zero


# =====================================================================  4. the controls

def sup_ladder(M, alpha, H, amp_of=None, rate_of=None, rho=None, K=K_COARSE):
    """sup |eps| on |w| = 1/n across the ladder, for a possibly broken decomposition."""
    sups = []
    for n in LADDER:
        N = n + alpha
        radius = mp.mpf(1) / n
        if rho is None:
            S = chart_samples(M, radius, K)
            eps = eps_on_circle(M, S, n, alpha, H,
                                amp=None if amp_of is None else amp_of(M, N, H),
                                rate=None if rate_of is None else rate_of(M, n, N))
        else:
            # psi replaced by w -> psi(rho w): the chart is sampled at radius rho/n and
            # its derivative picks up the factor rho, so psi'(0) = rho instead of 1.
            S = chart_samples(M, rho * radius, K)
            amp = M["tau"] ** (-N) * H["h"](M["tau"], M["pc"])
            eps = []
            for wt, t, tp, _ in S:
                w = wt / rho
                phi = (rho * tp) * t ** (-N) * H["h"](t, pofw(M, w))
                eps.append(phi / (amp * mp.exp(-N * w / M["tau"])) - 1)
        sups.append(max(abs(e) for e in eps))
    return sups


def check_controls(M, H, alpha):
    truth = sup_ladder(M, alpha, H)
    assert abs(loglog_slope(LADDER, truth) + 1) < mp.mpf("0.10")

    broken = {
        # c_n off by 10 percent: the residual factor e^{(N_n/10 tau) w} is O(1) on |w|=1/n
        "c_n tilted by 10%":
            sup_ladder(M, alpha, H, rate_of=lambda Mo, n, N:
                       (mp.mpf(N) / Mo["tau"]) * mp.mpf("1.1")),
        # A_n without H(tau,p_c): the residual factor is the constant H(tau,p_c)
        "A_n missing H(tau,p_c)":
            sup_ladder(M, alpha, H, amp_of=lambda Mo, N, Hs: Mo["tau"] ** (-N)),
        # psi'(0) = rho != 1: the linear coefficient of log psi is rho/tau, not 1/tau
        "psi rescaled, psi'(0)=1.05":
            sup_ladder(M, alpha, H, rho=mp.mpf("1.05")),
    }
    for name, sups in broken.items():
        # each broken sup tends to a nonzero constant, so it has stopped decaying by the
        # top of the ladder -- where the true one is still halving with every doubling.
        assert top_slope(sups) > mp.mpf("-0.20"), (M["name"], name,
                                                   mp.nstr(top_slope(sups), 8))
        assert loglog_slope(LADDER, sups) > mp.mpf("-0.50"), (M["name"], name)
        assert sups[-1] > mp.mpf("0.9") * sups[-2], (M["name"], name)
        assert sups[-1] > 5 * truth[-1], (M["name"], name, mp.nstr(sups[-1], 8),
                                          mp.nstr(truth[-1], 8))

    # a 1 percent tilt already costs the rate, so the ladder resolves the constants
    # rather than merely rejecting gross errors
    fine = sup_ladder(M, alpha, H,
                      rate_of=lambda Mo, n, N: (mp.mpf(N) / Mo["tau"]) * mp.mpf("1.01"))
    assert abs(top_slope(fine) + 1) > mp.mpf("0.30"), (M["name"],
                                                       mp.nstr(top_slope(fine), 8))

    # the other side of the same knife: an O(1) error in c_n leaves the rate intact
    if alpha:
        kept = sup_ladder(M, alpha, H, rate_of=lambda Mo, n, N: mp.mpf(n) / Mo["tau"])
        assert abs(loglog_slope(LADDER, kept) + 1) < mp.mpf("0.10"), M["name"]
        assert abs(top_slope(kept) + 1) < mp.mpf("0.03"), M["name"]
    return broken, truth


# =====================================================================  weights H

def const_weight():
    one = mp.mpf(1)
    return dict(name="H=1", h=lambda t, p: one, ht=lambda t, p: mp.mpf(0),
                hp=lambda t, p: mp.mpf(0))


def generic_weight():
    """H(t,p) = (2 + t/4) e^{-pt/9}/(2-p): real coefficients, so H(conj t,p) = conj H(t,p)."""
    def h(t, p):
        return (2 + t / 4) * mp.exp(-p * t / 9) / (2 - p)

    def ht(t, p):
        return (mp.mpf(1) / 4 - (2 + t / 4) * p / 9) * mp.exp(-p * t / 9) / (2 - p)

    def hp(t, p):
        return (2 + t / 4) * mp.exp(-p * t / 9) * (-(t / 9) / (2 - p) + 1 / (2 - p) ** 2)

    return dict(name="H=(2+t/4)e^{-pt/9}/(2-p)", h=h, ht=ht, hp=hp)


def check_weight(M, H):
    t, p = M["tau"] + mp.mpf("0.11"), M["pc"] - mp.mpf("0.03")
    assert abs(H["h"](M["tau"], M["pc"])) > mp.mpf("0.1")            # H(tau,p_c) != 0
    assert abs(H["ht"](t, p) - mp.diff(lambda x: H["h"](x, p), t)) < mp.mpf("1e-35")
    assert abs(H["hp"](t, p) - mp.diff(lambda x: H["h"](t, x), p)) < mp.mpf("1e-35")
    z = mp.mpc(M["tau"], "0.09")
    assert abs(H["h"](mp.conj(z), p) - mp.conj(H["h"](z, p))) < TOL  # conjugation symmetry


# =====================================================================

def main():
    models = [cosine_model(), bessel_model()]
    weights = [const_weight(), generic_weight()]
    configs = [(0, 1), (1, 0), (1, 1), (1, -2)]                      # (weight index, alpha)

    for M in models:
        g0 = check_chart(M)
        print("PASS: %-6s chart      psi(0)=tau, psi'(0)=1, psi''(0)=-f'''/(3f''),"
              " g(0)=%s != 0" % (M["name"], mp.nstr(g0, 8)))

    check_closed_form(models[0])
    print("PASS: cos    chart      psi(w) = arccos(-w/pi)^2 to 40 digits on |w| = 0.05, 1, 2, 3")

    for M in models:
        for H in weights:
            check_weight(M, H)
        Mg = check_fixed_disk(M)
        print("PASS: %-6s bracket 3  g analytic on |w| <= %s, sup|g| = %s, n-free;"
              " exponent <= N R^2 sup|g|/n^2" % (M["name"], mp.nstr(M["rfix"], 3),
                                                 mp.nstr(Mg, 8)))

    for M in models:
        for R in (mp.mpf(1), mp.mpf(2)):
            sl = check_bracket_rates(M, weights[1], 1, R)
            print("PASS: %-6s brackets   R=%s  psi'-1, H-quotient-1, bracket3-1 slopes"
                  " %s / %s / %s" % (M["name"], mp.nstr(R, 2), mp.nstr(sl[0], 5),
                                     mp.nstr(sl[1], 5), mp.nstr(sl[2], 5)))

    for M in models:
        for wi, alpha in configs:
            for R in (mp.mpf(1), mp.mpf(2)):
                se, sd, sup_e, sup_d, q = check_epsilon_rates(M, weights[wi], alpha, R)
                print("PASS: %-6s eps_n      R=%s alpha=%-2d %-28s slope(sup|eps|)=%s,"
                      " slope(sup|eps'|)=%s, sup|eps'| in [%s,%s],"
                      " n sup|eps_n| / predicted = %s"
                      % (M["name"], mp.nstr(R, 2), alpha, weights[wi]["name"],
                         mp.nstr(se, 5), mp.nstr(sd, 5),
                         mp.nstr(min(sup_d), 4), mp.nstr(max(sup_d), 4), mp.nstr(q, 6)))

    for M in models:
        z = check_derivative_route(M, weights[1], 1, mp.mpf(1), (32, 64, 128))
        print("PASS: %-6s eps_n'     the Taylor coefficients of eps_n reproduce eps_n' to"
              " 25 digits; eps_n(0)=0 and eps_n'(0)=%s for every n, so the O(1) is tight"
              % (M["name"], mp.nstr(z, 10)))

    for M in models:
        b = check_cauchy_estimate(M, weights[1], 1, mp.mpf(1))
        print("PASS: %-6s eps_n'     Cauchy on |w| <= 2R/n bounds sup|eps_n'| by"
              " (2n/R)sup_{|w|=2R/n}|eps_n|, itself in [%s,%s] across the ladder"
              % (M["name"], mp.nstr(min(b), 4), mp.nstr(max(b), 4)))

    for M in models:
        broken, truth = check_controls(M, weights[1], 1)
        for name, sups in broken.items():
            print("PASS: %-6s control    %-26s sup does not decay: %s -> %s"
                  " (true eps_n: %s -> %s)"
                  % (M["name"], name, mp.nstr(sups[0], 4), mp.nstr(sups[-1], 4),
                     mp.nstr(truth[0], 4), mp.nstr(truth[-1], 4)))
        print("PASS: %-6s control    a 1%% tilt in c_n already costs the rate, while"
              " c_n = n/tau (alpha dropped) keeps slope -1" % M["name"])

    print("ALL PASS")


if __name__ == "__main__":
    main()
