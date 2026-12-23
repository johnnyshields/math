r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- sec:bands,
Theorem thm:principal-pair; and section 8 -- sec:riesz, Theorem thm:riesz.

thm:principal-pair gives eq:sigma-band, Sigma_k cap (0,1) = [p_{k,-},p_{k,+}],
and asserts that the pair is active at every point of that interval, while the
last paragraph of its proof establishes activity at every INTERIOR point,
"which is possible because t_+ != t_- there".  Activity is defined in thm:riesz:
z in Sigma_k is active when the two competing k-subsets exchange dominance
across z.  The competitors are I u {t_+} and I u {t_-} with I the inner k-1
selected branches (prop:two-cluster), so R_pm = R_I t_pm and

    d(z) = log|R_+(z)| - log|R_-(z)| = log|t_+(z)| - log|t_-(z)|,

the inner product canceling.  This script settles what happens at the two
endpoints.  Five questions, each run at both endpoints of the rank-3 band, on
the truncated self-dual geometric symbol D_q at q = 1/2 (the symbol of
fig:collision-filter and fig:band-sinc) and on an asymmetric simple-factor
symbol:

(1) The two competitors MERGE at each endpoint.  |t_+ - t_-| vanishes like
    |p - p_*|^{1/2} as p -> p_* from the band side, and at p = p_* the two
    k-subsets carry the same product: the number of k-subsets of the packet of
    minimal product modulus is 2 inside the band, and their two products are
    distinct values there, while at the endpoint the two attaining subsets
    have one and the same product value.  Outside the band the minimizer is
    unique.

(2) Interior points ARE active: d(z) is nonzero off the real axis and takes
    opposite signs on the two sides, so dominance is exchanged.  This is the
    proof's own interior argument, run as a control.

(3) Sigma_k meets a small circle about an endpoint in exactly ONE point, the
    one on the band side.  The locus is one-sided at its ends, so a disc about
    an endpoint minus Sigma_k is connected and there are no two sides across
    which anything can exchange dominance.

(4) The label monodromy about an endpoint is the exchange t_+ <-> t_-; about an
    interior point of the band it is trivial.  Near an endpoint the two
    competitors are two sheets of one double cover rather than two functions,
    so the sign of d is not a function of p there.

(5) The endpoint is in the CLOSURE of the active part: interior points
    arbitrarily close to it are active.  This is why thm:riesz states its
    support equality with "the closure of the active part", and why that
    statement is unaffected.

Verdict: activity at an endpoint is not defined, the two competing k-subsets
coinciding there and the locus having no two sides, so the clause belongs on
the open interval.  Every displayed quantity is asserted, not merely printed.
"""

import itertools
import mpmath as mp

mp.mp.dps = 50

TOL_MERGE = mp.mpf('1e-18')      # a resolved double root at dps = 50
TOL_EQUIMOD = mp.mpf('1e-20')    # relative equality of two moduli
TOL_TRACK = mp.mpf('1e-15')      # continuation closure


# ---------------------------------------------------------------- polynomials

def poly_mul(u, v):
    """Polynomials as ascending coefficient lists."""
    w = [mp.mpc(0)] * (len(u) + len(v) - 1)
    for i, ui in enumerate(u):
        for j, vj in enumerate(v):
            w[i + j] += ui * vj
    return w


# ---------------------------------------------------------------- symbol data

class Symbol:
    """f = A/C with A = prod(1 - alpha_i t), C = prod(1 + beta_j t)."""

    def __init__(self, name, xs, ys):
        self.name = name
        self.xs = [mp.mpf(x) for x in xs]      # 0 < x_1 < x_2 < ... , alpha_i = 1/x_i
        self.ys = [mp.mpf(y) for y in ys]      # 0 < y_1 < y_2 < ... , beta_j = 1/y_j
        self.alphas = [1 / x for x in self.xs]
        self.betas = [1 / y for y in self.ys]
        A = [mp.mpc(1)]
        for a in self.alphas:
            A = poly_mul(A, [mp.mpc(1), -a])
        C = [mp.mpc(1)]
        for b in self.betas:
            C = poly_mul(C, [mp.mpc(1), b])
        self.A, self.C = A, C

    def f(self, t):
        num = mp.mpc(1)
        for a in self.alphas:
            num *= 1 - a * t
        den = mp.mpc(1)
        for b in self.betas:
            den *= 1 + b * t
        return num / den

    def logder(self, t):
        """f'/f, whose zeros off the zero set of f are the critical points."""
        s = mp.mpc(0)
        for a in self.alphas:
            s += -a / (1 - a * t)
        for b in self.betas:
            s += -b / (1 + b * t)
        return s

    def roots(self, p):
        """Zeros of H_p/p = A + q C, q = 1/p - 1, sorted by modulus."""
        q = 1 / mp.mpc(p) - 1
        n = max(len(self.A), len(self.C))
        H = [mp.mpc(0)] * n
        for i, c in enumerate(self.A):
            H[i] += c
        for i, c in enumerate(self.C):
            H[i] += q * c
        rs = mp.polyroots(list(reversed(H)), maxsteps=200, extraprec=200)
        return sorted(rs, key=lambda t: abs(t))


def bisect_zero(g, lo, hi, shrink=mp.mpf('1e-12')):
    lo = lo + shrink * (hi - lo)
    hi = hi - shrink * (hi - lo)
    glo, ghi = mp.re(g(lo)), mp.re(g(hi))
    if mp.sign(glo) == mp.sign(ghi):
        return None
    for _ in range(500):
        mid = (lo + hi) / 2
        gm = mp.re(g(mid))
        if gm == 0:
            return mid
        if mp.sign(gm) == mp.sign(glo):
            lo, glo = mid, gm
        else:
            hi, ghi = mid, gm
    return (lo + hi) / 2


def band_endpoints(sym, k):
    """tau_{k,pm} and p_{k,pm} = 1/(1 - f(tau_{k,pm})) of eq:pkpm."""
    assert k + 1 <= len(sym.xs) and k + 1 <= len(sym.ys)
    tp = bisect_zero(sym.logder, sym.xs[k - 1], sym.xs[k])
    tm = bisect_zero(sym.logder, -sym.ys[k], -sym.ys[k - 1])
    assert tp is not None and tm is not None, "no critical point of radial rank k"
    fp, fm = mp.re(sym.f(tp)), mp.re(sym.f(tm))
    assert fp < 0 and fm < 0, "critical values must be negative (lem:rank-critical-points)"
    pp, pm_ = 1 / (1 - fp), 1 / (1 - fm)
    assert 0 < pm_ < pp < 1, "eq:sigma-band requires 0 < p_- < p_+ < 1"
    return dict(tau_p=tp, tau_m=tm, p_p=pp, p_m=pm_)


# ------------------------------------------------ the two competing k-subsets

def competitors(sym, k, p):
    """(t_k, t_{k+1}, R_+, R_-) at parameter p, labels by modulus rank."""
    rs = sym.roots(p)
    assert len(rs) >= k + 2, "need k+2 finite level roots"
    inner = mp.mpc(1)
    for t in rs[:k - 1]:
        inner *= t
    tk, tk1 = rs[k - 1], rs[k]
    return tk, tk1, inner * tk, inner * tk1


def minimal_subsets(sym, k, p):
    """k-subsets of the (k+1)-packet attaining the minimal product modulus.

    Returns (n_attaining, n_distinct_values, min_modulus).  n_attaining counts
    index subsets; n_distinct_values counts distinct product VALUES among them,
    which is what "the two competing k-subsets" needs in order to name two
    objects at all.
    """
    rs = sym.roots(p)[:k + 1]
    prods = []
    for S in itertools.combinations(range(k + 1), k):
        pr = mp.mpc(1)
        for i in S:
            pr *= rs[i]
        prods.append((S, pr))
    mmin = min(abs(pr) for _, pr in prods)
    att = [(S, pr) for S, pr in prods if abs(pr) - mmin <= TOL_EQUIMOD * mmin]
    vals = []
    for _, pr in att:
        if all(abs(pr - v) > TOL_MERGE * max(abs(pr), 1) for v in vals):
            vals.append(pr)
    return len(att), len(vals), mmin


# --------------------------------------------------------------- continuation

def track(sym, params, start):
    """Continue the tracked root values along the parameter path."""
    cur = list(start)
    for p in params[1:]:
        rs = sym.roots(p)
        new, used = [], set()
        for v in cur:
            order = sorted((abs(r - v), i) for i, r in enumerate(rs) if i not in used)
            best, bi = order[0]
            second = order[1][0]
            assert second > 3 * best, (
                f"ambiguous continuation at p={mp.nstr(p, 8)}: "
                f"nearest {mp.nstr(best, 6)}, next {mp.nstr(second, 6)}")
            used.add(bi)
            new.append(rs[bi])
        cur = new
    return cur


def segment(a, b, steps):
    return [a + (b - a) * mp.mpf(j) / steps for j in range(steps + 1)]


def safe_radius(ends):
    """A circle radius keeping both endpoint discs inside (0,1) and off 0, 1."""
    W = ends['p_p'] - ends['p_m']
    return min(W, 1 - ends['p_p'], ends['p_m']) / 20


def circle(center, radius, steps, start_angle=mp.mpf(0)):
    return [center + radius * mp.exp(1j * (start_angle + 2 * mp.pi * mp.mpf(j) / steps))
            for j in range(steps + 1)]


# ------------------------------------------------------------------ question 1

def q1_merge(sym, k, ends):
    print("=" * 74)
    print(f"(1) [{sym.name}] the two competitors merge at each endpoint, k={k}")
    print("=" * 74)
    W = ends['p_p'] - ends['p_m']
    for label, p_star, tau, inward in (('p_+', ends['p_p'], ends['tau_p'], -1),
                                       ('p_-', ends['p_m'], ends['tau_m'], +1)):
        print(f"  endpoint {label} = {mp.nstr(p_star, 14)}   "
              f"tau = {mp.nstr(tau, 14)}")
        seps, scales = [], []
        for e in range(2, 13):
            s = mp.mpf(10) ** (-e)
            p = p_star + inward * s * W
            tk, tk1, Rp, Rm = competitors(sym, k, p)
            sep = abs(tk - tk1)
            assert abs(abs(tk) - abs(tk1)) <= TOL_EQUIMOD * abs(tk), (
                f"{label}: p inside the band must be equimodular, got "
                f"{mp.nstr(abs(abs(tk) - abs(tk1)), 6)}")
            assert abs(tk - mp.conj(tk1)) < TOL_MERGE * abs(tk), (
                f"{label}: the pair inside the band must be conjugate")
            assert abs(mp.im(tk)) > 0, f"{label}: the pair inside must be nonreal"
            assert abs(Rp - Rm) > TOL_MERGE * abs(Rp), (
                f"{label}: the two competitors must be distinct inside the band")
            seps.append(sep)
            scales.append(s)
        slopes = [mp.log(seps[i + 1] / seps[i]) / mp.log(scales[i + 1] / scales[i])
                  for i in range(len(seps) - 1)]
        for s, sep in zip(scales, seps):
            print(f"    p = {label} {'-' if inward < 0 else '+'} "
                  f"{mp.nstr(s, 2)}*W:  |t_k - t_(k+1)| = {mp.nstr(sep, 10)}")
        print(f"    log-log slopes: "
              + ", ".join(mp.nstr(s, 6) for s in slopes))
        for s in slopes[-3:]:
            assert abs(s - mp.mpf('0.5')) < mp.mpf('1e-3'), (
                f"{label}: separation should vanish like |p-p_*|^(1/2), slope {s}")

        # at the endpoint itself
        tk, tk1, Rp, Rm = competitors(sym, k, p_star)
        sep = abs(tk - tk1)
        print(f"    AT {label}:  |t_k - t_(k+1)| = {mp.nstr(sep, 6)}   "
              f"|R_+ - R_-| = {mp.nstr(abs(Rp - Rm), 6)}")
        assert sep < TOL_MERGE, f"{label}: the pair must coalesce, sep={sep}"
        assert abs(mp.im(tk)) < TOL_MERGE, f"{label}: the double root must be real"
        assert abs(tk - tau) < mp.mpf('1e-12'), (
            f"{label}: the coalescence must sit at tau, off by {abs(tk - tau)}")
        assert abs(Rp - Rm) < TOL_MERGE * abs(Rp), (
            f"{label}: the two competing products must coincide")

        # counting the minimizing k-subsets on the three sides
        for tag, p in ((f"inside  ({label} {'-' if inward<0 else '+'} 1e-4*W)",
                        p_star + inward * mp.mpf('1e-4') * W),
                       (f"at      {label}", p_star),
                       (f"outside ({label} {'+' if inward<0 else '-'} 1e-4*W)",
                        p_star - inward * mp.mpf('1e-4') * W)):
            n_att, n_val, mmin = minimal_subsets(sym, k, p)
            print(f"      {tag}: minimizing subsets = {n_att}, "
                  f"distinct product values = {n_val}")
            if 'inside' in tag:
                assert (n_att, n_val) == (2, 2), (tag, n_att, n_val)
            elif tag.startswith('at'):
                assert (n_att, n_val) == (2, 1), (tag, n_att, n_val)
            else:
                assert (n_att, n_val) == (1, 1), (tag, n_att, n_val)
    print("    VERDICT: at either endpoint the two competing k-subsets carry one"
          "\n    and the same product; two objects to compare exist only inside.")
    print()


# ------------------------------------------------------------------ question 2

def q2_interior_active(sym, k, ends):
    print("=" * 74)
    print(f"(2) [{sym.name}] interior points are active, k={k}")
    print("=" * 74)
    p0 = (ends['p_p'] + ends['p_m']) / 2
    tk, tk1, _, _ = competitors(sym, k, p0)
    up = tk if mp.im(tk) > 0 else tk1
    dn = tk1 if mp.im(tk) > 0 else tk
    print(f"  p_0 = {mp.nstr(p0, 14)},  t_+ = {mp.nstr(up, 10)}, "
          f"t_- = {mp.nstr(dn, 10)}")
    assert abs(abs(up) - abs(dn)) <= TOL_EQUIMOD * abs(up), "p_0 must be equimodular"
    W = ends['p_p'] - ends['p_m']
    for e in (2, 3, 4, 5):
        rho = (mp.mpf(10) ** (-e)) * W
        a_u, b_u = track(sym, segment(mp.mpc(p0), mp.mpc(p0) + 1j * rho, 24), [up, dn])
        a_d, b_d = track(sym, segment(mp.mpc(p0), mp.mpc(p0) - 1j * rho, 24), [up, dn])
        d_up = mp.log(abs(a_u)) - mp.log(abs(b_u))
        d_dn = mp.log(abs(a_d)) - mp.log(abs(b_d))
        print(f"    rho = {mp.nstr(rho, 6)}:  d(p_0+i rho) = {mp.nstr(d_up, 10)}, "
              f"d(p_0-i rho) = {mp.nstr(d_dn, 10)}")
        assert abs(d_up) > mp.mpf('1e-30'), "d must not vanish off the real axis"
        assert mp.sign(d_up) == -mp.sign(d_dn), (
            "d must take opposite signs on the two sides of the band")
        assert abs(d_up + d_dn) < mp.mpf('1e-25') * max(abs(d_up), 1), (
            "d(conj z) = -d(z) must hold")
    print("    VERDICT: dominance is exchanged across every interior point, as the"
          "\n    last paragraph of the proof of thm:principal-pair establishes.")
    print()


# ------------------------------------------------------------------ question 3

def q3_one_sided(sym, k, ends):
    print("=" * 74)
    print(f"(3) [{sym.name}] Sigma_k meets a circle about an endpoint once, k={k}")
    print("=" * 74)
    W = ends['p_p'] - ends['p_m']
    r = safe_radius(ends)
    for label, p_star, band_angle in (('p_+', ends['p_p'], mp.pi),
                                      ('p_-', ends['p_m'], mp.mpf(0))):
        gaps = []
        N = 40
        for j in range(N + 1):
            th = mp.pi * mp.mpf(j) / N
            p = p_star + r * mp.exp(1j * th)
            tk, tk1, _, _ = competitors(sym, k, p)
            gaps.append((th, (abs(tk1) - abs(tk)) / abs(tk1)))
        on_band = [g for th, g in gaps if abs(th - band_angle) < mp.mpf('1e-30')]
        off = [(th, g) for th, g in gaps if abs(th - band_angle) >= mp.mpf('1e-30')]
        gmin = min(g for _, g in off)
        th_min = [th for th, g in off if g == gmin][0]
        print(f"  endpoint {label}, radius r = {mp.nstr(r, 8)}")
        print(f"    on the band side (theta = {mp.nstr(band_angle, 4)}): "
              f"relative modulus gap = {mp.nstr(on_band[0], 6)}")
        print(f"    smallest gap elsewhere on the upper semicircle: "
              f"{mp.nstr(gmin, 8)} at theta = {mp.nstr(th_min, 8)}")
        assert abs(on_band[0]) <= TOL_EQUIMOD, (
            f"{label}: the band-side point must lie on Sigma_k")
        assert gmin > mp.mpf('1e-8'), (
            f"{label}: every other point of the circle must be off Sigma_k, "
            f"smallest gap {gmin}")
        # the lower semicircle is the mirror image, f having real coefficients
        for th in (mp.pi / 3, mp.pi / 2, 2 * mp.pi / 3):
            pu = p_star + r * mp.exp(1j * th)
            pl = p_star + r * mp.exp(-1j * th)
            gu = [abs(t) for t in sym.roots(pu)[:k + 1]]
            gl = [abs(t) for t in sym.roots(pl)[:k + 1]]
            for a, b in zip(gu, gl):
                assert abs(a - b) < mp.mpf('1e-25') * max(a, 1), "mirror symmetry"
    print("    VERDICT: Sigma_k meets each such circle in exactly one point, so a"
          "\n    disc about an endpoint minus Sigma_k is connected: there are no two"
          "\n    sides across which dominance could be exchanged.")
    print()


# ------------------------------------------------------------------ question 4

def q4_monodromy(sym, k, ends):
    print("=" * 74)
    print(f"(4) [{sym.name}] label monodromy, k={k}")
    print("=" * 74)
    r = safe_radius(ends)
    for label, p_star in (('p_+', ends['p_p']), ('p_-', ends['p_m'])):
        # start off the band, where the pair is real with distinct moduli
        start_angle = mp.mpf(0) if label == 'p_+' else mp.pi
        p0 = p_star + r * mp.exp(1j * start_angle)
        tk, tk1, _, _ = competitors(sym, k, p0)
        assert abs(mp.im(tk)) < mp.mpf('1e-25') and abs(mp.im(tk1)) < mp.mpf('1e-25'), (
            f"{label}: the pair off the band must be real")
        assert abs(tk1) - abs(tk) > mp.mpf('1e-8') * abs(tk1), (
            f"{label}: the pair off the band must have distinct moduli")
        a, b = track(sym, circle(mp.mpc(p_star), r, 240, start_angle), [tk, tk1])
        swapped = (abs(a - tk1) < TOL_TRACK * abs(tk1)
                   and abs(b - tk) < TOL_TRACK * abs(tk))
        fixed = (abs(a - tk) < TOL_TRACK * abs(tk)
                 and abs(b - tk1) < TOL_TRACK * abs(tk1))
        print(f"  loop about {label}: t_k -> {mp.nstr(a, 10)}, "
              f"t_(k+1) -> {mp.nstr(b, 10)}   (started at "
              f"{mp.nstr(tk, 10)}, {mp.nstr(tk1, 10)})")
        assert swapped and not fixed, (
            f"{label}: the monodromy about a band endpoint must exchange the labels")
        print(f"    -> labels EXCHANGED")

    p0 = (ends['p_p'] + ends['p_m']) / 2
    r_in = min(ends['p_p'] - p0, p0 - ends['p_m']) / 4
    tk, tk1, _, _ = competitors(sym, k, p0 + r_in)
    a, b = track(sym, circle(mp.mpc(p0), r_in, 240), [tk, tk1])
    fixed = (abs(a - tk) < TOL_TRACK * abs(tk) and abs(b - tk1) < TOL_TRACK * abs(tk1))
    print(f"  loop about the interior p_0 = {mp.nstr(p0, 10)} at radius "
          f"{mp.nstr(r_in, 8)}: t_k -> {mp.nstr(a, 10)}")
    assert fixed, "the monodromy about an interior point must be trivial"
    print(f"    -> labels FIXED")
    print("    VERDICT: about an endpoint the two competitors are two sheets of one"
          "\n    double cover, so no single-valued sign of d exists there; about an"
          "\n    interior point they are two functions and the sign is well defined.")
    print()


# ------------------------------------------------------------------ question 5

def q5_closure(sym, k, ends):
    print("=" * 74)
    print(f"(5) [{sym.name}] each endpoint lies in the closure of the active part")
    print("=" * 74)
    W = ends['p_p'] - ends['p_m']
    for label, p_star, inward in (('p_+', ends['p_p'], -1), ('p_-', ends['p_m'], +1)):
        for e in (2, 3, 5, 7):
            s = mp.mpf(10) ** (-e)
            p = p_star + inward * s * W
            tk, tk1, _, _ = competitors(sym, k, p)
            up = tk if mp.im(tk) > 0 else tk1
            dn = tk1 if mp.im(tk) > 0 else tk
            rho = s * W / 10
            a_u, b_u = track(sym, segment(mp.mpc(p), mp.mpc(p) + 1j * rho, 24), [up, dn])
            a_d, b_d = track(sym, segment(mp.mpc(p), mp.mpc(p) - 1j * rho, 24), [up, dn])
            d_up = mp.log(abs(a_u)) - mp.log(abs(b_u))
            d_dn = mp.log(abs(a_d)) - mp.log(abs(b_d))
            assert mp.sign(d_up) == -mp.sign(d_dn) and abs(d_up) > mp.mpf('1e-40'), (
                f"{label}: the point at distance {s}*W must still be active")
            if True:
                print(f"  {label} at distance {mp.nstr(s, 2)}*W: active, "
                      f"d = +-{mp.nstr(abs(d_up), 8)}")
    print("    VERDICT: the active part accumulates at both endpoints, so its"
          "\n    closure is the whole of [p_(k,-), p_(k,+)] and thm:riesz's support"
          "\n    equality is unaffected by the scoping.")
    print()


if __name__ == '__main__':
    K = 3
    syms = [
        Symbol("self-dual geometric q=1/2, 10 factors",
               [2 ** m for m in range(10)], [2 ** m for m in range(10)]),
        Symbol("asymmetric simple-factor",
               [1, 2, 3, 4, 5, 6, 7, 8],
               [mp.mpf('1.5'), mp.mpf('3.5'), 7, 15, 31, 63, 127, 255]),
    ]
    for sym in syms:
        ends = band_endpoints(sym, K)
        print()
        print("#" * 74)
        print(f"# symbol: {sym.name}")
        print(f"#   p_(3,-) = {mp.nstr(ends['p_m'], 16)},  "
              f"p_(3,+) = {mp.nstr(ends['p_p'], 16)}")
        print(f"#   tau_(3,-) = {mp.nstr(ends['tau_m'], 16)},  "
              f"tau_(3,+) = {mp.nstr(ends['tau_p'], 16)}")
        print("#" * 74)
        q1_merge(sym, K, ends)
        q2_interior_active(sym, K, ends)
        q3_one_sided(sym, K, ends)
        q4_monodromy(sym, K, ends)
        q5_closure(sym, K, ends)
    print("=" * 74)
    print("ALL ASSERTIONS PASSED")
    print("reading: activity at a band endpoint is NOT DEFINED -- the two")
    print("competing k-subsets coincide there (Q1) and Sigma_k has no two sides")
    print("there (Q3, Q4) -- while every interior point is active (Q2) and the")
    print("endpoints lie in the closure of the active part (Q5).")
    print("=" * 74)
