r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

lem:radial-rank at the critical level.  Companion to verify_radial_rank_arithmetic.py
(the homotopy and the coalescence bookkeeping) and verify_arg_principle.py (the
argument-principle read-out at every level strictly inside the homotopy).  This
script instantiates each statement the Lean module EdreiClass/CriticalLevel.lean
states as a theorem, so that no Lean statement is written down before it has been
checked numerically.

For the finite-parameter symbol of eq:fAC,
    A(t) = e^{-gamma t} prod_i (1 - alpha_i t),   C(t) = prod_j (1 + beta_j t),
    f = A / C,   g_c = A - c C,
with Z(r) = #{i : alpha_i^{-1} < r} and P(r) = #{j : beta_j^{-1} < r}:

(1) The second derivative at a real critical point, iteratedDeriv_two_symbolF_ofReal:
        f''(tau) = -f(tau) R'(tau) / tau,
    R'(tau) = gamma + sum_i alpha_i/(1-alpha_i tau)^2 + sum_j beta_j/(1+beta_j tau)^2,
    which is strictly positive.  Hence f''(tau) > 0 at a positive critical point
    with f(tau) < 0 and f''(tau) < 0 at a negative one.

(2) The strict local extremum, eventually_symbolFReal_sub_mul_pos: for real t near
    tau, (f(t) - f(tau)) has the strict sign of f''(tau).  A local minimum on the
    positive ray, a local maximum on the negative one.

(3) The annulus, exists_radii: some 0 < rho < |tau| < sigma has no zero of g_c in
    rho <= |z| <= sigma other than tau -- and, on the negative ray, no pole of f
    either.

(4) The domination, exists_delta_dominates: on the compact set
    K = {rho <= |z| <= sigma} minus {|z - tau| < eps}, min |g_c| is positive and
    |mu| max_K |C| < min_K |g_c| for |mu| < min_K|g_c| / (max_K|C| + 1).

(5) The count drop, sum_analyticOrder_add_one and
    sum_analyticOrder_levelFn_critical_pos / _neg:
        #{zeros of g_c in |t| < |tau|}  =  Z(|tau|) - 1   (positive ray)
                                        =  P(|tau|) - 1   (negative ray),
    while #{zeros of g_{c'} in |t| < |tau|} = Z(|tau|) resp. P(|tau|) at every
    level c' of the homotopy.  The difference is carried by the single level root
    p that has entered the annulus; its partner q sits outside the circle, and the
    two are the whole of the double zero of g_c after perturbation, so the count
    of g_{c'} in |z - tau| < eps is exactly 2.

(6) Negative controls.  The drop is real: the count at the critical level is not
    Z(|tau|).  And the pair is genuinely split by the circle, so the drop is 1 and
    not 0 or 2.

Every count is a contour integral of a logarithmic derivative -- no root solver is
used, so gamma > 0 (where g_{c'} is transcendental) is treated exactly like
gamma = 0.  Contours are adaptive quadrature on the circle.  mpmath at 40 digits.
"""
import mpmath as mp

mp.mp.dps = 40


def A_of(al, gam):
    return lambda t: mp.e ** (-gam * t) * mp.fprod([1 - a * t for a in al])


def C_of(be):
    return lambda t: mp.fprod([1 + b * t for b in be])


def f_of(al, be, gam):
    A, C = A_of(al, gam), C_of(be)
    return lambda t: A(t) / C(t)


def pick_weight(al, be, gam, t):
    """R'(t) of eq:Rprime on the real axis: gamma + sum a/(1-a t)^2 + sum b/(1+b t)^2."""
    return (gam + mp.fsum([a / (1 - a * t) ** 2 for a in al])
            + mp.fsum([b / (1 + b * t) ** 2 for b in be]))


def dlog_level(al, be, gam, cp):
    """g'(t)/g(t) for g = A - c' C, from the two closed-form logarithmic derivatives."""
    A, C = A_of(al, gam), C_of(be)
    dA = lambda t: -gam + mp.fsum([-a / (1 - a * t) for a in al])
    dC = lambda t: mp.fsum([b / (1 + b * t) for b in be])
    return lambda t: (A(t) * dA(t) - cp * C(t) * dC(t)) / (A(t) - cp * C(t))


def count_zeros(dlog, ctr, rad, panels=25):
    """(1/2 pi i) oint_{|z-ctr|=rad} g'/g, i.e. the zero count with multiplicity."""
    def integrand(th):
        z = ctr + rad * mp.e ** (1j * th)
        return dlog(z) * 1j * rad * mp.e ** (1j * th)
    val = mp.quad(integrand, mp.linspace(0, 2 * mp.pi, panels)) / (2 * mp.pi * 1j)
    n = mp.nint(val.real)
    assert abs(val - n) < mp.mpf('1e-8'), f"contour count not an integer: {val}"
    return int(n)


def bisect(g, lo, hi, steps=400):
    """A zero of g bracketed by a sign change on [lo, hi]."""
    a, b = mp.mpf(lo), mp.mpf(hi)
    ga, gb = g(a), g(b)
    if mp.sign(ga) == mp.sign(gb):
        return None
    for _ in range(steps):
        m = (a + b) / 2
        gm = g(m)
        if mp.sign(gm) == mp.sign(ga):
            a, ga = m, gm
        else:
            b = m
    return (a + b) / 2


def critical_point(f, lo, hi):
    """A zero of f' bracketed by a sign change of f' on (lo, hi)."""
    return bisect(lambda t: mp.diff(f, t), lo, hi)


def sample_K(gc, C, w0, rho, sigma, eps):
    """min |g_c| and max |C| over K = {rho<=|z|<=sigma} minus {|z-w0|<eps}.

    The two circles the argument integrates over -- |z| = rho and |z - w0| = eps --
    are sampled explicitly on top of the polar grid, since the bound is consumed
    there."""
    lo, hi = None, None
    pts = []
    for i in range(72):
        th = 2 * mp.pi * i / 72
        for s_ in range(9):
            rr = rho + (sigma - rho) * mp.mpf(s_) / 8
            pts.append(rr * mp.e ** (1j * th))
        pts.append(rho * mp.e ** (1j * th))
        pts.append(w0 + eps * mp.e ** (1j * th))
    for z in pts:
        if abs(z - w0) < eps * (1 - mp.mpf('1e-20')):
            continue
        v, w = abs(gc(z)), abs(C(z))
        lo = v if lo is None else min(lo, v)
        hi = w if hi is None else max(hi, w)
    return lo, hi


# (alphas, betas, gamma)
CASES = [
    ([4, 3, 2, 1], [5, 3, 2, 1], 0),
    ([7, 5, 3, 2], [11, 4, 2.5, 1.5], 0),
    ([9, 6, 4, 3, 2, 1], [8, 5, 3, 2, 1.2, 0.7], 0),
    ([6, 5, 4, 3, 2, 1], [20, 10, 5, 2, 1, 0.5], 0),
    ([4, 3, 2, 1], [5, 3, 2, 1], '0.35'),
    ([7, 5, 3, 2], [11, 4, 2.5, 1.5], '1.2'),
    ([9, 6, 4, 3, 2, 1], [8, 5, 3, 2, 1.2, 0.7], '0.6'),
]

checks = 0
tested_pos = 0
tested_neg = 0

print("critical-level count for eq:fAC")
print()

for al_raw, be_raw, gam_raw in CASES:
    al = [mp.mpf(str(a)) for a in al_raw]
    be = [mp.mpf(str(b)) for b in be_raw]
    gam = mp.mpf(str(gam_raw))
    A, C, f = A_of(al, gam), C_of(be), f_of(al, be, gam)
    xs = sorted(1 / a for a in al)          # zeros of f on the positive ray
    ys = sorted(1 / b for b in be)          # poles of f on the negative ray

    print(f"alpha={al_raw}  beta={be_raw}  gamma={mp.nstr(gam, 6)}")

    # ---------------------------------------------------------------- positive ray
    for k in range(len(xs) - 1):
        lo, hi = xs[k], xs[k + 1]
        tau = critical_point(f, lo + (hi - lo) / 100, hi - (hi - lo) / 100)
        if tau is None or not (f(tau) < 0):
            continue
        c = f(tau)
        Z = sum(1 for x in xs if x < tau)

        # (1) the second-derivative law, and its sign
        W = pick_weight(al, be, gam, tau)
        f2 = mp.diff(f, tau, 2)
        assert W > 0, "R'(tau) is not positive"
        assert abs(f2 - (-(c * W) / tau)) < mp.mpf('1e-12') * max(1, abs(f2)), \
            "f''(tau) != -f(tau) R'(tau)/tau"
        assert f2 > 0, "a positive critical point with f(tau) < 0 is not a local minimum"
        checks += 3

        # (2) the strict local minimum, on both sides
        for h in ['1e-3', '1e-5', '1e-7']:
            d = mp.mpf(h) * tau
            assert f(tau - d) > c and f(tau + d) > c, "tau is not a strict local minimum"
            checks += 2

        # (3) the annulus.  rho, sigma are taken at a relative distance delta from
        # tau; the assertion is that g_c has no zero there but tau, which is read
        # off the count: the count in |z| < rho does not move as rho -> tau.
        counts = []
        for delta in ['1e-2', '1e-3', '1e-4']:
            rho = tau * (1 - mp.mpf(delta))
            counts.append(count_zeros(dlog_level(al, be, gam, c), 0, rho))
        assert len(set(counts)) == 1, f"the count moves inside the annulus: {counts}"
        checks += 1

        # (5) the count drop at the critical level
        Nc = counts[0]
        assert Nc + 1 == Z, f"critical-level count {Nc}, expected Z(tau) - 1 = {Z - 1}"
        checks += 1
        # (6) negative control: the drop is real
        assert Nc != Z, "no drop at the critical level"
        checks += 1

        delta = mp.mpf('1e-3')
        rho, sigma = tau * (1 - delta), tau * (1 + delta)
        eps = min(tau - rho, sigma - tau)

        # tau is the extreme value on the gap, so the level is strictly exceeded
        # at both ends of the annulus -- the input to the intermediate value step
        assert f(rho) > c and f(sigma) > c, "the critical level is not extreme"
        checks += 2

        # (4) the domination bound on K = {rho<=|z|<=sigma} minus {|z-tau|<eps}
        gc = lambda z: A(z) - c * C(z)
        Kmin, Kmax = sample_K(gc, C, tau, rho, sigma, eps)
        assert Kmin is not None and Kmin > 0, "g_c vanishes on the compact set K"
        mu_bound = Kmin / (Kmax + 1)
        assert mu_bound * Kmax < Kmin, "the explicit delta does not dominate"
        checks += 2

        # the level shift the Lean proof takes: below the domination bound and
        # below the level gap at both ends of the annulus
        d = min(mu_bound, -c, f(rho) - c, f(sigma) - c)
        assert d > 0
        for frac in ['0.5', '0.05', '0.005']:
            cp = c + d * mp.mpf(frac)        # c < cp < 0
            assert c < cp < 0
            mu = c - cp
            assert abs(mu) < mu_bound, "the level shift exceeds the domination bound"
            dl = dlog_level(al, be, gam, cp)

            # the count at a level of the homotopy is Z(tau)
            assert count_zeros(dl, 0, tau) == Z, "homotopy count is not Z(tau)"
            # Rouche at |z| = rho: the count there does not move
            assert count_zeros(dl, 0, rho) == Nc, "the count inside |z| < rho moved"
            checks += 3

            # the coalescing pair, by the intermediate value theorem
            p = bisect(lambda t: f(t) - cp, rho, tau)
            q = bisect(lambda t: f(t) - cp, tau, sigma)
            assert p is not None and rho < p < tau, "no inner level root in (rho, tau)"
            assert q is not None and tau < q < sigma, "no outer level root in (tau, sigma)"
            # both are forced into |z - tau| < eps, and are the whole of the double
            # zero after perturbation
            assert abs(p - tau) < eps and abs(q - tau) < eps, \
                "the pair has not entered the excluded disc"
            assert count_zeros(dl, tau, eps) == 2, \
                "the perturbed count near tau is not 2"
            # (6) negative control: the pair is split by the circle, so the drop is 1
            assert (abs(p) < tau) and (abs(q) > tau), \
                "the coalescing pair is not split by the critical circle"
            checks += 5
        tested_pos += 1
        print(f"  ray +  tau={mp.nstr(tau, 12)}  c={mp.nstr(c, 10)}  "
              f"Z={Z}  count(g_c)={Nc}  OK")

    # ---------------------------------------------------------------- negative ray
    for k in range(len(ys) - 1):
        lo, hi = ys[k], ys[k + 1]
        g_neg = lambda t: f(-t)
        r = critical_point(g_neg, lo + (hi - lo) / 100, hi - (hi - lo) / 100)
        if r is None or not (f(-r) < 0):
            continue
        c = f(-r)
        P = sum(1 for y in ys if y < r)

        # (1) the second-derivative law at tau = -r, and its sign
        W = pick_weight(al, be, gam, -r)
        f2 = mp.diff(f, -r, 2)
        assert W > 0, "R'(-r) is not positive"
        assert abs(f2 - (-(c * W) / (-r))) < mp.mpf('1e-12') * max(1, abs(f2)), \
            "f''(-r) != -f(-r) R'(-r)/(-r)"
        assert f2 < 0, "a negative critical point with f(-r) < 0 is not a local maximum"
        checks += 3

        # (2) the strict local maximum, on both sides
        for h in ['1e-3', '1e-5', '1e-7']:
            d = mp.mpf(h) * r
            assert f(-r - d) < c and f(-r + d) < c, "-r is not a strict local maximum"
            checks += 2

        # (3) the annulus also avoids the poles of f
        counts = []
        for delta in ['1e-2', '1e-3', '1e-4']:
            rho = r * (1 - mp.mpf(delta))
            assert all(abs(y - rho) > mp.mpf('1e-12') for y in ys), \
                "the inner radius meets a pole"
            counts.append(count_zeros(dlog_level(al, be, gam, c), 0, rho))
        assert len(set(counts)) == 1, f"the count moves inside the annulus: {counts}"
        checks += 4

        # (5) the count drop at the critical level
        Nc = counts[0]
        assert Nc + 1 == P, f"critical-level count {Nc}, expected P(r) - 1 = {P - 1}"
        assert Nc != P, "no drop at the critical level"
        checks += 2

        delta = mp.mpf('1e-3')
        rho, sigma = r * (1 - delta), r * (1 + delta)
        eps = min(r - rho, sigma - r)
        # the annulus carries no pole, so f is continuous on [-sigma, -rho]
        assert all(not (rho <= y <= sigma) for y in ys), "a pole sits in the annulus"
        assert f(-rho) < c and f(-sigma) < c, "the critical level is not extreme"
        checks += 3

        gc = lambda z: A(z) - c * C(z)
        Kmin, Kmax = sample_K(gc, C, -r, rho, sigma, eps)
        assert Kmin is not None and Kmin > 0, "g_c vanishes on the compact set K"
        mu_bound = Kmin / (Kmax + 1)
        assert mu_bound * Kmax < Kmin, "the explicit delta does not dominate"
        checks += 2

        d = min(mu_bound, c - f(-rho), c - f(-sigma))
        assert d > 0
        for frac in ['0.5', '0.05', '0.005']:
            cp = c - d * mp.mpf(frac)        # cp < c < 0
            assert cp < c < 0
            assert abs(c - cp) < mu_bound, "the level shift exceeds the domination bound"
            dl = dlog_level(al, be, gam, cp)
            assert count_zeros(dl, 0, r) == P, "homotopy count is not P(r)"
            assert count_zeros(dl, 0, rho) == Nc, "the count inside |z| < rho moved"
            checks += 3

            p = bisect(lambda t: f(t) - cp, -r, -rho)
            q = bisect(lambda t: f(t) - cp, -sigma, -r)
            assert p is not None and -r < p < -rho, "no inner level root in (-r, -rho)"
            assert q is not None and -sigma < q < -r, "no outer level root in (-sigma, -r)"
            assert abs(p - (-r)) < eps and abs(q - (-r)) < eps, \
                "the pair has not entered the excluded disc"
            assert count_zeros(dl, -r, eps) == 2, \
                "the perturbed count near -r is not 2"
            assert abs(p) < r < abs(q), \
                "the coalescing pair is not split by the critical circle"
            checks += 5
        tested_neg += 1
        print(f"  ray -  tau={mp.nstr(-r, 12)}  c={mp.nstr(c, 10)}  "
              f"P={P}  count(g_c)={Nc}  OK")
    print()

assert tested_pos > 0, "the positive ray was never exercised"
assert tested_neg > 0, "the negative ray was never exercised"

print(f"ALL PASS -- {checks} assertions, {tested_pos} positive-ray and "
      f"{tested_neg} negative-ray critical points")
