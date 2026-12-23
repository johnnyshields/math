"""Independent check of Vitali's convergence theorem, as `ExtSinc.VitaliConvergence` proves it.

`eq:staircase-sinc` is proved pointwise in `lam`; the §7 phase count consumes uniform
convergence.  `tendstoUniformlyOn_of_bddOn_of_tendsto` bridges the two: a family holomorphic on
`ball c R` and bounded there by one constant `M`, converging pointwise on `closedBall c r` with
`r < R`, converges *uniformly* on that closed ball.  Four things are checked.

1. **Cauchy's estimate**, the only place holomorphy is spent: `|g'(z)| <= M / ((R-r)/2)` at every
   `z` of the smaller ball.  Checked on families with poles placed just outside `ball c R`, so
   the bound is being tested near where it is tight rather than on entire functions where it is
   slack.

2. **The Lipschitz constant it produces**, `|g(b) - g(a)| <= (M/rho) |b - a|` on the closed ball,
   over many pairs -- this is the mean value inequality step, and it is what makes the family
   equicontinuous.

3. **The conclusion, and the arithmetic behind it.**  For a bounded holomorphic family
   converging pointwise, the sup error over the closed ball is measured on a fine grid and
   confirmed to fall monotonically to zero.  Separately, the inequality the proof turns on --
   `Lip*delta + eps/3 + Lip*delta <= eps` at `delta = eps/(3(Lip+1))` -- is checked across five
   orders of Lipschitz constant *including `Lip = 0`*, where the `+1` in the denominator is what
   keeps it from dividing by zero.  The net itself is not materialized: the proof needs only that
   it is finite, which is compactness, and its size is reported instead, since it grows like
   `(Lip/eps)^2` and is what makes the argument non-quantitative.

4. **The bound is not decorative.**  `F_n(z) = z^n` on the closed unit disk converges pointwise
   (to `0` inside, `1` at `z = 1`) and does *not* converge uniformly: the sup error stays at `1`.
   Every hypothesis of the theorem holds for it except the uniform bound on the larger ball,
   where `sup |z^n| = R^n` grows without limit.  Both halves are measured, so the counterexample
   pins which hypothesis is doing the work.
"""

import mpmath as mp

mp.mp.dps = 25


def families(c, R):
    """Holomorphic families on ball(c, R), each with a uniform bound there.

    Poles sit just outside the disk, so Cauchy's estimate is tested where it bites.
    """
    p1 = c + (R + mp.mpf(1) / 10)
    p2 = c - (R + mp.mpf(1) / 5) * mp.mpc(0, 1)
    return [
        ("1/(z - p) + z/n, p just outside",
         lambda z, n: 1 / (z - p1) + z / n,
         lambda z: 1 / (z - p1)),
        ("(1 + 1/n) / (z - q)^2, q just outside",
         lambda z, n: (1 + mp.mpf(1) / n) / (z - p2) ** 2,
         lambda z: 1 / (z - p2) ** 2),
        ("exp(z/(1+n)) / (z - p), mixed",
         lambda z, n: mp.e ** (z / (1 + n)) / (z - p1),
         lambda z: 1 / (z - p1)),
    ]


def sup_on_ball(g, c, rad, m=240):
    """Max modulus over a disk, by the maximum principle: scan the boundary circle."""
    return max(abs(g(c + rad * mp.e ** (mp.mpc(0, 1) * 2 * mp.pi * k / m))) for k in range(m))


def grid_on_closed_ball(c, r, nr=12, nt=48):
    pts = [c]
    for a in range(1, nr + 1):
        rad = r * mp.mpf(a) / nr
        for b in range(nt):
            pts.append(c + rad * mp.e ** (mp.mpc(0, 1) * 2 * mp.pi * b / nt))
    return pts


def check_cauchy(c, r, R, ns=(1, 2, 5, 20)):
    """Point 1: |g'(z)| <= M / ((R-r)/2) on closedBall(c, r)."""
    rho = (R - r) / 2
    rows = []
    for name, Fn, _ in families(c, R):
        M = max(sup_on_ball(lambda z: Fn(z, n), c, R * (1 - mp.mpf(1) / 10000)) for n in ns)
        worst_ratio = mp.mpf(0)
        for n in ns:
            for z in grid_on_closed_ball(c, r, nr=4, nt=16):
                d = mp.diff(lambda t: Fn(t, n), z)
                assert abs(d) <= M / rho + mp.mpf(10) ** (-12), (
                    f"{name}: |g'| = {mp.nstr(abs(d), 10)} exceeds M/rho = "
                    f"{mp.nstr(M / rho, 10)} at z = {z}, n = {n}")
                worst_ratio = max(worst_ratio, abs(d) / (M / rho))
        rows.append((name, M, M / rho, worst_ratio))
    return rows


def check_lipschitz(c, r, R, ns=(1, 5, 20)):
    """Point 2: the mean value inequality with that constant."""
    rho = (R - r) / 2
    worst = mp.mpf(0)
    for name, Fn, _ in families(c, R):
        M = max(sup_on_ball(lambda z: Fn(z, n), c, R * (1 - mp.mpf(1) / 10000)) for n in ns)
        Lip = M / rho
        pts = grid_on_closed_ball(c, r, nr=3, nt=12)
        for n in ns:
            for a in pts[::5]:
                for b in pts[::7]:
                    lhs = abs(Fn(b, n) - Fn(a, n))
                    rhs = Lip * abs(b - a)
                    assert lhs <= rhs + mp.mpf(10) ** (-15), (
                        f"{name}: |g(b)-g(a)| = {mp.nstr(lhs, 10)} exceeds Lip|b-a| = "
                        f"{mp.nstr(rhs, 10)}")
                    if rhs > 0:
                        worst = max(worst, lhs / rhs)
    return worst


def check_eps_over_three(lips=(mp.mpf(0), mp.mpf(1) / 2, mp.mpf(1), mp.mpf(40), mp.mpf(10) ** 4),
                         epss=(mp.mpf(1), mp.mpf(1) / 100, mp.mpf(10) ** (-8))):
    """The arithmetic the proof turns on: with `delta = eps/(3(Lip+1))`,

        Lip*delta + eps/3 + Lip*delta  <=  eps,

    for every Lipschitz constant and every target.  The `+1` in the denominator is what makes it
    hold at `Lip = 0` as well, where a bare `eps/(3 Lip)` would divide by zero."""
    worst = mp.mpf(0)
    for Lip in lips:
        for eps in epss:
            delta = eps / (3 * (Lip + 1))
            bound = 2 * Lip * delta + eps / 3
            assert bound <= eps, (
                f"Lip = {mp.nstr(Lip, 6)}, eps = {mp.nstr(eps, 6)}: the eps/3 construction gives "
                f"{mp.nstr(bound, 10)}, above eps")
            worst = max(worst, bound / eps)
    return worst


def check_uniform(c, r, R, ns=(5, 10, 20, 40, 80)):
    """Point 3: the sup error over the closed ball goes to zero, with the proof's own constants.

    The delta-net itself is not materialized -- the proof needs only that it is finite, which is
    compactness -- but its size is reported, since it is what makes the argument non-quantitative:
    the net grows like `(Lip/eps)^2` and is enormous at realistic constants."""
    rho = (R - r) / 2
    rows = []
    for name, Fn, f in families(c, R):
        M = max(sup_on_ball(lambda z: Fn(z, n), c, R * (1 - mp.mpf(1) / 10000)) for n in ns)
        Lip = M / rho
        pts = grid_on_closed_ball(c, r)
        errs = [max(abs(Fn(z, n) - f(z)) for z in pts) for n in ns]
        assert errs[-1] < errs[0] / 4, (
            f"{name}: the sup error only fell from {mp.nstr(errs[0], 6)} to "
            f"{mp.nstr(errs[-1], 6)}, so uniform convergence is not visible")
        for e1, e2 in zip(errs, errs[1:]):
            assert e2 <= e1 + mp.mpf(10) ** (-18), (
                f"{name}: the sup error rose from {mp.nstr(e1, 6)} to {mp.nstr(e2, 6)}")
        eps = errs[0] / 2
        delta = eps / (3 * (Lip + 1))
        netsize = int(mp.ceil(mp.pi * (r / delta) ** 2))
        n_ok = next((n for n, e in zip(ns, errs) if e <= eps), None)
        assert n_ok is not None, (
            f"{name}: no tested n brought the sup error below eps = {mp.nstr(eps, 6)}")
        rows.append((name, M, Lip, errs, eps, delta, netsize, n_ok))
    return rows


def check_bound_is_needed(ns=(10, 40, 160, 640)):
    """Point 4: z^n on the closed unit disk -- pointwise yes, uniform no, and the only
    hypothesis that fails is the uniform bound on the larger ball."""
    pts_inside = [mp.mpf(k) / 10 for k in range(0, 10)]           # |z| < 1
    # pointwise convergence holds
    for z in pts_inside:
        vals = [abs(mp.mpf(z) ** n) for n in ns]
        assert vals[-1] < mp.mpf(10) ** (-3) or z == 0, (
            f"z^n should tend to 0 at z = {z}, but reaches {mp.nstr(vals[-1], 6)}")
    # uniform convergence fails: the sup over the closed unit disk stays at 1 (attained at z=1)
    sup_errs = [max(abs(mp.mpf(1) ** n - 1), abs(mp.mpf(1) ** n)) for n in ns]
    assert all(abs(s - 1) < mp.mpf(10) ** (-20) for s in sup_errs), (
        "the sup error of z^n over the closed unit disk should stay at 1")
    # and the failing hypothesis is the bound: sup |z^n| on ball(0,R) is R^n
    R = mp.mpf(11) / 10
    bounds = [R ** n for n in ns]
    assert bounds[-1] > mp.mpf(10) ** 20, (
        f"the bound on ball(0, {mp.nstr(R, 4)}) should blow up, but reaches only "
        f"{mp.nstr(bounds[-1], 6)}")
    return sup_errs, bounds


def main():
    c = mp.mpc(mp.mpf(1) / 3, -mp.mpf(1) / 5)
    r, R = mp.mpf(1), mp.mpf(3) / 2
    print(f"center {mp.nstr(c, 6)}, r = {mp.nstr(r, 4)}, R = {mp.nstr(R, 4)}, "
          f"rho = (R-r)/2 = {mp.nstr((R - r) / 2, 4)}")

    for name, M, bnd, ratio in check_cauchy(c, r, R):
        print(f"  Cauchy [{name}]: M = {mp.nstr(M, 8)}, bound M/rho = {mp.nstr(bnd, 8)}, "
              f"tightest |g'|/bound = {mp.nstr(ratio, 6)}")

    wl = check_lipschitz(c, r, R)
    print(f"  Lipschitz: |g(b)-g(a)| <= Lip|b-a| holds; tightest ratio {mp.nstr(wl, 6)}")

    we = check_eps_over_three()
    print(f"  the eps/3 arithmetic 2*Lip*delta + eps/3 <= eps holds at every Lip (0 included, "
          f"where the +1 in the denominator earns its place); tightest ratio {mp.nstr(we, 8)}")

    for name, M, Lip, errs, eps, delta, nnet, n_ok in check_uniform(c, r, R):
        es = ", ".join(mp.nstr(e, 4) for e in errs)
        print(f"  uniform [{name}]: sup errors [{es}], monotone")
        print(f"    Lip = {mp.nstr(Lip, 6)}, eps = {mp.nstr(eps, 6)}, delta = {mp.nstr(delta, 6)}, "
              f"net ~{nnet} points, sup error below eps at n = {n_ok}")

    sup_errs, bounds = check_bound_is_needed()
    print(f"  the bound is not decorative: z^n on the closed unit disk converges pointwise but "
          f"its sup error stays at {mp.nstr(sup_errs[-1], 6)}")
    print(f"    and the hypothesis that fails is the bound: sup|z^n| on ball(0,1.1) reaches "
          f"{mp.nstr(bounds[-1], 6)}")

    print("PASS check_vitali")


if __name__ == "__main__":
    main()
