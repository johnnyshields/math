"""Independent check of the polar Laplacian and Green's identity on an annulus.

`ExtSinc.PolarLaplacian` and `ExtSinc.CircleFlux` prove, for an arbitrary `C^2` function on the
plane, the two statements Mathlib does not carry and that the delta of `cor:exterior-potential`
consumes:

1. **the polar Laplacian** -- at `c + r e^{i theta}` with `r > 0`,

       d_r^2 u + r^-1 d_r u + r^-2 d_theta^2 u = Laplacian u;

2. **Green's identity on an annulus**, in flux form -- the integral of the Laplacian over
   `eps <= |z - c| <= R`, taken in polar form, is the net outward flux through the two boundary
   circles,

       int_eps^R ( s int_0^{2pi} Laplacian u(c + s e^{i theta}) d theta ) ds
         = Phi(R) - Phi(eps),      Phi(r) = r int_0^{2pi} Du[e^{i theta}] d theta;

3. **the same identity tested against `log r`** -- the shape the Riesz identity consumes.
   Integration by parts against the flux leaves the boundary terms weighted by `log`, minus
   `2 pi` times the change in the circle average, because `log'(r) = 1/r` cancels the radius the
   flux carries.

All three are checked here at high precision on functions chosen so that a sign or factor error cannot
hide: a harmonic function (where both sides must vanish identically -- a null test), a function
with constant Laplacian (where the flux is the enclosed area times that constant, so the answer is
known in closed form), and two generic non-harmonic functions with no symmetry to exploit.

The intermediate identity is checked too, since it is the step that carries the cancellation:

       int_0^{2pi} d_theta^2 u d theta = 0,

which holds for *every* `C^2` function by periodicity alone, and is what makes the angular part of
the Laplacian drop out of the averaged identity.

Finally the flux is confirmed to be `2 pi r` times the radial derivative of the circle average,
which is the form the `(2 pi)^-1` of the Riesz identity comes from.
"""

import mpmath as mp

mp.mp.dps = 30

TOL = mp.mpf(10) ** (-12)


def make_cases():
    """Test functions on the plane, as (name, u(x,y), Laplacian u(x,y), notes)."""
    return [
        ("harmonic  x^2 - y^2",
         lambda x, y: x ** 2 - y ** 2,
         lambda x, y: mp.mpf(0),
         "null test: both sides must vanish"),
        ("harmonic  e^x cos y",
         lambda x, y: mp.exp(x) * mp.cos(y),
         lambda x, y: mp.mpf(0),
         "null test on a transcendental harmonic function"),
        ("x^2 + y^2  (constant Laplacian 4)",
         lambda x, y: x ** 2 + y ** 2,
         lambda x, y: mp.mpf(4),
         "flux is 4 times the enclosed area"),
        ("x^4 + y^3 x + sin(x) e^y",
         lambda x, y: x ** 4 + y ** 3 * x + mp.sin(x) * mp.exp(y),
         lambda x, y: 12 * x ** 2 + 6 * y * x - mp.sin(x) * mp.exp(y) + mp.sin(x) * mp.exp(y),
         "generic, no symmetry"),
        ("cos(2x) cosh(y) + x y^3",
         lambda x, y: mp.cos(2 * x) * mp.cosh(y) + x * y ** 3,
         lambda x, y: -4 * mp.cos(2 * x) * mp.cosh(y) + mp.cos(2 * x) * mp.cosh(y) + 6 * x * y,
         "generic, mixed"),
    ]


def check_laplacian_formula(name, u, lap, pts):
    """The stated Laplacian really is u_xx + u_yy, computed independently."""
    worst = mp.mpf(0)
    for x, y in pts:
        direct = mp.diff(lambda t: u(t, y), x, 2) + mp.diff(lambda t: u(x, t), y, 2)
        worst = max(worst, abs(direct - lap(x, y)))
    assert worst < mp.mpf(10) ** (-10), (
        f"{name}: the closed-form Laplacian disagrees with u_xx + u_yy by {mp.nstr(worst, 6)}")
    return worst


def polar(u, cx, cy):
    """u in polar coordinates about (cx, cy)."""
    return lambda r, th: u(cx + r * mp.cos(th), cy + r * mp.sin(th))


def check_polar_laplacian(name, u, lap, cx, cy, samples):
    """Point 1: the polar form of the Laplacian."""
    g = polar(u, cx, cy)
    worst = mp.mpf(0)
    for r, th in samples:
        d_rr = mp.diff(lambda s: g(s, th), r, 2)
        d_r = mp.diff(lambda s: g(s, th), r, 1)
        d_thth = mp.diff(lambda t: g(r, t), th, 2)
        lhs = d_rr + d_r / r + d_thth / r ** 2
        rhs = lap(cx + r * mp.cos(th), cy + r * mp.sin(th))
        worst = max(worst, abs(lhs - rhs))
    assert worst < mp.mpf(10) ** (-10), (
        f"{name}: the polar Laplacian is off by {mp.nstr(worst, 6)}")
    return worst


def check_angular_second_vanishes(name, u, cx, cy, radii):
    """The intermediate identity: the angular second derivative integrates to zero."""
    g = polar(u, cx, cy)
    worst = mp.mpf(0)
    for r in radii:
        val = mp.quad(lambda th: mp.diff(lambda t: g(r, t), th, 2), [0, 2 * mp.pi])
        worst = max(worst, abs(val))
    assert worst < mp.mpf(10) ** (-9), (
        f"{name}: the angular second derivative integrates to {mp.nstr(worst, 6)}, not 0")
    return worst


def flux(u, cx, cy, r):
    """Phi(r) = r * int_0^{2pi} Du[e^{i theta}] d theta, the radial differential's integral."""
    g = polar(u, cx, cy)
    return r * mp.quad(lambda th: mp.diff(lambda s: g(s, th), r, 1), [0, 2 * mp.pi])


def check_green(name, u, lap, cx, cy, eps, R):
    """Point 2: Green's identity on the annulus eps <= |z - c| <= R."""
    g_lap = polar(lap, cx, cy)
    lhs = mp.quad(lambda s: s * mp.quad(lambda th: g_lap(s, th), [0, 2 * mp.pi]), [eps, R])
    rhs = flux(u, cx, cy, R) - flux(u, cx, cy, eps)
    err = abs(lhs - rhs)
    scale = max(mp.mpf(1), abs(lhs))
    assert err < mp.mpf(10) ** (-8) * scale, (
        f"{name}: Green's identity is off by {mp.nstr(err, 6)}: "
        f"lhs {mp.nstr(lhs, 14)} vs rhs {mp.nstr(rhs, 14)}")
    return lhs, rhs, err


def circle_average(u, cx, cy, r):
    """The mean of u over the circle of radius r about (cx, cy)."""
    return mp.quad(lambda th: polar(u, cx, cy)(r, th), [0, 2 * mp.pi]) / (2 * mp.pi)


def check_green_log(name, u, lap, cx, cy, eps, R):
    """Green's identity tested against log r, which is the shape the Riesz identity consumes."""
    g_lap = polar(lap, cx, cy)
    lhs = mp.quad(lambda s: mp.log(s) * (s * mp.quad(lambda th: g_lap(s, th), [0, 2 * mp.pi])),
                  [eps, R])
    rhs = (mp.log(R) * flux(u, cx, cy, R) - mp.log(eps) * flux(u, cx, cy, eps)
           - 2 * mp.pi * (circle_average(u, cx, cy, R) - circle_average(u, cx, cy, eps)))
    err = abs(lhs - rhs)
    scale = max(mp.mpf(1), abs(lhs))
    assert err < mp.mpf(10) ** (-8) * scale, (
        f"{name}: the log-tested identity is off by {mp.nstr(err, 6)}: "
        f"lhs {mp.nstr(lhs, 14)} vs rhs {mp.nstr(rhs, 14)}")
    return lhs, rhs, err


def check_flux_is_circle_average_deriv(name, u, cx, cy, radii):
    """The flux is 2 pi r times the radial derivative of the circle average."""
    worst = mp.mpf(0)
    for r in radii:
        avg = lambda s: mp.quad(lambda th: polar(u, cx, cy)(s, th), [0, 2 * mp.pi]) / (2 * mp.pi)
        lhs = flux(u, cx, cy, r)
        rhs = 2 * mp.pi * r * mp.diff(avg, r)
        worst = max(worst, abs(lhs - rhs))
    assert worst < mp.mpf(10) ** (-8), (
        f"{name}: the flux is not 2 pi r times the circle average's derivative "
        f"(off by {mp.nstr(worst, 6)})")
    return worst


def main():
    cx, cy = mp.mpf(1) / 3, -mp.mpf(1) / 5   # an off-lattice center, so no symmetry helps
    samples = [(mp.mpf(a) / 10, mp.mpf(b) * mp.pi / 7)
               for a in (3, 9, 17) for b in (0, 1, 3, 5)]
    radii = [mp.mpf(1) / 4, mp.mpf(3) / 4, mp.mpf(3) / 2]
    eps, R = mp.mpf(1) / 5, mp.mpf(3) / 2

    print(f"center ({mp.nstr(cx, 6)}, {mp.nstr(cy, 6)}), annulus {mp.nstr(eps, 4)} "
          f"to {mp.nstr(R, 4)}")
    nonzero = 0
    for name, u, lap, note in make_cases():
        pts = [(cx + r * mp.cos(th), cy + r * mp.sin(th)) for r, th in samples[:6]]
        check_laplacian_formula(name, u, lap, pts)
        wp = check_polar_laplacian(name, u, lap, cx, cy, samples)
        wa = check_angular_second_vanishes(name, u, cx, cy, radii)
        lhs, rhs, we = check_green(name, u, lap, cx, cy, eps, R)
        llhs, lrhs, wl = check_green_log(name, u, lap, cx, cy, eps, R)
        wf = check_flux_is_circle_average_deriv(name, u, cx, cy, radii)
        if abs(lhs) > mp.mpf(10) ** (-8):
            nonzero += 1
        print(f"  {name}  [{note}]")
        print(f"    polar Laplacian ok to {mp.nstr(wp, 4)}; "
              f"angular second derivative integrates to {mp.nstr(wa, 4)}")
        print(f"    Green: {mp.nstr(lhs, 14)} = {mp.nstr(rhs, 14)}  "
              f"(error {mp.nstr(we, 4)}); flux = 2 pi r d/dr(average) to {mp.nstr(wf, 4)}")
        print(f"    against log r: {mp.nstr(llhs, 14)} = {mp.nstr(lrhs, 14)}  "
              f"(error {mp.nstr(wl, 4)})")

    assert nonzero >= 2, (
        "at least two cases must have a nonvanishing Green integral, or the identity is only "
        "being checked where both sides are zero")

    # The constant-Laplacian case has a closed form: 4 times the enclosed area.
    area = mp.pi * (R ** 2 - eps ** 2)
    lhs, _, _ = check_green("x^2+y^2", lambda x, y: x ** 2 + y ** 2,
                            lambda x, y: mp.mpf(4), cx, cy, eps, R)
    assert abs(lhs - 4 * area) < mp.mpf(10) ** (-10), (
        f"constant-Laplacian case: {mp.nstr(lhs, 14)} should be 4 * area = "
        f"{mp.nstr(4 * area, 14)}")
    print(f"  closed form: the constant-Laplacian case gives {mp.nstr(lhs, 14)}, "
          f"which is 4 times the annulus area {mp.nstr(area, 14)}")

    print(f"{nonzero} of 5 cases have a nonvanishing Green integral")
    print("PASS check_green_annulus")


if __name__ == "__main__":
    main()
