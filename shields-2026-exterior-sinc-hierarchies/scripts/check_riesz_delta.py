"""Independent check of the Riesz delta and the polar change of variables it is stated through.

`ExtSinc.AnnulusPolar` closes the distributional half of `cor:exterior-potential`: for a `C^2` test
function `phi` vanishing outside a disk about `a`,

    lim_{eps -> 0}  int_{eps < |z-a| < R} log|z-a| * Laplacian phi(z) dA(z)  =  2 pi phi(a).

Two things are checked, and they fail in different ways if the constant is wrong:

1. **The polar change of variables** `ExtSinc.integral_annulus_polar`,

       int_{eps < |z-a| < R} g dA = int_eps^R s ( int_0^{2pi} g(a + s e^{i theta}) d theta ) ds,

   which carries the Jacobian `s` and the shift from the chart's angular range `(-pi, pi)` to the
   circle average's `(0, 2pi)`.  A missing Jacobian or a half-turn would show here.  It is checked
   against a direct two-dimensional quadrature over the annulus, on functions with no radial or
   angular symmetry to hide behind.

2. **The delta itself**, as `eps` shrinks.  The constant `2 pi` is the whole content, so the test
   is a ratio: the annulus integral divided by `phi(a)` must approach `2 pi = 6.283...` and not,
   say, `pi` or `4 pi`.  The convergence is also confirmed to be *fast* -- the error is
   `O(eps^2 |log eps|)` for a smooth `phi`, because the two terms the identity drops each carry
   `eps^2` -- so the rate is asserted rather than a fixed tolerance, which a wrong constant or a
   wrong kernel power would both break.

The test functions are genuine bumps: `exp(-1/(1-t^2))`-type, smooth and compactly supported, so
the vanishing of the outer boundary terms is real rather than arranged.  One is centered at the
pole and one is offset from it, so the check does not only see the radially symmetric case.
"""

import mpmath as mp

mp.mp.dps = 20

A = mp.mpc(mp.mpf(1) / 3, -mp.mpf(1) / 5)   # the pole, off-lattice
RAD = mp.mpf(1)                              # support radius of the bumps
ROUT = mp.mpf(3) / 2                         # outer radius, past the support


def bump(cx, cy, scale):
    """A smooth compactly supported bump: exp(-1/(1-u)) for u = ((x-cx)^2+(y-cy)^2)/scale^2."""

    def u(x, y):
        return ((x - cx) ** 2 + (y - cy) ** 2) / scale ** 2

    def f(x, y):
        v = u(x, y)
        if v >= 1:
            return mp.mpf(0)
        return mp.exp(-1 / (1 - v))

    return f


def laplacian(f, x, y):
    """u_xx + u_yy, numerically."""
    return mp.diff(lambda t: f(t, y), x, 2) + mp.diff(lambda t: f(x, t), y, 2)


def to_xy(z):
    return z.real, z.imag


def check_change_of_variables(name, g, eps, R):
    """Point 1: the polar identity against a Cartesian quadrature with exact radial limits.

    The annulus boundary is a circle, so an indicator-based Cartesian quadrature converges badly;
    instead the `y`-range is solved for at each `x`, which leaves a smooth integrand on exact
    intervals.  The outer integral is split at |x - ax| = eps and R, where those limits have a
    square-root kink."""
    ax, ay = to_xy(A)

    def integrand_polar(s, th):
        return s * g(ax + s * mp.cos(th), ay + s * mp.sin(th))

    polar = mp.quad(lambda s: mp.quad(lambda th: integrand_polar(s, th), [0, 2 * mp.pi]),
                    [eps, R])

    def cart_inner(x):
        dx = x - ax
        if abs(dx) >= R:
            return mp.mpf(0)
        Y = mp.sqrt(R ** 2 - dx ** 2)
        if abs(dx) >= eps:
            return mp.quad(lambda y: g(x, y), [ay - Y, ay + Y])
        y0 = mp.sqrt(eps ** 2 - dx ** 2)
        return (mp.quad(lambda y: g(x, y), [ay - Y, ay - y0])
                + mp.quad(lambda y: g(x, y), [ay + y0, ay + Y]))

    cart = mp.quad(cart_inner, [ax - R, ax - eps, ax, ax + eps, ax + R])

    err = abs(polar - cart)
    scale = max(mp.mpf(1), abs(polar))
    assert err < mp.mpf(10) ** (-8) * scale, (
        f"{name}: the polar form {mp.nstr(polar, 12)} disagrees with the Cartesian quadrature "
        f"{mp.nstr(cart, 12)} by {mp.nstr(err, 6)}")
    return polar, cart, err


def annulus_log_integral(phi, eps, R):
    """int_{eps<|z-a|<R} log|z-a| Laplacian phi dA, in polar form."""
    ax, ay = to_xy(A)

    def inner(s):
        return s * mp.log(s) * mp.quad(
            lambda th: laplacian(phi, ax + s * mp.cos(th), ay + s * mp.sin(th)),
            [0, 2 * mp.pi])

    return mp.quad(inner, [eps, R])


def check_delta(name, phi, epsilons):
    """Point 2: the annulus integral tends to `2 pi phi(a)`, at the predicted rate.

    The identity drops two terms as `eps` shrinks: `-log(eps) Phi(eps)` and `2 pi (M(eps) - phi(a))`.
    For a smooth `phi` both are `O(eps^2)` up to the logarithm -- `Phi(eps) ~ pi eps^2 Laplacian
    phi(a)` and `M(eps) - phi(a) ~ (eps^2/4) Laplacian phi(a)` -- so the residual is
    `O(eps^2 |log eps|)` and *not* smaller.  Asserting that rate is a sharper test than a fixed
    tolerance: a wrong constant would leave an error that does not shrink at all, and a wrong
    kernel power would leave a different rate."""
    pa = phi(*to_xy(A))
    target = 2 * mp.pi * pa
    assert abs(pa) > mp.mpf(10) ** (-6), (
        f"{name}: phi(a) must be nonzero, or the constant is untested")
    rows = []
    for eps in epsilons:
        val = annulus_log_integral(phi, eps, ROUT)
        err = abs(val - target)
        rows.append((eps, val, err, err / (eps ** 2 * abs(mp.log(eps)))))
    # The ratio identifies the constant, and cannot be confused with a neighboring multiple of pi.
    ratio = rows[-1][1] / pa
    assert abs(ratio - 2 * mp.pi) < mp.mpf(1) / 20, (
        f"{name}: integral/phi(a) = {mp.nstr(ratio, 12)}, expected 2 pi = "
        f"{mp.nstr(2 * mp.pi, 12)}")
    for bad, label in [(mp.pi, "pi"), (4 * mp.pi, "4 pi"), (mp.pi / 2, "pi/2")]:
        assert abs(ratio - bad) > mp.mpf(1), (
            f"{name}: the constant came out indistinguishable from {label}")
    # The normalized residual is bounded and roughly constant: the rate is eps^2 |log eps|.
    norms = [r[3] for r in rows]
    lo, hi = min(norms), max(norms)
    assert hi < 2 * lo, (
        f"{name}: the residual does not scale like eps^2 |log eps| "
        f"(normalized values range over {mp.nstr(lo, 6)} to {mp.nstr(hi, 6)})")
    # And it really is shrinking, by about the factor that rate predicts when eps halves.
    for (e1, _, err1, _), (e2, _, err2, _) in zip(rows, rows[1:]):
        assert 2 < err1 / err2 < 6, (
            f"{name}: halving eps from {mp.nstr(e1, 6)} cut the error by "
            f"{mp.nstr(err1 / err2, 6)}, not the ~3.4 the rate predicts")
    return target, ratio, rows


def main():
    ax, ay = to_xy(A)
    print(f"pole a = ({mp.nstr(ax, 8)}, {mp.nstr(ay, 8)}), outer radius {mp.nstr(ROUT, 4)}")

    centred = bump(ax, ay, RAD)
    offset = bump(ax + mp.mpf(1) / 4, ay - mp.mpf(1) / 6, RAD)

    # Point 1, on functions with no symmetry about the pole.
    for name, g in [("x y + cos x", lambda x, y: x * y + mp.cos(x)),
                    ("offset bump", offset)]:
        polar, cart, err = check_change_of_variables(name, g, mp.mpf(1) / 4, mp.mpf(1))
        print(f"  change of variables [{name}]: polar {mp.nstr(polar, 12)} = "
              f"Cartesian {mp.nstr(cart, 12)} (error {mp.nstr(err, 4)})")

    # Point 2, the delta.
    epsilons = [mp.mpf(1) / 8, mp.mpf(1) / 16, mp.mpf(1) / 32, mp.mpf(1) / 64]
    for name, phi in [("bump centered at the pole", centered),
                      ("bump offset from the pole", offset)]:
        target, ratio, rows = check_delta(name, phi, epsilons)
        print(f"  delta [{name}]: phi(a) = {mp.nstr(phi(ax, ay), 10)}, "
              f"target 2 pi phi(a) = {mp.nstr(target, 12)}")
        for eps, val, err, nerr in rows:
            print(f"    eps = {mp.nstr(eps, 6):>10}: integral {mp.nstr(val, 12):>16}  "
                  f"error {mp.nstr(err, 4):>10}  error/(eps^2|log eps|) {mp.nstr(nerr, 6)}")
        print(f"    integral / phi(a) = {mp.nstr(ratio, 12)}, and 2 pi = "
              f"{mp.nstr(2 * mp.pi, 12)}")

    print("PASS check_riesz_delta")


if __name__ == "__main__":
    main()
