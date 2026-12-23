"""Lemma 9 (`lem:circular-rigidity`, §4) at a zero radius `R = x_nu`.

The lemma asserts that `theta -> |f(R e^{i theta})|` is strictly increasing on
`[0, pi]` for every `R > 0`, with no case distinction at a radius carrying a zero of
`f`, where the value at `theta = 0` is `0`.  That radius is the one the argument has
to survive without a derivative, since `log|f|` is `-infinity` at `theta = 0` there.

Checked on `f(t) = J_0(2 sqrt t)`, whose zeros are `x_nu = (j_{0,nu}/2)^2`, at
`R = x_1, x_2, x_3` and at radii carrying no zero:

  (1) the displayed factor identity `|1 - R e^{i theta}/x|^2
      = (1-R/x)^2 + 2 (R/x)(1 - cos theta)`, at and away from a zero radius;
  (2) the factorwise route the proof uses: every squared factor is STRICTLY
      increasing on `[0, pi]`, for any `R > 0` including `R = x_nu`, so the product is
      too and no case split is needed;
  (3) the consequence -- `|f(R e^{i theta})|` strictly increasing on `[0, pi]` at
      `R = x_nu`, with value `0` at `theta = 0` and nonzero at `theta = pi`;
  (4) the log-derivative route as well: at `R = x_nu` the summand of the vanishing
      factor is `cos(theta/2)/(2 sin(theta/2))`, finite and strictly positive on
      `(0, pi)`, so that route also survives term by term at a zero radius.

`verify_geometry.py` covers the same lemma symbolically at generic `R` including the
`gamma` factor; this script is the zero-radius case, which that route does not reach.
"""

import mpmath as mp

mp.mp.dps = 50


def bessel_zeros(m):
    """First m zeros x_nu of f(t) = J_0(2 sqrt t), i.e. x_nu = (j_{0,nu}/2)^2."""
    return [(mp.besseljzero(0, nu) / 2) ** 2 for nu in range(1, m + 1)]


def log_deriv_term(R, x, theta):
    """The nu-th summand of d/dtheta log|f(R e^{i theta})| as displayed in the paper."""
    return (R / x) * mp.sin(theta) / abs(1 - R * mp.exp(1j * theta) / x) ** 2


def sq_factor(R, x, theta):
    """|1 - R e^{i theta}/x|^2 in the paper's displayed form."""
    return (1 - R / x) ** 2 + 2 * (R / x) * (1 - mp.cos(theta))


def f_mod(R, theta):
    """|f(R e^{i theta})| for f(t) = J_0(2 sqrt t)."""
    return abs(mp.besselj(0, 2 * mp.sqrt(R * mp.exp(1j * theta))))


def main():
    xs = bessel_zeros(40)

    # (1) the displayed squared-factor identity, at and away from a zero radius.
    for R in [xs[0], xs[2], mp.mpf("0.7") * xs[0], mp.mpf(5)]:
        for x in xs[:8]:
            for theta in mp.linspace(0, mp.pi, 9):
                lhs = abs(1 - R * mp.exp(1j * theta) / x) ** 2
                assert abs(lhs - sq_factor(R, x, theta)) < mp.mpf(10) ** -40
    print("(1) |1 - R e^{i theta}/x|^2 = (1-R/x)^2 + 2(R/x)(1-cos theta)   [verified]")

    # (2) factorwise route -- every squared factor is STRICTLY increasing on
    #     [0, pi], for any R > 0 including R = x_nu.  This is what removes the
    #     case distinction at a zero radius: no derivative of log|f| is taken.
    for R in [xs[0], xs[1], xs[4], mp.mpf("0.3"), mp.mpf(50)]:
        for x in xs[:12]:
            vals = [sq_factor(R, x, t) for t in mp.linspace(0, mp.pi, 41)]
            for a, b in zip(vals, vals[1:]):
                assert b > a, (R, x)
            assert vals[-1] > 0
    print("(2) every squared factor strictly increasing on [0,pi], R = x_nu included")

    # (3) consequence -- theta -> |f(R e^{i theta})| is strictly increasing on
    #     [0, pi] at R = x_nu, with value 0 at theta = 0.
    for x in xs[:3]:
        vals = [f_mod(x, t) for t in mp.linspace(0, mp.pi, 61)]
        assert vals[0] < mp.mpf(10) ** -25          # |f(R)| = 0 at a zero radius
        for a, b in zip(vals, vals[1:]):
            assert b > a
        # and theta = pi is not a zero (all zeros of f are positive real)
        assert vals[-1] > 0
        print("    R = x_nu = %-18s |f| runs 0 -> %s on [0,pi], strictly"
              % (mp.nstr(x, 10), mp.nstr(vals[-1], 10)))

    # (4) the log-derivative route also survives term by term: at R = x_nu the
    #     summand of the vanishing factor equals cos(t/2)/(2 sin(t/2)) exactly,
    #     finite and positive on (0,pi), so the series is not the obstruction.
    for x in xs[:5]:
        for theta in mp.linspace(mp.mpf("0.01"), mp.pi - mp.mpf("0.01"), 25):
            got = log_deriv_term(x, x, theta)
            want = mp.cos(theta / 2) / (2 * mp.sin(theta / 2))
            assert abs(got - want) < mp.mpf(10) ** -35
            assert got > 0
    print("(4) at R = x_nu the vanishing factor's summand = cos(t/2)/(2 sin(t/2)) > 0")

    print("PASS: circular rigidity holds at a zero radius, factorwise and term by term.")
    print("\nALL PASS")


if __name__ == "__main__":
    main()
