"""Paper sections 8 and 11.  A bridge between the contour moment formula of
Theorem 1(ii) and the closed-form neutral measure of Cor 41.

Theorem 1(ii) states, with Gamma_r enclosing the k = 2r-1 smallest-modulus zeros
of h = 1-f counted with multiplicity and no others,

    int p^ell dmu_{f,r}(p) = (1/2 pi i) oint_{Gamma_r} dt / (t h(t)^ell).

Cor 41 states, for the neutral symbol f(t) = cos(2 sqrt t), that
mu_{f,r}([p,1/2]) = (2/pi) arctan(y(p)/varpi_r) with y(p) = arccosh(1/sqrt(2p)).
In the coordinate y that tail is the CDF of a half-Cauchy with scale varpi_r, so

    int p^ell dmu_{f,r} = (2 varpi_r/pi) int_0^inf (2 cosh^2 y)^{-ell}
                                          / (varpi_r^2 + y^2) dy.

Neither route is a rearrangement of the other: the first is a residue count over
the zeros of h, the second is a change of variable in the explicit tail.  They are
asserted equal here for r = 1,2,3 and ell = 1,2,3.

The neutral h vanishes at t = 0 (simply) and at t = pi^2 j^2, j >= 1 (doubly), so
the k smallest-modulus zeros are t = 0 together with pi^2 j^2 for j < r, and
Gamma_r is taken as |t| = R_r with pi^2 (r-1)^2 < R_r < pi^2 r^2.  The rank-one
value is also checked against the exact scalar moment m_ell = [t^ell] (t/h)^ell of
Theorem 37, a third route that uses no contour and no measure.
"""

import mpmath as mp

mp.mp.dps = 30


def h(t):
    """h = 1 - f for the neutral symbol f(t) = cos(2 sqrt t), entire in t."""
    return 1 - mp.cos(2 * mp.sqrt(t))


def contour_moment(r, ell):
    """(1/2 pi i) oint_{|t|=R} dt/(t h^ell), R separating rank k from k+1."""
    lo = mp.pi**2 * (r - 1) ** 2
    hi = mp.pi**2 * r**2
    R = mp.mpf(1) if r == 1 else (lo + hi) / 2
    # t = R e^{i theta}: the 1/t and dt Jacobian cancel.
    return mp.quad(lambda th: 1 / h(R * mp.expj(th)) ** ell,
                   [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]) / (2 * mp.pi)


def measure_moment(r, ell):
    """int p^ell dmu_{f,r} from the closed-form tail of Cor 41."""
    w = (2 * r - 1) * mp.pi / 2  # varpi_r
    return (2 * w / mp.pi) * mp.quad(
        lambda y: (2 * mp.cosh(y) ** 2) ** (-ell) / (w**2 + y**2), [0, mp.inf])


def scalar_moment(ell):
    """m_ell = [t^ell] (t/h(t))^ell, the rank-one formula of Theorem 37."""
    return mp.taylor(lambda t: (t / h(t)) ** ell, 0, ell,
                     method="quad", radius=mp.mpf("0.25"))[ell]


if __name__ == "__main__":
    # The tail of Cor 41 is a probability measure: half-Cauchy mass one.
    for r in (1, 2, 3):
        w = (2 * r - 1) * mp.pi / 2
        mass = (2 * w / mp.pi) * mp.quad(lambda y: 1 / (w**2 + y**2), [0, mp.inf])
        assert abs(mass - 1) < mp.mpf("1e-22"), (r, mass)

    print(" r ell   contour              measure              diff")
    for r in (1, 2, 3):
        for ell in (1, 2, 3):
            c = contour_moment(r, ell)
            m = measure_moment(r, ell)
            assert abs(mp.im(c)) < mp.mpf("1e-20"), (r, ell, c)
            c = mp.re(c)
            assert abs(c - m) < mp.mpf("1e-18"), (r, ell, c, m)
            print(" %d  %d   %s  %s  %s"
                  % (r, ell, mp.nstr(c, 18), mp.nstr(m, 18),
                     mp.nstr(abs(c - m), 3)))

    # Rank one, third route: the exact scalar moment formula.  Also the closed
    # values the two routes must land on at ell = 1.
    for ell in (1, 2, 3):
        s = scalar_moment(ell)
        assert abs(s - measure_moment(1, ell)) < mp.mpf("1e-18"), (ell, s)
        print("rank 1, ell=%d: [t^ell](t/h)^ell = %s" % (ell, mp.nstr(s, 18)))

    assert abs(measure_moment(1, 1) - mp.mpf(1) / 6) < mp.mpf("1e-20")
    assert abs(measure_moment(2, 1) - (mp.mpf(1) / 6 - 1 / mp.pi**2)) < mp.mpf("1e-18")
    print("closed values: m_1^(1) = 1/6, m_1^(2) = 1/6 - 1/pi^2 = %s"
          % mp.nstr(mp.mpf(1) / 6 - 1 / mp.pi**2, 18))

    print("ALL PASS")
