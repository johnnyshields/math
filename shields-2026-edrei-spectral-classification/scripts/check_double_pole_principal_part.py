"""The order-two Laurent decomposition, and which coefficient survives a deformation.

`Shields.eq_principalPart_two` splits `F(z)/(z-zeta)^2` for `F` holomorphic near `zeta` as

    F(zeta)/(z-zeta)^2  +  F'(zeta)/(z-zeta)  +  G(z),    G = dslope (dslope F zeta) zeta,

so the second-order coefficient is `d = F(zeta)` and the **residue** is `b = F'(zeta)`.
`Shields.circleIntegral_deform_double_poles` then says only `b` survives a contour deformation.
Four things are checked:

1.  The decomposition is an identity: the three-term right side reproduces `F(z)/(z-zeta)^2` to
    round-off at points away from `zeta`.

2.  `G` is genuinely regular at `zeta` — it extends continuously, with `G(zeta) = F''(zeta)/2`.
    Checked as a limit, since that value is exactly what the iterated `dslope` supplies and a
    decomposition with a still-singular remainder would be useless.

3.  `b = F'(zeta)` is the residue: `(1/2 pi i) * contour integral = F'(zeta)`.  And the
    second-order part contributes **nothing** to any circle about `zeta`, which is
    `circleIntegral_sub_sq_inv` and the reason `d` is absent from the deformation formula.

4.  The deformation formula itself: for a function with double poles at several points between two
    radii, the difference of the two circle integrals is `2 pi i` times the sum of the residues
    `b_i` alone, with the `d_i` playing no part.  Checked with `d_i` deliberately large, so a
    formula that leaked them would fail loudly.

The test function is `F(z) = 2 + 3(z - zeta) + 5(z - zeta)^2 + 7(z - zeta)^3` at `zeta = 0.4 + 0.3i`,
so `d = F(zeta) = 2` and `b = F'(zeta) = 3` are known exactly and the checks are against those
rather than against a second numerical route.
"""

import mpmath as mp

mp.mp.dps = 50

ZETA = mp.mpc("0.4", "0.3")
C0, C1, C2, C3 = mp.mpf(2), mp.mpf(3), mp.mpf(5), mp.mpf(7)  # Taylor coefficients about ZETA


def F(z):
    w = z - ZETA
    return C0 + C1 * w + C2 * w**2 + C3 * w**3


def dF(z):
    w = z - ZETA
    return C1 + 2 * C2 * w + 3 * C3 * w**2


def d2F(z):
    w = z - ZETA
    return 2 * C2 + 6 * C3 * w


def G(z):
    """dslope(dslope F zeta) zeta, evaluated off zeta by its defining quotient."""
    w = z - ZETA
    return (F(z) - C0 - C1 * w) / w**2


def contour_integral(f, center, radius):
    """(1/2 pi i) * closed contour integral of f about `center`.

    `mp.quad` over the parametrized circle at 50 digits, so the value is limited by the
    integrand rather than by the quadrature; the trapezoid rule in float64 is not accurate
    enough for item 2's limit, where the quotient cancels four digits at every refinement.
    """
    def integrand(t):
        z = center + radius * mp.expjpi(2 * t)
        dz = 2 * mp.pi * mp.j * radius * mp.expjpi(2 * t)
        return f(z) * dz
    return mp.quad(integrand, [0, mp.mpf(1) / 4, mp.mpf(1) / 2, mp.mpf(3) / 4, 1]) / (2 * mp.pi * mp.j)


def main():
    print(__doc__)

    # ---------------------------------------------------------------- 1
    print("1. The decomposition is an identity.")
    worst = mp.mpf(0)
    for z in [mp.mpc(1, 0), mp.mpc("-0.7", "1.1"), mp.mpc("0.41", "0.31"),
              mp.mpc("2.5", "-1.5"), mp.mpc(0, 2)]:
        lhs = F(z) / (z - ZETA) ** 2
        rhs = C0 / (z - ZETA) ** 2 + C1 / (z - ZETA) + G(z)
        err = abs(lhs - rhs)
        worst = max(worst, err)
        print(f"   z = {mp.nstr(z, 6)}:  |lhs - rhs| = {mp.nstr(err, 4)}")
    assert worst < mp.mpf(10) ** -40, f"decomposition failed, worst error {worst}"
    print(f"   worst error {mp.nstr(worst, 4)}")

    # ---------------------------------------------------------------- 2
    print()
    print("2. G is regular at zeta, with G(zeta) = F''(zeta)/2.")
    predicted = d2F(ZETA) / 2
    prev = None
    for k in (2, 4, 6, 8):
        eps = mp.mpf(10) ** (-k)
        vals = [G(ZETA + eps * mp.expjpi(mp.mpf(2 * j) / 16)) for j in range(16)]
        spread = max(abs(v - predicted) for v in vals)
        print(f"   |z-zeta| = 1e-{k}:  max|G - F''(zeta)/2| = {mp.nstr(spread, 4)}")
        if prev is not None:
            # G(z) = C2 + C3 (z - zeta) exactly, so the spread is O(eps): each two decades
            # of eps must buy two decades of accuracy.  At 50 digits the quotient's
            # cancellation is nowhere near binding; in float64 it dominates by 1e-6.
            ratio = prev / spread
            assert ratio > 50, f"spread not falling like eps: ratio {mp.nstr(ratio, 4)}"
        prev = spread
    assert spread < mp.mpf(10) ** -6, f"G does not extend to {predicted}, spread {spread}"
    assert abs(predicted - C2) < mp.mpf(10) ** -40, "F''(zeta)/2 is the quadratic coefficient"
    print(f"   G(zeta) = {mp.nstr(predicted, 8)} = C2, so the remainder is genuinely regular")

    # ---------------------------------------------------------------- 3
    print()
    print("3. b = F'(zeta) is the residue, and the second-order part contributes nothing.")
    full = contour_integral(lambda z: F(z) / (z - ZETA) ** 2, ZETA, mp.mpf("0.5"))
    print(f"   (1/2 pi i) * integral of F/(z-zeta)^2  = {mp.nstr(full, 12)}   against F'(zeta) = {C1}")
    assert abs(full - C1) < mp.mpf(10) ** -20, f"residue is {full}, expected {C1}"
    sq = contour_integral(lambda z: 1 / (z - ZETA) ** 2, ZETA, mp.mpf("0.5"))
    print(f"   (1/2 pi i) * integral of 1/(z-zeta)^2 = {mp.nstr(sq, 4)}   (circleIntegral_sub_sq_inv)")
    assert abs(sq) < mp.mpf(10) ** -20, f"second-order part must integrate to zero, got {sq}"
    # off-center too: the vanishing is not an artifact of centering on the pole
    sq2 = contour_integral(lambda z: 1 / (z - ZETA) ** 2, mp.mpc(0), mp.mpf(2))
    print(f"   the same on a circle about the origin        = {mp.nstr(sq2, 4)}")
    assert abs(sq2) < mp.mpf(10) ** -20, f"off-center integral must vanish, got {sq2}"

    # ---------------------------------------------------------------- 4
    print()
    print("4. The deformation formula: only the residues appear.")
    poles = [mp.mpc("0.4", "0.3"), mp.mpc("-0.6", "0.5"), mp.mpc("0.2", "-0.8")]
    #        |a| = 0.5 exactly,      0.781...,               0.825...
    b = [mp.mpf(3), mp.mpc("-1.5", "0.5"), mp.mpf("2.25")]          # residues
    d = [mp.mpf(500), mp.mpc(0, -700), mp.mpf(900)]                 # second-order, large

    def h(z):
        return mp.sin(z) + mp.mpf("0.3") * z**2         # entire regular part

    def g(z):
        out = h(z)
        for a_i, b_i, d_i in zip(poles, b, d):
            out = out + b_i / (z - a_i) + d_i / (z - a_i) ** 2
        return out

    # The inner radius is 0.25, not 0.5: |0.4 + 0.3i| is exactly 0.5, so at that radius the
    # first pole would sit ON the contour rather than outside it.  The assertion below caught it.
    R_IN, R_OUT = mp.mpf("0.25"), mp.mpf(3)
    for a_i in poles:
        assert R_IN < abs(a_i) < R_OUT, f"pole {mp.nstr(a_i, 6)} must lie between the radii"
    outer = contour_integral(g, mp.mpc(0), R_OUT) * (2 * mp.pi * mp.j)
    inner = contour_integral(g, mp.mpc(0), R_IN) * (2 * mp.pi * mp.j)
    predicted_diff = 2 * mp.pi * mp.j * sum(b)
    print(f"   outer - inner = {mp.nstr(outer - inner, 12)}")
    print(f"   2 pi i * sum(b) = {mp.nstr(predicted_diff, 12)}")
    err = abs((outer - inner) - predicted_diff)
    print(f"   |difference| = {mp.nstr(err, 4)}   with sum|d| = {mp.nstr(sum(abs(x) for x in d), 6)} present")
    assert err < mp.mpf(10) ** -15, f"deformation formula off by {err}"
    # The d_i are load-bearing in the test: a formula that leaked them would be off by a lot.
    leak = abs(2 * mp.pi * mp.j * sum(d))
    print(f"   a formula leaking the d_i would be off by {mp.nstr(leak, 6)}, so this is not vacuous")
    assert leak > mp.mpf(10) ** 3 * err, "second-order parts too small to be meaningful"

    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
