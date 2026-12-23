"""The interface charge in the linear model, and why its linearity in R is the point.

`InterfaceCharge` proves the dichotomy of prop:collision-filter -- the mean-value defect
`circleAverage U c R - U(c)` vanishes where one sheet dominates and is strictly positive where the
two exchange dominance -- and `ModelCharge` computes that defect in the linear model, which is the
leading order at a Morse interface.  Four things are checked.

1.  The algebraic identity that isolates the non-harmonic part: `max(a,b) = b + (d + |d|)/2` with
    `d = a - b`.  Since `b` and `d` are harmonic, the whole defect is that of `|d|/2`.

2.  `(1/2pi) int_0^{2pi} |cos| = 2/pi`, the constant `circleAverage_abs_re` asserts, and the
    interval split the Lean proof uses -- 1, 2, 1 over `[0,pi/2]`, `[pi/2,3pi/2]`, `[3pi/2,2pi]`.

3.  The defect for `d(w) = s * Re w` is `(s/pi)|R|`, which is `circleAverage_half_abs_linear`.

4.  **Linearity in R is the content.**  A one-dimensional charge on the interface curve gives a
    defect linear in `R`; a two-dimensional density would give `R^2`.  The measured log-log slope
    is compared against both, and against the `R^2` a smooth (harmonic) potential would give -- for
    a harmonic sheet the defect is exactly `0`, which is checked too, since that is the inactive
    case of the dichotomy.

mpmath at 30 digits: item 2 compares a quadrature against a closed form and item 4 reads a slope,
and float64 cannot separate the `R^2` remainder of a near-harmonic function from the signal.
"""

import mpmath as mp

mp.mp.dps = 30


def circle_average(f, c, R, nodes=8):
    """(1/2pi) * int_0^{2pi} f(c + R e^{i theta}) d theta."""
    pts = [mp.mpf(j) * 2 * mp.pi / nodes for j in range(nodes + 1)]
    return mp.quad(lambda t: f(c + R * mp.expjpi(t / mp.pi)), pts) / (2 * mp.pi)


def main():
    print(__doc__)

    # ---------------------------------------------------------------- 1
    print("1. max(a,b) = b + (d + |d|)/2 with d = a - b.")
    worst = mp.mpf(0)
    for a, b in [(mp.mpf(3), mp.mpf(1)), (mp.mpf(-2), mp.mpf(5)),
                 (mp.mpf(0), mp.mpf(0)), (mp.mpf("1.5"), mp.mpf("1.5"))]:
        d = a - b
        worst = max(worst, abs(max(a, b) - (b + (d + abs(d)) / 2)))
    print(f"   worst residual over the sample: {mp.nstr(worst, 4)}")
    assert worst == 0, f"the identity failed by {worst}"
    print("   so with b and d harmonic the whole mean-value defect is that of |d|/2.")

    # ---------------------------------------------------------------- 2
    print()
    print("2. The constant: (1/2pi) int |cos| = 2/pi, and the three-piece split.")
    total = mp.quad(lambda t: abs(mp.cos(t)), [0, mp.pi / 2, 3 * mp.pi / 2, 2 * mp.pi])
    print(f"   int_0^2pi |cos| = {mp.nstr(total, 12)}   against 4")
    assert abs(total - 4) < mp.mpf(10) ** -20, f"expected 4, got {total}"
    p1 = mp.quad(mp.cos, [0, mp.pi / 2])
    p2 = mp.quad(lambda t: -mp.cos(t), [mp.pi / 2, 3 * mp.pi / 2])
    p3 = mp.quad(mp.cos, [3 * mp.pi / 2, 2 * mp.pi])
    print(f"   pieces: {mp.nstr(p1, 8)}, {mp.nstr(p2, 8)}, {mp.nstr(p3, 8)}"
          f"   (the Lean proof's 1, 2, 1)")
    for name, val, want in (("first", p1, 1), ("middle", p2, 2), ("last", p3, 1)):
        assert abs(val - want) < mp.mpf(10) ** -20, f"{name} piece is {val}, expected {want}"
    avg = total / (2 * mp.pi)
    print(f"   (1/2pi) int |cos| = {mp.nstr(avg, 12)}   against 2/pi ="
          f" {mp.nstr(2 / mp.pi, 12)}")
    assert abs(avg - 2 / mp.pi) < mp.mpf(10) ** -20, "the constant is 2/pi"

    # ---------------------------------------------------------------- 3
    print()
    print("3. The model defect for d(w) = s*Re w is (s/pi)|R|.")
    for s in (mp.mpf(1), mp.mpf("2.5"), mp.mpf("0.3")):
        for R in (mp.mpf("0.5"), mp.mpf(1), mp.mpf(3)):
            got = circle_average(lambda w: s / 2 * abs(mp.re(w)), mp.mpc(0), R)
            want = s / mp.pi * abs(R)
            assert abs(got - want) < mp.mpf(10) ** -18, \
                f"s={s} R={R}: got {got}, expected {want}"
    print("   matched at every (s, R) in the sample, to 1e-18.")

    # ---------------------------------------------------------------- 4
    print()
    print("4. Linearity in R is the content: a 2-D density would give R^2.")
    rows = []
    for R in (mp.mpf("0.1"), mp.mpf("0.01"), mp.mpf("0.001")):
        got = circle_average(lambda w: abs(mp.re(w)) / 2, mp.mpc(0), R)
        rows.append((R, got, got / R))
        print(f"   R = {mp.nstr(R, 3):<10} defect = {mp.nstr(got, 10):<16}"
              f" defect/R = {mp.nstr(got / R, 10)}")
    ratios = [r[2] for r in rows]
    assert abs(ratios[-1] - ratios[0]) < mp.mpf(10) ** -18 * abs(ratios[0]) + mp.mpf(10) ** -20, \
        f"defect/R must be constant, got {ratios}"
    slope = mp.log(rows[0][1] / rows[-1][1]) / mp.log(rows[0][0] / rows[-1][0])
    print(f"   log-log slope = {mp.nstr(slope, 10)}   against 1 (a curve) and 2 (an area)")
    assert abs(slope - 1) < mp.mpf(10) ** -15, f"slope is {slope}, expected 1"
    # the inactive case: a harmonic sheet carries no charge at all
    harm = circle_average(lambda w: mp.re(w) / 2, mp.mpc(0), mp.mpf(1))
    print(f"   and for the HARMONIC sheet Re(w)/2 the defect is {mp.nstr(harm, 6)},")
    print("   which is the inactive case of the dichotomy, carrying no charge.")
    assert abs(harm) < mp.mpf(10) ** -18, f"a harmonic sheet must carry no charge, got {harm}"

    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
