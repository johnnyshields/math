r"""Paper section 6 (Rational strata) and section 9 (Generic bi-infinite bands) --
tab:phase-strata, thm:principal-pair, eq:sigma-band.

The phase table separates its strata by GLOBAL distinctness of the parameters: a
symbol with any repeated parameter falls in the repeated-parameter row, for which
the band conclusions are not claimed.  This script tests one symbol against that
classification:

    D(z) = (1+z)^2 (1+z/2) (1+z/3) / ((1-z)^2 (1-z/2) (1-z/3)),   k = 3.

It is rational, finite on both sides, and carries a repeated NUMERATOR parameter
and a repeated DENOMINATOR parameter, so it lies outside the generic bi-infinite
simple-factor stratum in every clause at once.  Its moduli are

    x_1 = x_2 = 1 < x_3 = 2 < x_4 = 3,      y_1 = y_2 = 1 < y_3 = 2 < y_4 = 3,

so the two RANK-SELECTED gaps x_3 < x_4 and y_3 < y_4 are open, and both repeated
parameters sit at modulus 1, strictly inside the rank-3 packet {x_1,x_2,x_3},
where they cannot reach the rank-3 boundary.

The question the script settles: does repetition away from the rank boundary
change the rank-3 conclusion?  The witness is run through exactly the checks the
rank-selected hypothesis (W_k) witnesses are run through -- degree of H_p, both
critical points with their second-derivative signs, the endpoint radial ranks by
an exact root count, and eq:sigma-band inside and outside the band.

Everything is exact in the sense that H_p = (1-p)C + pA is a polynomial, so its
level roots are computed from coefficients rather than from a truncation.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import check_stratum_widen as S
from check_stratum_widen import mp, ok, make_rational, run_rational_witness


def bank128_witness():
    """The repeated-parameter rational symbol, at the rank its gaps are open."""
    xs = [1, 1, 2, 3]
    ys = [1, 1, 2, 3]
    k = 3
    sym = make_rational(
        "B128  rational, a = b = 4, k = 3, x_1 = x_2 = 1 and y_1 = y_2 = 1 repeated",
        xs, ys, k)

    # The repetition is real, and it is INTERNAL to the rank-k packet.
    ok(xs[0] == xs[1], "B128: numerator parameter is not repeated")
    ok(ys[0] == ys[1], "B128: denominator parameter is not repeated")
    ok(xs[k - 1] < xs[k], "B128: rank-k zero gap x_3 < x_4 is closed")
    ok(ys[k - 1] < ys[k], "B128: rank-k pole gap y_3 < y_4 is closed")
    ok(max(xs[:k]) == xs[k - 1] and xs[0] < xs[k - 1],
       "B128: the repeated modulus is not strictly inside the rank-k packet")
    ok(len(set(xs)) < len(xs) and len(set(ys)) < len(ys),
       "B128: symbol is simple-factor after all, so it is not off the stratum")

    # a = b = R = 4 is EVEN, so prop:app-L1-rational puts no degree-drop
    # parameter in (0,1); the terminal-collapse case k = R is not in play at
    # k = 3 < 4, and rank k+1 = 4 exists.
    ok(sym.a_finite == 4 and sym.b_finite == 4, "B128: a, b are not both 4")
    R = max(sym.a_finite, sym.b_finite)
    ok(R % 2 == 0, "B128: R is odd, so the drop set can meet (0,1)")
    ok(k < R, "B128: k = %d is not below R = %d, so this is the terminal rank" % (k, R))

    # the full rank-selected battery, gaps (x_3, x_4) and (-y_4, -y_3).
    # run_rational_witness probes the closed form of R at a fixed z = 2, which
    # is this witness's x_3, so R has a pole there; the probe point is moved off
    # the parameter set and the four checks are otherwise unchanged.
    orig = S.check_R_closed_form
    S.check_R_closed_form = lambda sy, pts: orig(
        sy, (mp.mpf("0.25"), mp.mpf("1.75"), mp.mpf(7), mp.mpf("-0.25")))
    try:
        run_rational_witness(sym, k, (mp.mpf(2), mp.mpf(3)),
                             (-mp.mpf(3), -mp.mpf(2)))
    finally:
        S.check_R_closed_form = orig
    return sym


def main():
    print(__doc__)
    bank128_witness()
    print("\nALL PASS -- %d assertions" % S.CHECKS[0])


if __name__ == "__main__":
    main()
