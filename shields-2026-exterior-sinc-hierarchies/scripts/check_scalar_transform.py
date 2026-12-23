"""Independent check of the scalar transform of `cor:scalar-rigidity`.

For a probability measure `mu` supported in a compact subset of `[0, infinity)`,

    Xi_mu(w) = w exp{ - int log(1 - w p) d mu(p) },

and the corollary uses these properties of it, all proved in the Lean development
(`ExtSinc.ScalarRigidity`):

1. the **moment-transform identity** `w Xi'(w) = Xi(w) int (1 - w p)^{-1} d mu(p)`, which is what
   "Xi_mu is the exponentiated primitive of eq:staircase-moment-transform" means;
2. the **normalization** `Xi(w) = w + O(w^2)`: `Xi(0) = 0` and `Xi'(0) = 1`;
3. the **moment expansion** `int (1 - w p)^{-1} d mu = sum_l m_l w^l`, whose coefficients are the
   moments -- this is what makes the transform injective, since equal transforms then force equal
   moments and a measure on a compact interval is determined by its moments.

These are checked here on four measures -- a point mass, a two-atom mixture, the uniform measure on
`[0, b]`, and a measure with an atom at the origin -- at several `w` inside the domination range
`|w| b < 1/2` and at a few outside it, so the range is exercised rather than assumed.  The
derivative is taken by `mpmath.diff` at high precision, independently of the Lean proof, and the
integral by exact quadrature for the atomic cases and `mp.quad` for the continuous one.

The point of the atom at the origin is that `p = 0` contributes `log 1 = 0` to the exponent and
`1` to the moment integral, so a measure that puts mass there still satisfies both identities --
the transform does not require the support to be bounded away from `0`.
"""

import mpmath as mp

mp.mp.dps = 40

TOL = mp.mpf(10) ** (-25)


def atomic(points, weights):
    """A finitely supported probability measure, as (integrate, support bound)."""
    total = sum(weights)
    assert abs(total - 1) < mp.mpf(10) ** (-30), "weights must sum to 1"
    b = max(points)

    def integrate(g):
        return sum(wt * g(p) for p, wt in zip(points, weights))

    return integrate, b


def uniform(b):
    """The uniform probability measure on [0, b]."""

    def integrate(g):
        return mp.quad(g, [0, b]) / b

    return integrate, b


def xi(integrate, w):
    """Xi_mu(w) = w exp{-int log(1 - w p) d mu}."""
    return w * mp.exp(-integrate(lambda p: mp.log(1 - w * p)))


def moment(integrate, w):
    """int (1 - w p)^{-1} d mu."""
    return integrate(lambda p: 1 / (1 - w * p))


def check_identity(name, integrate, b, ws):
    """`w Xi'(w) = Xi(w) int (1 - w p)^{-1} d mu` at each `w`."""
    rows = []
    for w in ws:
        assert abs(w) * b < 1, f"{name}: w = {mp.nstr(w, 6)} leaves the domain of the logarithm"
        lhs = w * mp.diff(lambda v: xi(integrate, v), w)
        rhs = xi(integrate, w) * moment(integrate, w)
        err = abs(lhs - rhs)
        assert err < TOL, (
            f"{name}: identity fails at w = {mp.nstr(w, 8)}: "
            f"lhs {mp.nstr(lhs, 12)} vs rhs {mp.nstr(rhs, 12)}, error {mp.nstr(err, 4)}")
        rows.append((w, lhs, err, abs(w) * b < mp.mpf(1) / 2))
    return rows


def check_moment_coefficients(name, integrate, b, order=6):
    """The Taylor coefficients of the moment transform at 0 are the moments."""
    rows = []
    for l in range(order + 1):
        exact = integrate(lambda p: p ** l)
        taylor = mp.diff(lambda v: moment(integrate, v), mp.mpf(0), l) / mp.factorial(l)
        err = abs(exact - taylor)
        assert err < mp.mpf(10) ** (-12) * max(1, abs(exact)), (
            f"{name}: coefficient {l} is {mp.nstr(taylor, 12)}, "
            f"moment is {mp.nstr(exact, 12)}, error {mp.nstr(err, 4)}")
        rows.append((l, exact, err))
    return rows


def check_normalization(name, integrate, b):
    """`Xi(0) = 0` and `Xi'(0) = 1`, so `Xi(w) = w + O(w^2)`."""
    assert xi(integrate, mp.mpf(0)) == 0, f"{name}: Xi(0) must vanish"
    d = mp.diff(lambda v: xi(integrate, v), mp.mpf(0))
    assert abs(d - 1) < TOL, f"{name}: Xi'(0) = {mp.nstr(d, 12)}, expected 1"
    # And the quadratic remainder: (Xi(w) - w)/w^2 stays bounded as w -> 0.
    ratios = []
    for k in range(1, 6):
        w = mp.mpf(1) / (10 * 2 ** k * (b + 1))
        ratios.append(abs((xi(integrate, w) - w) / w ** 2))
    assert max(ratios) < 10 * (b + 1) ** 2, f"{name}: the O(w^2) remainder is not bounded"
    return d, max(ratios)


def main():
    cases = [
        ("point mass at 2",
         *atomic([mp.mpf(2)], [mp.mpf(1)])),
        ("two atoms, 1/3 at 1 and 2/3 at 3",
         *atomic([mp.mpf(1), mp.mpf(3)], [mp.mpf(1) / 3, mp.mpf(2) / 3])),
        ("atom at the origin, 1/2 at 0 and 1/2 at 4",
         *atomic([mp.mpf(0), mp.mpf(4)], [mp.mpf(1) / 2, mp.mpf(1) / 2])),
        ("uniform on [0, 5]", *uniform(mp.mpf(5))),
    ]

    inside = outside = 0
    for name, integrate, b in cases:
        print(f"{name}  (support bound b = {mp.nstr(b, 4)})")
        # Levels inside the domination range |w| b < 1/2, and levels outside it but still
        # inside the domain |w| b < 1 where the identity must hold anyway.
        ws = [mp.mpf(s) / (d * (b + 1)) for s in (1, -1) for d in (2, 4, 10)]
        ws += [mp.mpf(s) * 3 / (4 * b) for s in (1, -1)] if b > 0 else []
        rows = check_identity(name, integrate, b, ws)
        inside += sum(1 for _, _, _, ins in rows if ins)
        outside += sum(1 for _, _, _, ins in rows if not ins)
        worst = max(err for _, _, err, _ in rows)
        print(f"  moment-transform identity holds at {len(rows)} levels, "
              f"worst error {mp.nstr(worst, 4)}")
        coeffs = check_moment_coefficients(name, integrate, b)
        worst_c = max(err for _, _, err in coeffs)
        print(f"  Taylor coefficients of the moment transform at 0 are the moments "
              f"(orders 0-{coeffs[-1][0]}), worst error {mp.nstr(worst_c, 4)}")
        d, rem = check_normalization(name, integrate, b)
        print(f"  Xi(0) = 0, Xi'(0) = {mp.nstr(d, 20)}, "
              f"|Xi(w) - w|/w^2 bounded by {mp.nstr(rem, 6)}")
        print()

    assert inside > 0 and outside > 0, (
        "both sides of the domination range |w| b = 1/2 must be exercised")
    print(f"{inside} levels inside the domination range |w| b < 1/2, {outside} outside it "
          f"but inside |w| b < 1")
    print("PASS check_scalar_transform")


if __name__ == "__main__":
    main()
