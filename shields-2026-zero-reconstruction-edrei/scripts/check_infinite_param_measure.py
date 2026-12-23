"""The arithmetic behind (2) => (3) at infinitely many parameters.

Four checks, each pinning one step of
`lean/EdreiRecon/HerglotzInfinite.three_of_two_infinite`:

1. The uniform derivative bound on the ball ||u|| < delta/2:
   ||c/(lam - u)^2|| <= 4 c/lam^2, with the constant 4 attained in the limit.
2. Term-by-term differentiation of the regularized tsum at the origin:
   R'(0) = gamma + sum_i c_i/lam_i^2, against a difference quotient.
3. Quantization transported to the atoms:
   (c_i/lam_i^2) / |1/lam_i| = c_i/|lam_i| = n_i, an integer.
4. Total mass one confines the atoms to [-1,1]: quantization forces the atom
   mass to be at least 1/|lam_i|, so |lam_i| >= 1 -- and a family violating it
   overshoots total mass one.

Everything is mpmath at 40 digits; float64 masks the derivative comparison in
check 2.
"""

from mpmath import mp, mpf, mpc, fabs, fsum

mp.dps = 40

TOL = mpf(10) ** (-25)


def bound_constant():
    """||c/(lam-u)^2|| <= 4 c/lam^2 for ||u|| < delta/2 <= |lam|/2, sharply."""
    worst = mpf(0)
    for lam in [mpf(1), mpf(-1), mpf(3) / 2, mpf(-7) / 3, mpf(11)]:
        delta = fabs(lam)
        for k in range(1, 60):
            r = delta / 2 * (1 - mpf(1) / (k + 1))
            for j in range(24):
                theta = 2 * mp.pi * j / 24
                u = mpc(r * mp.cos(theta), r * mp.sin(theta))
                c = mpf(5) / 7
                lhs = fabs(c / (lam - u) ** 2)
                rhs = 4 * (c / lam**2)
                assert lhs <= rhs + TOL, (lam, u, lhs, rhs)
                worst = max(worst, lhs / rhs)
    # sharpness: along the ray through lam the ratio tends to 1 as r -> |lam|/2
    sharp = mpf(0)
    lam, c = mpf(1), mpf(5) / 7
    for k in [10, 100, 1000, 10000, 100000]:
        r = mpf(1) / 2 * (1 - mpf(1) / k)
        ratio = fabs(c / (lam - r) ** 2) / (4 * (c / lam**2))
        assert ratio <= 1 + TOL, (k, ratio)
        assert ratio > sharp, (k, ratio, sharp)
        sharp = ratio
    assert sharp > 1 - mpf(10) ** (-4), sharp
    print(f"  bound: sup ratio on the grid = {mp.nstr(worst, 12)} (<= 1)")
    print(f"         along the ray it reaches {mp.nstr(sharp, 12)}, so 4 is sharp")


def herglotz(gam, c, lam, u, terms):
    """gamma u + sum_i c_i (1/(lam_i - u) - 1/lam_i), truncated at `terms`."""
    return gam * u + fsum(
        c(i) * (1 / (lam(i) - u) - 1 / lam(i)) for i in range(terms)
    )


def termwise_derivative():
    """R'(0) = gamma + sum_i c_i/lam_i^2, by term-by-term differentiation."""
    # A quantized family with n_i = 1 and lam_i = 2^{i+1}: delta = 2, and the
    # transported masses are c_i/lam_i^2 = 2^{-(i+1)}, summing to 1.  With
    # gamma = 0 this is a genuine normalized parameter measure.
    def lam(i):
        return mpf(2) ** (i + 1)

    def c(i):
        return lam(i)

    terms = 120
    for gam in [mpf(0), mpf(3) / 10, mpf(1)]:
        predicted = gam + fsum(c(i) / lam(i) ** 2 for i in range(terms))
        h = mpf(10) ** (-12)
        quotient = (
            herglotz(gam, c, lam, mpc(h, 0), terms)
            - herglotz(gam, c, lam, mpc(-h, 0), terms)
        ) / (2 * h)
        err = fabs(quotient - predicted)
        assert err < mpf(10) ** (-18), (gam, quotient, predicted, err)
        assert fabs(quotient.imag) < TOL, quotient
        print(
            f"  gamma={mp.nstr(gam, 4):>6}: R'(0) = {mp.nstr(quotient.real, 20)}"
            f"  vs  {mp.nstr(predicted, 20)}  (err {mp.nstr(err, 6)})"
        )
    # gamma = 0 is the normalized case: total mass exactly one
    assert fabs(fsum(c(i) / lam(i) ** 2 for i in range(terms)) - 1) < TOL

    # The summability hypothesis is not vacuous.  n_i = 1 with lam_i = i + 2
    # is equally quantized and equally bounded away from 0, but the transported
    # masses are 1/(i+2), which diverge -- no parameter measure exists.
    partial = fsum(mpf(1) / (i + 2) for i in range(4000))
    assert partial > 7, partial
    print(f"  the non-summable family lam_i = i+2 reaches {mp.nstr(partial, 8)} at 4000 terms")


def quantization_transport():
    """(c/lam^2)/|1/lam| = c/|lam| = n."""
    for n in range(1, 12):
        for lam in [mpf(1), mpf(-1), mpf(5) / 4, mpf(-13) / 5, mpf(9)]:
            c = n * fabs(lam)
            mass = c / lam**2
            ratio = mass / fabs(1 / lam)
            assert fabs(ratio - n) < TOL, (n, lam, ratio)
            # and the transported atom sits at 1/lam
            assert fabs(mass - n * fabs(1 / lam)) < TOL, (n, lam, mass)
    print("  quantization: mass/|s| = n exactly, all (n, lam) sampled")


def mass_forces_unit_disk():
    """Total mass one forces |lam| >= 1, hence |1/lam| <= 1."""
    # a legitimate family: gamma + sum n_i/|lam_i| = 1
    gam = mpf(1) / 2
    lams = [mpf(4), mpf(-8), mpf(16), mpf(-32)]
    ns = [1, 1, 1, 1]
    masses = [n / fabs(l) for n, l in zip(ns, lams)]
    total = gam + fsum(masses)
    assert total < 1, total
    for l in lams:
        assert fabs(1 / l) <= 1
    # a family with a pole inside the unit disk overshoots: |lam| < 1 with n >= 1
    # gives mass n/|lam| > 1 on its own
    for lam in [mpf(1) / 2, mpf(-1) / 3, mpf(9) / 10]:
        mass = 1 / fabs(lam)
        assert mass > 1, (lam, mass)
        assert fabs(1 / lam) > 1
    print(f"  containment: total {mp.nstr(total, 12)} <= 1, every |1/lam| <= 1")
    print("  a pole with |lam| < 1 carries mass > 1 on its own, so is excluded")


def main():
    print("1. uniform derivative bound on ||u|| < delta/2")
    bound_constant()
    print("2. term-by-term differentiation of the regularized tsum")
    termwise_derivative()
    print("3. residue quantization transported to the atoms")
    quantization_transport()
    print("4. total mass one confines the atoms to [-1,1]")
    mass_forces_unit_disk()
    print("PASS")


if __name__ == "__main__":
    main()
