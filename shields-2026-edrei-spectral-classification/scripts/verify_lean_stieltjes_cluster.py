#!/usr/bin/env python3
"""Checks the identities formalized in ``lean/EdreiClass/StieltjesLimit.lean``,
``PoissonDensity.lean`` and ``ClusterRelative.lean``.

Paper: ``shields-2026-edrei-spectral-classification.tex``, section 8 (``sec:riesz``),
``subsec:riesz-phase``, and appendix A (``prop:app-L1``, ``eq:app-stieltjes-limit``,
``eq:app-relative-error``, ``eq:app-local-error``, ``eq:app-cluster-final``).

Each check instantiates a Lean statement and evaluates it in ``mpmath`` at 40 digits.

  * ``cauchyTransform_empirical``            (1/m) d/dz log prod (z - rho_j) = Cauchy transform
  * ``eq_of_cauchyTransform_eq``             the PowerSums refuting pair has distinct transforms
  * ``relative_error_packet``                the rank-k relative error, at the packet product
  * ``norm_circleIntegralPow_outer_packet_le`` the exponent bookkeeping, and why ell roots
                                             rather than k are the right pairing
  * ``poissonExtension_withDensity_le``      the extension of a bounded density is bounded
  * ``plemeljBoundary_withDensity``          a bounded continuous density is its own boundary limit
"""

import mpmath as mp

mp.mp.dps = 40

TOL = mp.mpf(10) ** (-25)


def cauchy_transform_atoms(atoms, z):
    """G(z) = sum_j w_j / (z - p_j)."""
    return sum(w / (z - p) for p, w in atoms)


def empirical_atoms(roots):
    m = len(roots)
    return [(mp.mpf(p), mp.mpf(1) / m) for p in roots]


SAMPLE_Z = [mp.mpc(v, w) for v in ("-0.4", "0.3", "0.75", "1.6")
            for w in ("0.15", "0.6", "2.2")]


def check_cauchy_transform_empirical():
    """``cauchyTransform_empirical``: the normalized logarithmic derivative of the
    monic product is the transform of the empirical root measure."""
    roots = [mp.mpf(v) for v in ("0.1", "0.25", "0.25", "0.8", "0.95")]
    m = len(roots)

    def monic(w):
        out = mp.mpf(1)
        for r in roots:
            out *= (w - r)
        return out

    worst = mp.mpf(0)
    for z in SAMPLE_Z:
        logderiv = mp.diff(monic, z) / monic(z)
        lhs = cauchy_transform_atoms(empirical_atoms(roots), z)
        worst = max(worst, abs(lhs - logderiv / m))
    assert worst < mp.mpf(10) ** (-20), f"cauchyTransform_empirical failed, worst = {worst}"
    return worst


def check_transform_separates_powersum_pair():
    """``eq_of_cauchyTransform_eq`` against the ``PowerSums`` refutation.

    ``PowerSums`` records that ``m`` zeros at 1/2 and ``m/2`` at each of 0, 1 agree in
    every normalized elementary-symmetric limit and differ in the power sums, so no
    coefficient criterion can produce moment convergence.  ``StieltjesLimit`` routes
    around that through the transform, which is only legitimate if the same pair has
    *distinct* transforms.  Both facts are checked here.
    """
    half = [(mp.mpf(1) / 2, mp.mpf(1))]
    ends = [(mp.mpf(0), mp.mpf(1) / 2), (mp.mpf(1), mp.mpf(1) / 2)]

    # The power sums differ from order two on: 2^-r against 1/2.
    for r in range(2, 7):
        p_half = mp.mpf(1) / 2 ** r
        p_ends = mp.mpf(1) / 2
        assert abs(p_half - p_ends) > mp.mpf("1e-3"), f"power sums agree at r = {r}"

    gap = min(abs(cauchy_transform_atoms(half, z) - cauchy_transform_atoms(ends, z))
              for z in SAMPLE_Z)
    assert gap > mp.mpf("1e-3"), f"transforms of the refuting pair too close: {gap}"
    return gap


def check_relative_error_packet():
    """``relative_error_packet``: with ``D = a P^-n + e`` and ``|e| <= Mb q^n / |P|^n``,
    the factor ``w = e / (a P^-n)`` obeys ``|w| <= (Mb/|a|) q^n``."""
    a = mp.mpc("0.7", "-1.3")
    zetas = [mp.mpc("0.6", "0.2"), mp.mpc("-0.45", "0.5"), mp.mpc("0.8", "0")]
    P = mp.mpf(1)
    for z in zetas:
        P *= z
    Mb, q = mp.mpf("2.5"), mp.mpf("0.4")
    worst_slack = mp.inf
    for n in range(0, 12):
        # A worst-case error, saturating the hypothesis bound.
        e = mp.mpc(1, 1) / mp.sqrt(2) * Mb * q**n / abs(P) ** n
        assert abs(e) <= Mb * q**n / abs(P) ** n * (1 + TOL)
        D = a * P ** (-n) + e
        w = e / (a * P ** (-n))
        assert abs(D - a * P ** (-n) * (1 + w)) < TOL, "packet factorization failed"
        bound = Mb / abs(a) * q**n
        worst_slack = min(worst_slack, bound - abs(w))
    assert worst_slack >= -TOL, f"relative bound violated by {worst_slack}"
    return worst_slack


def check_outer_packet_exponents():
    """``norm_circleIntegralPow_outer_packet_le``: the exponent bookkeeping.

    The bound from ``norm_circleIntegralPow_outer_div_le`` is
    ``|I| <= A (s/R)^n s^{-(n+k)l}``.  Pairing against ``l`` packet roots of modulus at
    most ``s`` multiplies by ``P^n <= s^{ln}`` and leaves the constant ``A / s^{kl}``,
    free of ``n``.  Pairing against all ``k`` roots instead leaves ``s^{n(k-l)}``.
    """
    worst = mp.mpf(0)
    for s in (mp.mpf("0.35"), mp.mpf("1.0"), mp.mpf("2.7")):
        for R in (s * mp.mpf("1.4"), s * mp.mpf("6")):
            for k in (1, 2, 5):
                for l in range(1, k + 1):
                    A = mp.mpf("3.25")
                    for n in range(0, 15):
                        # P is any packet product of l roots of modulus <= s.
                        P = (s * mp.mpf("0.83")) ** l
                        lhs = A * (s / R) ** n * s ** (-(n + k) * l) * P**n
                        rhs = (A / s ** (k * l)) * (s / R) ** n
                        assert lhs <= rhs * (1 + TOL), (
                            f"packet pairing bound failed at s={s} R={R} k={k} l={l} n={n}")
                        worst = max(worst, lhs / rhs)
    assert worst <= 1 + TOL, f"packet pairing ratio exceeded one: {worst}"

    # The all-k pairing leaves a factor s^{n(k-l)}: unbounded in n when s > 1 and l < k.
    s, k, l = mp.mpf("2.7"), 5, 2
    ratios = [s ** (n * (k - l)) for n in (1, 4, 8)]
    assert ratios[0] < ratios[1] < ratios[2], "all-k pairing residue is not growing"
    return worst, ratios[-1]


def cauchy_density(x, gamma=1):
    """The unit-scale Cauchy density, the Lean ``poissonKernel 1 0``."""
    gamma = mp.mpf(gamma)
    return gamma / (mp.pi * (mp.mpf(x) ** 2 + gamma**2))


def check_density_extension():
    """``poissonExtension_withDensity_le`` and ``plemeljBoundary_withDensity``.

    For ``mu = g dx`` with ``g`` bounded continuous, the Poisson extension is bounded by
    the same bound uniformly in the height, and converges pointwise to ``g``.
    """
    M = 1 / mp.pi  # sup of the unit-scale Cauchy density
    xs = [mp.mpf(v) for v in ("-1.7", "0", "0.45", "3.1")]

    worst_over = mp.mpf(0)
    errors = []
    for eps in (mp.mpf("0.5"), mp.mpf("0.125"), mp.mpf("0.03125")):
        err = mp.mpf(0)
        for x in xs:
            ext = mp.quad(
                lambda t: cauchy_density(x - t, eps) * cauchy_density(t),
                [-mp.inf, -1, 0, 1, x, mp.inf], maxdegree=14)
            worst_over = max(worst_over, ext - M)
            err = max(err, abs(ext - cauchy_density(x)))
        errors.append(err)
    assert worst_over <= TOL, f"extension exceeded the density bound by {worst_over}"
    for a, b in zip(errors, errors[1:]):
        assert b < a, f"boundary limit did not converge: {errors}"
    return worst_over, errors


def main():
    print(f"cauchyTransform_empirical    max error   = {check_cauchy_transform_empirical()}")
    print(f"transform separates pair     min gap     = {check_transform_separates_powersum_pair()}")
    print(f"relative_error_packet        min slack   = {check_relative_error_packet()}")
    ratio, growth = check_outer_packet_exponents()
    print(f"outer packet pairing         max ratio   = {ratio}  (all-k residue at n=8: {growth})")
    over, errs = check_density_extension()
    print(f"poissonExtension bound       max excess  = {over}")
    print(f"plemeljBoundary_withDensity  errors      = {errs}")
    print("ALL PASS")


if __name__ == "__main__":
    main()
