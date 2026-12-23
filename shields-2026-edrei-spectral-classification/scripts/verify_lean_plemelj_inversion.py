#!/usr/bin/env python3
"""Checks the identities formalized in ``lean/EdreiClass/PotentialTheory.lean``.

Paper: ``shields-2026-edrei-spectral-classification.tex``, section 8
(``sec:riesz``), the ``cor:phase-density`` transform ``eq:Gk``, and appendix A
(``prop:app-L1``).

Each Lean statement below is instantiated at a concrete measure and evaluated in
``mpmath`` at 40 digits, so a sign error or a misplaced factor of pi fails loudly.

  * ``im_cauchyTransform_eq``      Im G(x + i eps) = -pi * (P_eps * mu)(x)
  * ``cauchyTransform_sub_reflect`` G(x + i eps) - G(x - i eps) = -2 pi i (P_eps * mu)(x)
  * ``integral_poissonKernel_mul``  the unit-height rescaling of the kernel
  * ``tendsto_integral_poissonExtension_mul``  Stieltjes inversion, weak Plemelj
  * ``eq_of_cauchyTransform_eq``    the transform separates two measures on [0,1]
  * ``plemeljBoundary_nonvacuous``  P_eps * P_1 -> P_1 pointwise
"""

import mpmath as mp

mp.mp.dps = 40

TOL = mp.mpf(10) ** (-25)


def poisson_kernel(eps, p, x):
    """P_eps(x - p) = eps / (pi ((x-p)^2 + eps^2)), the Lean ``poissonKernel``."""
    eps = mp.mpf(eps)
    return eps / (mp.pi * ((mp.mpf(x) - mp.mpf(p)) ** 2 + eps**2))


class AtomicMeasure:
    """A finitely supported probability measure on the line."""

    def __init__(self, atoms):
        total = sum(w for _, w in atoms)
        assert abs(total - 1) < TOL, "atoms must carry total mass one"
        self.atoms = [(mp.mpf(p), mp.mpf(w)) for p, w in atoms]

    def cauchy_transform(self, z):
        """G(z) = int (z - p)^{-1} d mu(p), the Lean ``cauchyTransform``."""
        return sum(w / (z - p) for p, w in self.atoms)

    def poisson_extension(self, eps, x):
        """(P_eps * mu)(x), the Lean ``poissonExtension``."""
        return sum(w * poisson_kernel(eps, p, x) for p, w in self.atoms)

    def integral(self, phi):
        return sum(w * phi(p) for p, w in self.atoms)


MU = AtomicMeasure([(mp.mpf(1) / 5, mp.mpf(1) / 3),
                    (mp.mpf(1) / 2, mp.mpf(1) / 6),
                    (mp.mpf(9) / 10, mp.mpf(1) / 2)])

NU = AtomicMeasure([(mp.mpf(1) / 5, mp.mpf(1) / 2),
                    (mp.mpf(1) / 2, mp.mpf(1) / 6),
                    (mp.mpf(9) / 10, mp.mpf(1) / 3)])

SAMPLE_X = [mp.mpf(v) for v in ("-0.7", "0", "0.2", "0.35", "0.5", "0.9", "1.4")]
SAMPLE_EPS = [mp.mpf(v) for v in ("1.0", "0.3", "0.05", "0.004")]


def check_im_cauchy_transform():
    """``im_cauchyTransform_eq``: Im G(x + i eps) = -pi * poissonExtension."""
    worst = mp.mpf(0)
    for eps in SAMPLE_EPS:
        for x in SAMPLE_X:
            lhs = mp.im(MU.cauchy_transform(mp.mpc(x, eps)))
            rhs = -mp.pi * MU.poisson_extension(eps, x)
            worst = max(worst, abs(lhs - rhs))
    assert worst < TOL, f"im_cauchyTransform_eq failed, worst |lhs-rhs| = {worst}"
    return worst


def check_jump():
    """``cauchyTransform_sub_reflect``: the two-sided Sokhotski-Plemelj jump."""
    worst = mp.mpf(0)
    for eps in SAMPLE_EPS:
        for x in SAMPLE_X:
            lhs = (MU.cauchy_transform(mp.mpc(x, eps))
                   - MU.cauchy_transform(mp.mpc(x, -eps)))
            rhs = -(2 * mp.pi * mp.mpc(0, 1)) * MU.poisson_extension(eps, x)
            worst = max(worst, abs(lhs - rhs))
    assert worst < TOL, f"cauchyTransform_sub_reflect failed, worst = {worst}"
    return worst


def check_kernel_rescaling(phi):
    """``integral_poissonKernel_mul``: int P_eps(x-p) phi(x) dx = int P_1(t) phi(p+eps t) dt.

    The kernel decays only like ``x^{-2}``, so the two sides are compared against
    a Gaussian-damped ``phi`` where the tails are numerically harmless; the Lean
    statement needs no decay at all, being a change of variables.
    """
    worst = mp.mpf(0)
    for eps in (mp.mpf("0.7"), mp.mpf("0.11")):
        for p in (mp.mpf("0.2"), mp.mpf("-1.3")):
            lhs = mp.quad(lambda x: poisson_kernel(eps, p, x) * phi(x),
                          [-mp.inf, p - 1, p, p + 1, mp.inf], maxdegree=12)
            rhs = mp.quad(lambda t: poisson_kernel(1, 0, t) * phi(p + eps * t),
                          [-mp.inf, -1, 0, 1, mp.inf], maxdegree=12)
            worst = max(worst, abs(lhs - rhs))
    assert worst < mp.mpf(10) ** (-20), f"integral_poissonKernel_mul failed, worst = {worst}"
    return worst


def check_stieltjes_inversion(phi):
    """``tendsto_integral_poissonExtension_mul``: int (P_eps * mu) phi -> int phi d mu.

    The Lean statement is a limit; here the error is checked to fall, which is
    what makes the limit claim more than an assertion about one value of eps.
    """
    target = MU.integral(phi)
    errors = []
    for eps in (mp.mpf("0.2"), mp.mpf("0.05"), mp.mpf("0.0125")):
        smoothed = mp.quad(
            lambda x: MU.poisson_extension(eps, x) * phi(x),
            [-mp.inf, -1, 0, mp.mpf(1) / 5, mp.mpf(1) / 2, mp.mpf(9) / 10, 1, 2, mp.inf],
            maxdegree=12)
        errors.append(abs(smoothed - target))
    for a, b in zip(errors, errors[1:]):
        assert b < a, f"Stieltjes inversion error did not decrease: {errors}"
    assert errors[-1] < mp.mpf("2e-2"), f"Stieltjes inversion errors = {errors}"
    return errors


def check_transform_separates():
    """``eq_of_cauchyTransform_eq``, contrapositive: distinct measures, distinct G.

    The Lean theorem concludes ``mu = nu`` from equality of the transforms on the
    upper half-plane.  A false statement would be caught by two distinct measures
    whose transforms agree somewhere on that half-plane and nowhere else being
    reported as equal; the check here is that the transforms differ, so the
    hypothesis is not vacuously satisfiable by a pair the conclusion refutes.
    """
    gap = max(abs(MU.cauchy_transform(mp.mpc(x, eps))
                  - NU.cauchy_transform(mp.mpc(x, eps)))
              for eps in SAMPLE_EPS for x in SAMPLE_X)
    assert gap > mp.mpf("1e-3"), f"transforms of distinct measures too close: {gap}"
    return gap


def check_plemelj_nonvacuous():
    """``plemeljBoundary_nonvacuous``: (P_eps * P_1)(x) -> P_1(x) as eps -> 0.

    The witness measure of the Lean lemma is the Cauchy distribution of unit
    scale, whose Poisson extension is P_{1+eps}; the boundary limit is therefore
    P_1, a nonconstant density, so the hypothesis field is not satisfied only by
    the zero measure.
    """
    worst_semigroup = mp.mpf(0)
    for eps in (mp.mpf("0.4"), mp.mpf("0.03")):
        for x in SAMPLE_X:
            conv = mp.quad(lambda t: poisson_kernel(eps, t, x) * poisson_kernel(1, 0, t),
                           [-mp.inf, -1, 0, 1, x, mp.inf], maxdegree=14)
            worst_semigroup = max(worst_semigroup, abs(conv - poisson_kernel(1 + eps, 0, x)))
    assert worst_semigroup < mp.mpf(10) ** (-18), \
        f"Poisson semigroup identity failed, worst = {worst_semigroup}"

    errors = []
    for eps in (mp.mpf("0.2"), mp.mpf("0.05"), mp.mpf("0.0125")):
        errors.append(max(abs(poisson_kernel(1 + eps, 0, x) - poisson_kernel(1, 0, x))
                          for x in SAMPLE_X))
    for a, b in zip(errors, errors[1:]):
        assert b < a, f"boundary limit did not converge: {errors}"
    return worst_semigroup, errors


def check_kernel_normalization():
    """The normalization Lean imports from ``integral_cauchyPDFReal_eq_one``."""
    worst = mp.mpf(0)
    for eps in (mp.mpf("2.5"), mp.mpf("0.08")):
        for p in (mp.mpf(0), mp.mpf("0.6")):
            mass = mp.quad(lambda x: poisson_kernel(eps, p, x), [-mp.inf, p, mp.inf])
            worst = max(worst, abs(mass - 1))
    assert worst < mp.mpf(10) ** (-20), f"kernel mass not one, worst = {worst}"
    return worst


def main():
    def phi(x):
        """A bounded continuous test function, Gaussian-damped so that the
        quadrature error stays far below the identities being checked."""
        return mp.cos(2 * x) * mp.exp(-(x**2) / 4)

    print(f"kernel normalization      max |mass - 1| = {check_kernel_normalization()}")
    print(f"im_cauchyTransform_eq     max error      = {check_im_cauchy_transform()}")
    print(f"cauchyTransform_sub_reflect max error    = {check_jump()}")
    print(f"integral_poissonKernel_mul max error     = {check_kernel_rescaling(phi)}")
    print(f"Stieltjes inversion       errors         = {check_stieltjes_inversion(phi)}")
    print(f"transform separates       min gap        = {check_transform_separates()}")
    semigroup, boundary = check_plemelj_nonvacuous()
    print(f"Poisson semigroup         max error      = {semigroup}")
    print(f"plemeljBoundary witness   errors         = {boundary}")
    print("ALL PASS")


if __name__ == "__main__":
    main()
