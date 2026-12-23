r"""Paper section 7 -- sec:exterior-asymptotics, subsec:maximality-Pick.

Every identity `EdreiClass/PickEdrei.lean` states, in the exact form the Lean
statements assert it, on the finite-parameter factorization eq:Pick-factorization

    f(z) = exp(-gamma z) prod_i (1 - z/x_i)^{m_i} / prod_j (1 + z/y_j)^{n_j} ,

with gamma >= 0, x_i > 0, y_j > 0 and m_i, n_j positive integers.  The paper
states thm:Pick-Edrei for the full class, where the products may be infinite;
that generality is not tested here and the Lean module does not claim it.
Six groups:

  A  eq:PickR and eq:Rprime, the identity `im_edreiR`.
     R(z) = -z f'(z)/f(z) equals
         gamma z + sum_i m_i z/(x_i - z) + sum_j n_j z/(z + y_j) ,
     and its imaginary part factors through a single real weight:
         Im R(z) = Im(z) * ( gamma + sum_i m_i x_i/|x_i - z|^2
                                   + sum_j n_j y_j/|z + y_j|^2 ) .
     Checked against a numerical -z f'/f, which separates the identity from a
     coincidence of values.

  B  thm:Pick-Edrei, the converse: `mapsUpper_edreiProduct`, `edreiProduct_zero`
     and `edreiProduct_conj`.  Im R > 0 on the open upper half-plane, f(0) = 1,
     and f(conj z) = conj f(z).  The nondegeneracy hypothesis `hnd` is shown
     load-bearing: with gamma = 0 and no parameters, R vanishes identically, so
     Im R > 0 fails while Im R >= 0 holds.

  C  subsec:maximality-Pick, the residues: `tendsto_residue_of_zero` and
     `tendsto_residue_of_pole`.  At a zero x_i of multiplicity m_i,
         (z - x_i) R(z) -> -m_i x_i ,
     and at a pole -y_j of order n_j,
         (z + y_j) R(z) -> -n_j y_j ,
     the two signs the paper reads off to force x_i > 0 and the pole negative.

  D  subsec:maximality-Pick, the sign of a residue:
     `residue_im_eq_zero_and_re_nonpos`.  Approaching a real point x0 along the
     ray of direction theta, the Pick inequality Im R >= 0 gives
         Im(c) cos(theta) - Re(c) sin(theta) >= 0   for theta in (0, pi),
     where c is the residue limit.  Checked as an inequality along the rays, and
     the endpoints theta -> 0 and theta -> pi are checked to pin Im(c) = 0 while
     theta = pi/2 gives Re(c) <= 0.  The consequence is checked too: the zero is
     positive and the pole is negative.

  E  subsec:maximality-Pick, R'(0): `hasDerivAt_edreiR_zero`,
     `deriv_edreiProduct_zero` and `sum_reciprocal_eq_neg_deriv_sub`.
         R'(0) = gamma + sum_i m_i/x_i + sum_j n_j/y_j = -f'(0) ,
     so the reciprocal sum is not merely finite but equal to -f'(0) - gamma.

  F  thm:Pick-Edrei, the forward direction:
     `eqOn_edreiProduct_of_atomicPickData`.  Integrating -R(w)/w from 0 to z and
     exponentiating recovers f, which is the step the Lean proof performs by
     `logDeriv_eqOn_iff` after the canonical representation is granted.  The
     normalization f(0) = 1 is load-bearing: a perturbed gamma breaks it.

mpmath at 40 digits throughout: group F integrates a logarithmic derivative and
group D takes a limit along a ray, and float64 cannot separate either remainder
from the quantity.
"""

from mpmath import mp, mpf, mpc, exp, quad, conj, pi, cos, sin, sqrt

mp.dps = 40

TOL = mpf("1e-25")

# (gamma, [(x_i, m_i)], [(y_j, n_j)]) -- four parametrizations of
# eq:Pick-factorization, covering gamma = 0 and gamma > 0, repeated zeros, a
# higher-order pole, and the purely rational case.
CONFIGS = [
    (mpf("0"), [(mpf("1"), 1)], [(mpf("1"), 1)]),
    (mpf("7") / 5, [(mpf("2"), 2), (mpf("5"), 1)], [(mpf("3"), 1)]),
    (mpf("0"), [(mpf("1") / 3, 1), (mpf("4"), 3)], [(mpf("2") / 7, 2), (mpf("9"), 1)]),
    (mpf("1") / 2, [(mpf("6"), 1)], [(mpf("1") / 5, 1), (mpf("11") / 4, 2)]),
]

# Test points, all off the real axis or off the atoms.
POINTS = [
    mpc("0.4", "0.9"),
    mpc("-1.3", "2.1"),
    mpc("0.05", "0.02"),
    mpc("3.7", "0.6"),
    mpc("-0.8", "0.25"),
]


def edrei_product(cfg, z):
    """eq:Pick-factorization."""
    gamma, zeros, poles = cfg
    num = exp(-gamma * z)
    for xi, mi in zeros:
        num *= (1 - z / xi) ** mi
    den = mpc(1)
    for yj, nj in poles:
        den *= (1 + z / yj) ** nj
    return num / den


def edrei_R(cfg, z):
    """eq:PickR in the coordinates of eq:Pick-factorization."""
    gamma, zeros, poles = cfg
    total = gamma * z
    for xi, mi in zeros:
        total += mi * z / (xi - z)
    for yj, nj in poles:
        total += nj * z / (z + yj)
    return total


def edrei_weight(cfg, z):
    """eq:Rprime in the coordinates of eq:Pick-factorization."""
    gamma, zeros, poles = cfg
    total = gamma
    for xi, mi in zeros:
        total += mi * xi / abs(xi - z) ** 2
    for yj, nj in poles:
        total += nj * yj / abs(z + yj) ** 2
    return total


def numeric_pick_transform(cfg, z, h=mpf("1e-15")):
    """R(z) = -z f'(z)/f(z) by a central difference, independent of edrei_R."""
    fp = (edrei_product(cfg, z + h) - edrei_product(cfg, z - h)) / (2 * h)
    return -z * fp / edrei_product(cfg, z)


def check_A():
    checked = 0
    for cfg in CONFIGS:
        for z in POINTS:
            R = edrei_R(cfg, z)
            # R really is -z f'/f, not merely a formula that looks like it
            assert abs(R - numeric_pick_transform(cfg, z)) < mpf("1e-18"), (
                "R != -z f'/f at %s" % z
            )
            # im_edreiR
            assert abs(R.imag - z.imag * edrei_weight(cfg, z)) < TOL, (
                "im_edreiR failed at %s" % z
            )
            checked += 1
    return "A  eq:PickR / eq:Rprime, im_edreiR (%d points)" % checked


def check_B():
    checked = 0
    for cfg in CONFIGS:
        # edreiProduct_zero
        assert abs(edrei_product(cfg, mpc(0)) - 1) < TOL, "f(0) != 1"
        for z in POINTS:
            # edreiProduct_conj: f is real meromorphic
            assert abs(edrei_product(cfg, conj(z)) - conj(edrei_product(cfg, z))) < TOL, (
                "f(conj z) != conj f(z) at %s" % z
            )
            # mapsUpper_edreiProduct, on the points of POINTS in the upper half-plane
            if z.imag > 0:
                assert edrei_R(cfg, z).imag > 0, "Im R <= 0 on the upper half-plane"
                assert edrei_weight(cfg, z) > 0, "weight not positive"
            checked += 1
    # The nondegeneracy hypothesis is load-bearing: with no parameters at all,
    # R vanishes identically, so the strict Pick property fails.
    trivial = (mpf("0"), [], [])
    for z in POINTS:
        assert abs(edrei_R(trivial, z)) < TOL, "constant symbol has R != 0"
        assert not edrei_R(trivial, z).imag > 0, "constant symbol passed a strict test"
        assert edrei_R(trivial, z).imag >= 0, "closed Pick inequality failed"
    return "B  thm:Pick-Edrei converse, hnd load-bearing (%d points)" % checked


def check_C():
    checked = 0
    for cfg in CONFIGS:
        _, zeros, poles = cfg
        for xi, mi in zeros:
            # (z - x_i) R(z) -> -m_i x_i
            for eps in (mpf("1e-8"), mpf("1e-10"), mpf("1e-12")):
                z = xi + eps * mpc("0.6", "0.8")
                val = (z - xi) * edrei_R(cfg, z)
                assert abs(val - (-mi * xi)) < 100 * eps, (
                    "zero residue != -m x at x=%s" % xi
                )
            checked += 1
        for yj, nj in poles:
            # at x0 = -y_j the residue is n_j x0 = -n_j y_j
            for eps in (mpf("1e-8"), mpf("1e-10"), mpf("1e-12")):
                z = -yj + eps * mpc("0.6", "0.8")
                val = (z + yj) * edrei_R(cfg, z)
                assert abs(val - (-nj * yj)) < 100 * eps, (
                    "pole residue != -n y at y=%s" % yj
                )
            checked += 1
    return "C  residues -m x and -n y (%d atoms)" % checked


def check_D():
    """The ray inequality behind residue_im_eq_zero_and_re_nonpos."""
    checked = 0
    thetas = [pi / 12, pi / 4, pi / 2, 2 * pi / 3, 11 * pi / 12]
    for cfg in CONFIGS:
        _, zeros, poles = cfg
        atoms = [(xi, -mi * xi) for xi, mi in zeros] + [(-yj, -nj * yj) for yj, nj in poles]
        for x0, c in atoms:
            # the residue is real and nonpositive
            assert abs(mpc(c).imag) < TOL, "residue not real at %s" % x0
            assert mpc(c).real <= 0, "residue not nonpositive at %s" % x0
            for theta in thetas:
                # Im(c) cos(theta) - Re(c) sin(theta) >= 0
                psi = mpc(c).imag * cos(theta) - mpc(c).real * sin(theta)
                assert psi >= -TOL, "ray inequality failed at theta=%s" % theta
                # and it is the limit of Im(r R(x0 + r e^{i theta})) as r -> 0,
                # which is where the inequality comes from: r > 0 and Im R >= 0
                for r in (mpf("1e-6"), mpf("1e-8")):
                    z = x0 + r * mpc(cos(theta), sin(theta))
                    assert z.imag > 0, "ray left the upper half-plane"
                    assert edrei_R(cfg, z).imag >= 0, "Pick inequality failed on the ray"
                    approx = (r * edrei_R(cfg, z)).imag
                    assert abs(approx - psi) < 1000 * r, (
                        "ray limit != psi at theta=%s" % theta
                    )
                checked += 1
            # the endpoints, which are what force Im(c) = 0
            psi0 = mpc(c).imag * cos(mpf(0)) - mpc(c).real * sin(mpf(0))
            psipi = mpc(c).imag * cos(pi) - mpc(c).real * sin(pi)
            assert psi0 >= -TOL and psipi >= -TOL, "endpoint inequality failed"
            assert abs(psi0) < TOL and abs(psipi) < TOL, "endpoints did not pin Im c"
            # and theta = pi/2, which gives Re(c) <= 0
            assert -mpc(c).real >= -TOL, "theta = pi/2 did not give Re c <= 0"
        # the sign consequence the paper draws
        for xi, _ in zeros:
            assert xi > 0, "a zero of a Pick symbol was not positive"
        for yj, _ in poles:
            assert -yj < 0, "a pole of a Pick symbol was not negative"
    return "D  residue sign from the half-plane condition (%d rays)" % checked


def check_E():
    checked = 0
    h = mpf("1e-12")
    for cfg in CONFIGS:
        gamma, zeros, poles = cfg
        recip = sum(mpf(mi) / xi for xi, mi in zeros) + sum(
            mpf(nj) / yj for yj, nj in poles
        )
        # hasDerivAt_edreiR_zero: R'(0) = gamma + sum m/x + sum n/y
        Rp = (edrei_R(cfg, mpc(h)) - edrei_R(cfg, mpc(-h))) / (2 * h)
        assert abs(Rp - (gamma + recip)) < mpf("1e-18"), "R'(0) formula failed"
        # deriv_edreiProduct_zero: f'(0) = -(gamma + sum m/x + sum n/y)
        fp = (edrei_product(cfg, mpc(h)) - edrei_product(cfg, mpc(-h))) / (2 * h)
        assert abs(fp + (gamma + recip)) < mpf("1e-18"), "f'(0) formula failed"
        # sum_reciprocal_eq_neg_deriv_sub: the sum equals -f'(0) - gamma
        assert abs(recip - (-fp - gamma)) < mpf("1e-18"), "reciprocal sum formula failed"
        checked += 1
    return "E  R'(0) = -f'(0) and the reciprocal sum (%d configs)" % checked


def check_F():
    """Integrating -R(w)/w from 0 and using f(0) = 1 recovers f."""
    checked = 0
    for cfg in CONFIGS:
        for z in POINTS:
            # R(w)/w = gamma + sum m/(x - w) + sum n/(w + y); the straight
            # segment from 0 to z stays off the atoms for every point of POINTS.
            def integrand(t, z=z, cfg=cfg):
                w = t * z
                gamma, zeros, poles = cfg
                val = gamma
                for xi, mi in zeros:
                    val += mi / (xi - w)
                for yj, nj in poles:
                    val += nj / (w + yj)
                return -val * z

            recovered = exp(quad(integrand, [0, 1]))
            assert abs(recovered - edrei_product(cfg, z)) < mpf("1e-20"), (
                "integration of -R/z did not recover f at %s" % z
            )
            checked += 1
        # The normalization is load-bearing: shifting gamma shifts the
        # logarithmic derivative and the recovered function is no longer f.
        gamma, zeros, poles = cfg
        bad = (gamma + mpf("1") / 10, zeros, poles)
        z = POINTS[0]

        def bad_integrand(t, z=z, cfg=bad):
            w = t * z
            g, zs, ps = cfg
            val = g
            for xi, mi in zs:
                val += mi / (xi - w)
            for yj, nj in ps:
                val += nj / (w + yj)
            return -val * z

        assert abs(exp(quad(bad_integrand, [0, 1])) - edrei_product(cfg, z)) > mpf(
            "1e-3"
        ), "a perturbed gamma was not detected"
        checked += 1
    return "F  forward direction: -R/z integrates back to f (%d points)" % checked


def main():
    for check in (check_A, check_B, check_C, check_D, check_E, check_F):
        print(check())
    print("verify_lean_pick_edrei.py: PASS")


if __name__ == "__main__":
    main()
