"""Uniform simplicity, and what the continuous-selection hypothesis actually costs.

A residue at a simple root of the pencil `H_p = (1-p)C + pA` carries `1/H_p'(zeta)`, so bounding
it uniformly over a set of parameters needs a *lower* bound on `|H_p'(zeta(p))|` there.  Three
things are checked, matching three Lean statements:

1.  `AndreiefRep.exists_lower_bound_derivative_hpPoly` — on a compact set of parameters carrying a
    continuous root selection that is simple at every point, `|H_p'(zeta(p))|` has a positive
    minimum.  Checked as an extreme-value claim rather than an assumption: the minimum over a grid
    is *stable under refinement*, so the infimum is positive rather than merely the grid values.

2.  `MixedRatio.exists_bound_rootResidue_uniform` — the residue modulus itself is then bounded by
    one constant over the whole set and over every exponent `j <= J`.  Also checked stable under
    refinement.

3.  The hypothesis is **not idle**, and the way it fails is the point.  Approaching a parameter at
    which two roots collide, `|H_p'(zeta(p))| -> 0` like `sqrt|p - p*|`, so the residue diverges
    like `1/sqrt|p - p*|` and no uniform bound exists on a set whose closure meets the collision.
    What breaks first is not the bound but the *selection*: at the collision no continuous choice
    of an individual root exists, which is why the Lean statement is empty there rather than false.

Test pencil: `A = z^2`, `C = (z-1)(z-3)`, so `H_p = z^2 - 4(1-p)z + 3(1-p)` with discriminant
`4(1-p)(4(1-p)-3)`.  The roots collide at `p* = 1/4` (double root `3/2`) and at `p = 1`, where the
degree also drops.  Everything below runs on parameter sets chosen relative to `p* = 1/4`.
"""

import numpy as np

TWO_PI = 2.0 * np.pi

A_COEFFS = np.array([1.0, 0.0, 0.0])          # z^2
C_COEFFS = np.array([1.0, -4.0, 3.0])         # z^2 - 4z + 3 = (z-1)(z-3)
P_STAR = 0.25                                  # the collision
J_MAX = 4                                      # exponents 0..J_MAX
M_EXP = -3                                     # the m = -n-k of the application


def hp_coeffs(p):
    """H_p = (1-p) C + p A, highest degree first."""
    return (1.0 - p) * C_COEFFS + p * A_COEFFS


def hp_deriv_coeffs(p):
    return np.polyder(hp_coeffs(p))


def branch_root(p, previous):
    """The root of H_p nearest `previous` — a continuous selection while roots stay apart."""
    rts = np.roots(hp_coeffs(p))
    return rts[np.argmin(np.abs(rts - previous))]


def selection_on(ps, seed):
    """Track one root continuously along the parameter list `ps`, starting from `seed`."""
    out, prev = [], seed
    for p in ps:
        z = branch_root(p, prev)
        out.append(z)
        prev = z
    return np.array(out)


def deriv_at(p, z):
    return np.polyval(hp_deriv_coeffs(p), z)


def residue_modulus(p, z, j, m):
    """|2*pi*i * z^j * (z^m * C(z) / H_p'(z))|."""
    return TWO_PI * abs(z) ** j * abs(z) ** m * abs(np.polyval(C_COEFFS, z)) / abs(deriv_at(p, z))


def min_deriv_and_sup_residue(lo, hi, n):
    """Over a grid of n points on [lo, hi]: min |H_p'(zeta)| and max residue over j <= J_MAX."""
    ps = np.linspace(lo, hi, n)
    seed = np.roots(hp_coeffs(lo))[0]
    zs = selection_on(ps, seed)
    mins = min(abs(deriv_at(p, z)) for p, z in zip(ps, zs))
    sup = max(residue_modulus(p, z, j, M_EXP)
              for p, z in zip(ps, zs) for j in range(J_MAX + 1))
    return mins, sup, ps, zs


def main():
    print(__doc__)

    # ---------------------------------------------------------------- item 1 & 2
    LO, HI = 0.40, 0.80          # compact, comfortably clear of p* = 1/4 and of p = 1
    print(f"1-2. Compact parameter set [{LO}, {HI}], clear of p* = {P_STAR} and of p = 1.")
    prev_min = prev_sup = None
    for n in (51, 201, 801, 3201):
        dmin, sup, ps, zs = min_deriv_and_sup_residue(LO, HI, n)
        print(f"  n = {n:5d}:  min |H_p'(zeta)| = {dmin:.10f}   sup residue = {sup:.8f}")
        if prev_min is not None:
            # Stability under refinement is what makes these a genuine min/sup rather
            # than an artifact of the grid.
            assert abs(dmin - prev_min) < 1e-4 * max(prev_min, 1.0), \
                f"min |H_p'| not stable under refinement: {prev_min} -> {dmin}"
            assert abs(sup - prev_sup) < 1e-3 * max(prev_sup, 1.0), \
                f"sup residue not stable under refinement: {prev_sup} -> {sup}"
        prev_min, prev_sup = dmin, sup
    assert prev_min > 0.0, "the minimum of |H_p'(zeta)| must be strictly positive"
    print(f"  -> positive minimum {prev_min:.10f}, so uniform simplicity holds on the set;")
    print(f"     one constant {prev_sup:.8f} bounds the residue over every p and every j <= {J_MAX}.")

    # The selection really is continuous here: consecutive roots move by O(1/n).
    _, _, ps, zs = min_deriv_and_sup_residue(LO, HI, 801)
    jumps = np.abs(np.diff(zs))
    assert jumps.max() < 1e-2, f"root selection jumped by {jumps.max()}, not continuous"
    print(f"     selection is continuous: largest consecutive step {jumps.max():.3e}")

    # ---------------------------------------------------------------- item 3
    print()
    print("3. Approaching the collision: the bound fails, and the selection fails first.")
    # H_p has a double root exactly at p*; check that first.
    disc = np.polyval(hp_coeffs(P_STAR), 1.5)
    dder = deriv_at(P_STAR, 1.5)
    print(f"  at p* = {P_STAR}: H_p*(3/2) = {disc:.3e}, H_p*'(3/2) = {dder:.3e}"
          "  -> 3/2 is a double root")
    assert abs(disc) < 1e-12 and abs(dder) < 1e-12, "3/2 should be a double root at p*"

    print(f"  |H_p'(zeta)| and the residue as p -> p* from above:")
    rows = []
    for delta in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
        p = P_STAR + delta
        rts = np.roots(hp_coeffs(p))
        z = rts[np.argmin(np.abs(rts - 1.5))]        # the root approaching the collision
        d = abs(deriv_at(p, z))
        res = residue_modulus(p, z, 0, M_EXP)
        rows.append((delta, d, res, d / np.sqrt(delta), res * np.sqrt(delta)))
        print(f"    delta = {delta:.0e}:  |H_p'| = {d:.6e}   residue = {res:.6e}"
              f"   |H_p'|/sqrt(delta) = {d/np.sqrt(delta):.6f}"
              f"   residue*sqrt(delta) = {res*np.sqrt(delta):.6f}")

    # |H_p'| vanishes like sqrt(delta) and the residue diverges like 1/sqrt(delta):
    # both normalized columns settle.
    dnorm = [r[3] for r in rows]
    rnorm = [r[4] for r in rows]
    assert abs(dnorm[-1] - dnorm[-2]) < 0.01 * dnorm[-1], \
        f"|H_p'|/sqrt(delta) did not settle: {dnorm}"
    assert abs(rnorm[-1] - rnorm[-2]) < 0.01 * rnorm[-1], \
        f"residue*sqrt(delta) did not settle: {rnorm}"
    # The growth factor is set by the rate, not chosen: delta shrinks by 10^4 across the table
    # and the residue goes like 1/sqrt(delta), so the factor is sqrt(10^4) = 100.
    growth = rows[-1][2] / rows[0][2]
    expected = np.sqrt(rows[0][0] / rows[-1][0])
    assert abs(growth - expected) < 0.1 * expected, \
        f"residue grew by {growth}, expected about {expected} at the 1/sqrt rate"
    print(f"  residue grew by a factor {growth:.2f} over four decades of delta,"
          f" against {expected:.0f} predicted by the 1/sqrt(delta) rate")
    print(f"  -> |H_p'| ~ {dnorm[-1]:.4f}*sqrt(delta) and residue ~ {rnorm[-1]:.4f}/sqrt(delta),")
    print("     so no uniform bound exists on a set whose closure contains p*.")

    # And the selection is what breaks first: the two colliding roots are themselves
    # separated by only O(sqrt(delta)), so "which root" stops being well defined.
    print()
    print("  The selection fails before the bound does — the two roots are O(sqrt(delta)) apart:")
    for delta in (1e-2, 1e-4, 1e-6):
        p = P_STAR + delta
        rts = np.roots(hp_coeffs(p))
        sep = abs(rts[0] - rts[1])
        print(f"    delta = {delta:.0e}:  root separation = {sep:.6e}"
              f"   sep/sqrt(delta) = {sep/np.sqrt(delta):.6f}")
    p = P_STAR + 1e-6
    rts = np.roots(hp_coeffs(p))
    sep = abs(rts[0] - rts[1])
    assert sep / np.sqrt(1e-6) > 1.0 and sep < 1e-2, \
        f"expected sqrt-scale separation, got {sep}"
    print("     A continuous choice of an *individual* root therefore does not extend through")
    print("     p*, which is why the Lean hypothesis is a restriction on the selection rather")
    print("     than an extra analytic assumption.")

    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
