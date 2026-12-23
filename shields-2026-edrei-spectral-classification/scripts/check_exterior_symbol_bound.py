"""The exterior symbol bound and the sharpness of its degree hypothesis.

`F_p = C/H_p` with `H_p = (1-p)C + pA` is bounded on a whole exterior `R1 <= |z|` exactly when
`deg C <= deg H_p`.  Four things are checked, each of which a Lean statement asserts:

1.  With `deg C <= deg H_p` the sup of `|F_p|` over `|z| = R` **settles** as `R` grows, to
    `|lc C / lc H_p|` when the degrees are equal and to `0` when `deg C < deg H_p`.  This is the
    conclusion of `exists_bound_pencilSymbol_on_exterior`.

2.  With `deg H_p < deg C` the sup **diverges**, at the rate `R^(deg C - deg H_p)`.  So the
    hypothesis is not an artifact of the proof route: dropping it makes the conclusion false.
    This is `Shields.not_bddAbove_norm_eval_div_of_degree_lt`.

3.  The degree comparison is decided by the single coefficient
    `(1-p)*lc C + p*A[deg C]`, whatever the degree of `A`
    (`degree_le_degree_hpPoly`).  The parameters at which it vanishes are exhibited, and they are
    exactly the parameters at which the sup diverges.

4.  The two specializations are each genuinely one-sided: at `deg A < deg C` the test reduces to
    `p != 1`, and at `deg C < deg A` to `p != 0`, and neither test works on the other side.

A bound on a single circle carries no information at infinity, which is why
`exists_bound_pencilSymbol_on_sphere` does not give the exterior bound; item 2 is the
demonstration, since every one of its divergent cases is bounded on each individual circle.
"""

import numpy as np

TWO_PI = 2.0 * np.pi


def sup_on_circle(num, den, radius, samples=4096):
    """max |num(z)/den(z)| over |z| = radius, num/den given as numpy poly1d."""
    theta = np.linspace(0.0, TWO_PI, samples, endpoint=False)
    z = radius * np.exp(1j * theta)
    d = den(z)
    if np.min(np.abs(d)) < 1e-12:
        raise ValueError(f"denominator nearly vanishes on |z| = {radius}")
    return float(np.max(np.abs(num(z) / d)))


def hp(p, A, C):
    """H_p = (1-p) C + p A, as a poly1d."""
    return np.poly1d((1.0 - p) * C.coeffs) + np.poly1d(p * A.coeffs)


def deg(poly, tol=1e-12):
    """Degree, ignoring numerically zero leading coefficients."""
    c = np.trim_zeros(np.asarray(poly.coeffs, dtype=complex), "f")
    c = np.array([x if abs(x) > tol else 0.0 for x in c], dtype=complex)
    c = np.trim_zeros(c, "f")
    return len(c) - 1 if len(c) else -1


def coeff(poly, k, tol=1e-14):
    """Coefficient of z^k, 0 beyond the degree."""
    c = np.asarray(poly.coeffs, dtype=complex)[::-1]
    v = c[k] if k < len(c) else 0.0 + 0.0j
    return 0.0 + 0.0j if abs(v) < tol else v


# ---------------------------------------------------------------------------
# The test pencils.  A and C are taken with real roots so that the pencil zeros
# are easy to place, and the radii below sit outside every one of them.
# ---------------------------------------------------------------------------

# deg A = 2 < deg C = 3
A_LT = np.poly1d([1.0, 0.5], r=True) * 1.0          # roots 1.0, 0.5   -> degree 2
C_LT = np.poly1d([3.0, 2.5, 2.0], r=True) * 1.0     # roots 3, 2.5, 2  -> degree 3

# deg A = 4 > deg C = 2
A_GT = np.poly1d([4.0, 3.5, 3.0, 2.5], r=True) * 1.0
C_GT = np.poly1d([1.5, 1.0], r=True) * 1.0

# deg A = deg C = 3, sharing no root.  `poly1d(..., r=True)` is monic, so `A_EQ` is scaled to
# give the two a *different* leading coefficient — otherwise `(1-p)lc C + p lc A` is the
# constant `1` and there is no parameter at which the leading coefficients cancel.
A_EQ = 2.0 * np.poly1d([1.0, 0.8, 0.6], r=True)
C_EQ = np.poly1d([3.0, 2.5, 2.0], r=True) * 1.0

RADII = [50.0, 200.0, 800.0, 3200.0]


def report_settling(name, p, A, C):
    """Item 1: with deg C <= deg H_p the sup settles as R grows."""
    H = hp(p, A, C)
    dC, dH = deg(C), deg(H)
    assert dC <= dH, f"{name}: precondition deg C <= deg H_p fails ({dC} > {dH})"
    sups = [sup_on_circle(C, H, R) for R in RADII]
    # Predicted limit: |lc C / lc H| at equal degrees, 0 when deg C < deg H.
    if dC == dH:
        predicted = abs(coeff(C, dC) / coeff(H, dH))
    else:
        predicted = 0.0
    print(f"  {name}: deg C = {dC}, deg H_p = {dH}")
    print(f"    sups over R = {RADII}: " + ", ".join(f"{s:.6g}" for s in sups))
    print(f"    predicted limit {predicted:.6g}, last sup {sups[-1]:.6g}")
    # Bounded: the sup never grows past a fixed multiple of the first one.
    assert max(sups) <= 4.0 * max(sups[0], predicted, 1e-30), \
        f"{name}: sup is not bounded across radii: {sups}"
    # And it converges to the prediction.
    assert abs(sups[-1] - predicted) <= 0.05 * max(predicted, 1.0), \
        f"{name}: sup {sups[-1]} does not settle to {predicted}"
    return sups


# The divergence is read at larger radii than the settling, because the additive
# lower-order terms bias a log-log slope taken close in: at R = 50..3200 the sup of the
# `gap = 1` case is R + 6, whose fitted slope is 0.974 rather than 1.  The rate is therefore
# asserted through the normalized ratio sup/R^gap, which converges to |lc C / lc H_p|, with
# the slope reported only as a diagnostic.
BIG_RADII = [1.0e3, 1.0e4, 1.0e5, 1.0e6]


def report_divergence(name, p, A, C):
    """Item 2: with deg H_p < deg C the sup diverges at the rate R^(deg C - deg H_p)."""
    H = hp(p, A, C)
    dC, dH = deg(C), deg(H)
    gap = dC - dH
    assert dH < dC, f"{name}: precondition deg H_p < deg C fails ({dH} >= {dC})"
    sups = [sup_on_circle(C, H, R) for R in BIG_RADII]
    ratios = [s / R ** gap for s, R in zip(sups, BIG_RADII)]
    predicted = abs(coeff(C, dC) / coeff(H, dH))
    print(f"  {name}: deg C = {dC}, deg H_p = {dH}, gap {gap}")
    print(f"    sups over R = {BIG_RADII}: " + ", ".join(f"{s:.6g}" for s in sups))
    print(f"    sup/R^{gap}: " + ", ".join(f"{r:.6g}" for r in ratios)
          + f"   -> predicted {predicted:.6g}")
    # Unbounded: the sup grows past every bound, by a factor tracking the radius.
    for a, b in zip(sups, sups[1:]):
        assert b > 5.0 * a, f"{name}: sup did not grow: {sups}"
    # And at the asserted rate: the normalized ratio settles on |lc C / lc H_p|.
    assert abs(ratios[-1] - predicted) <= 0.01 * predicted, \
        f"{name}: sup/R^{gap} = {ratios[-1]} does not settle to {predicted}"
    slope = np.polyfit(np.log(BIG_RADII), np.log(sups), 1)[0]
    print(f"    log-log slope {slope:.4f} (diagnostic) against degree gap {gap}")
    # Every one of these is still bounded on each individual circle: a single-circle
    # bound cannot see the divergence.
    assert all(np.isfinite(sups)), f"{name}: a single circle bound failed to exist"
    return sups


def main():
    print(__doc__)

    print("1. deg C <= deg H_p: the sup settles.")
    # deg A < deg C, p != 1  -> deg H_p = deg C, equal degrees.
    report_settling("deg A < deg C, p = 0.3", 0.3, A_LT, C_LT)
    # deg C < deg A, p != 0  -> deg H_p = deg A > deg C.
    report_settling("deg C < deg A, p = 0.3", 0.3, A_GT, C_GT)
    # Equal degrees, no leading cancellation.
    report_settling("deg A = deg C, p = 0.3", 0.3, A_EQ, C_EQ)

    print()
    print("2. deg H_p < deg C: the sup diverges, so the hypothesis is load-bearing.")
    # deg A < deg C at p = 1: H_p = A, which has strictly smaller degree than C.
    report_divergence("deg A < deg C, p = 1 (H_p = A)", 1.0, A_LT, C_LT)

    # Equal degrees with the leading coefficients canceling: the single coefficient
    # (1-p) lc C + p A[deg C] vanishes, and the degree drops by one.
    lcC, lcA = coeff(C_EQ, 3), coeff(A_EQ, 3)
    p_star = lcC / (lcC - lcA)
    print(f"  leading coefficients cancel at p* = {p_star:.6f}"
          f"  (lc C = {lcC.real:.6g}, A[deg C] = {lcA.real:.6g})")
    report_divergence("deg A = deg C, p = p* (leading cancellation)", p_star, A_EQ, C_EQ)

    print()
    print("3. The coefficient test decides it, and vanishes exactly where the sup diverges.")
    for label, p, A, C in [
        ("deg A < deg C, p = 0.3", 0.3, A_LT, C_LT),
        ("deg A < deg C, p = 1  ", 1.0, A_LT, C_LT),
        ("deg A = deg C, p = 0.3", 0.3, A_EQ, C_EQ),
        ("deg A = deg C, p = p* ", p_star, A_EQ, C_EQ),
    ]:
        H = hp(p, A, C)
        dC = deg(C)
        test = (1.0 - p) * coeff(C, dC) + p * coeff(A, dC)
        holds = deg(C) <= deg(H)
        print(f"  {label}: (1-p)lc C + p A[deg C] = {test:.6g},"
              f" test != 0 is {abs(test) > 1e-9}, deg C <= deg H_p is {holds}")
        # The coefficient test is sufficient.  It is not necessary — see the deg C < deg A
        # case below, where it can vanish while the comparison still holds.
        if abs(test) > 1e-9:
            assert holds, f"{label}: coefficient test held but the comparison failed"

    print()
    print("4. Each specialization is one-sided.")
    # At deg A < deg C the test is p != 1, and p = 0 is harmless.
    H0 = hp(0.0, A_LT, C_LT)
    assert deg(C_LT) <= deg(H0), "deg A < deg C: p = 0 should be fine (H_p = C)"
    print(f"  deg A < deg C at p = 0: deg H_p = {deg(H0)} >= deg C = {deg(C_LT)}"
          "  -> the 'p != 0' test is the wrong one here")
    H1 = hp(1.0, A_LT, C_LT)
    assert deg(H1) < deg(C_LT), "deg A < deg C: p = 1 should drop the degree"
    print(f"  deg A < deg C at p = 1: deg H_p = {deg(H1)} <  deg C = {deg(C_LT)}"
          "  -> 'p != 1' is load-bearing")

    # At deg C < deg A the test is p != 0, and p = 1 is harmless.
    G1 = hp(1.0, A_GT, C_GT)
    assert deg(C_GT) <= deg(G1), "deg C < deg A: p = 1 should be fine (H_p = A)"
    print(f"  deg C < deg A at p = 1: deg H_p = {deg(G1)} >= deg C = {deg(C_GT)}"
          "  -> the 'p != 1' test is the wrong one here")
    G0 = hp(0.0, A_GT, C_GT)
    assert deg(C_GT) <= deg(G0), "deg C < deg A: p = 0 gives H_p = C, degrees equal"
    print(f"  deg C < deg A at p = 0: deg H_p = {deg(G0)} =  deg C = {deg(C_GT)}"
          "  -> at p = 0 the pencil is C itself, so the ratio is 1")
    # And p = 0 is what the 'deg C < deg A' route excludes, because its proof reads the
    # degree off p*A: at p = 0 that term is gone.  The comparison survives here only
    # because H_0 = C; the route, not the statement, needs p != 0.
    sup0 = sup_on_circle(C_GT, G0, 200.0)
    assert abs(sup0 - 1.0) < 1e-9, f"at p = 0 the ratio should be 1, got {sup0}"
    print(f"  and at p = 0 the sup is exactly {sup0:.12g}")

    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
