#!/usr/bin/env python3
"""thm:ML-spectrum, the index alignment for 3 <= m <= 9.

`NewtonBoundary/AlignDischarge.lean` proves the alignment for every m >= 10, where the
Hadamard-gap count of `InteriorCount` supplies the induction's base at k0 = floor(m/5) - 1.
That count needs 5(k0+1) <= m, so with k0 >= 1 it is silent below m = 10.

This script pins the second route to the base, which runs at k0 = 1 for every m in 3..9:

  * `exists_Phi_zero_unique` at the FIRST two-term zero, taken at the radius
    rho' = 1/(4 sin(pi/m)) that `firstEdge` is already stated at.  Its two threshold
    conditions are the only m-dependent content, and sin(pi/m) cancels out of both.
  * `firstEdge_lt_rpow_w_ge_three` (already proved, all m >= 3) puts every zero above
    mlZero(m,1) - rho', so the zero the disc contains is w_0 and no other.
  * that identification supplies `align_from`'s two inputs at k0 = 1, whose three
    criteria hold at rho = 1/(8 sin(pi/m)) for every m in 3..9.

Every inequality below is the one the Lean proves, including the crude bounds it goes
through -- so a failure here is a failure there.
"""
from mpmath import mp, mpf, pi, sin, cos, exp, log, sqrt, factorial

mp.dps = 40
MS = list(range(3, 10))


def sigma(m):
    return sin(pi / m)


def mlZero(m, j):
    return (pi / sigma(m)) * (j + mpf(1) / 2 - mpf(1) / m)


def mlGap(m):
    return cos(pi / m) - cos(3 * pi / m)


def mlGeom(m, s):
    return exp(-(4 * sin(2 * pi / m) * s / m))


def rho(m):
    """The alignment radius, as AlignDischarge takes it."""
    return 1 / (8 * sigma(m))


def rhoD(m):
    """The disc radius, which is the one `firstEdge` is stated at."""
    return 1 / (4 * sigma(m))


def firstEdge(m):
    return mlZero(m, 1) - rhoD(m)


fails = []


def chk(cond, label):
    if not cond:
        fails.append(label)
    return cond


def test_gap_identity():
    """mlGap m = 2 sin(2pi/m) sin(pi/m), so sigma cancels from mlGap * firstEdge."""
    for m in MS:
        assert abs(mlGap(m) - 2 * sin(2 * pi / m) * sigma(m)) < mpf(10) ** -30, m
        lhs = mlGap(m) * firstEdge(m)
        rhs = 2 * sin(2 * pi / m) * (pi * (mpf(3) / 2 - mpf(1) / m) - mpf(1) / 4)
        assert abs(lhs - rhs) < mpf(10) ** -25, m
    print("  mlGap * firstEdge = 2 sin(2pi/m) (pi(3/2 - 1/m) - 1/4): sigma cancels, m = 3..9")


def test_threshold_reduction():
    """The two thresholds of exists_Phi_zero_unique, at rho' = 1/(4 sigma)."""
    worst = None
    for m in MS:
        r, G = rhoD(m), mlGap(m) * firstEdge(m)
        # 4 rho' sigma = 1, so mlThreshold's log argument is pi(m-2)
        assert abs(4 * r * sigma(m) - 1) < mpf(10) ** -30, m
        chk(log(pi * (m - 2)) / mlGap(m) < firstEdge(m), f"mlThreshold m={m}")
        # 2 rho' sigma = 1/2, so the circle denominator is (1/2)(1/2) = 1/4
        chk(log(4 * (m - 2) * exp(2 * r)) / mlGap(m) < firstEdge(m),
            f"mlCircleThreshold m={m}")
        lhs = log(4 * (m - 2)) + 2 * r
        chk(lhs < G, f"circle sigma-free m={m}")
        ratio = G / lhs
        if worst is None or ratio < worst[1]:
            worst = (m, ratio)
    print(f"  thresholds clear for m = 3..9; tightest is the circle at m = {worst[0]}, "
          f"ratio {mp.nstr(worst[1], 5)}")


def sin_lb(m):
    """sin(pi/m) from below, off the cube bound with 3.14 < pi < 3.15."""
    return mpf(314) / 100 / m - (mpf(315) / 100 / m) ** 3 / 6


def cos_lb(m):
    """cos(pi/m) from below, off 1 - x^2/2 with pi^2/2 < 5."""
    return 1 - 5 / mpf(m) ** 2


def g_lb(m):
    """2 sin(2pi/m) (pi(3/2 - 1/m) - 1/4) from below, through the two bounds above."""
    return (2 * (2 * sin_lb(m) * cos_lb(m))
            * (mpf(314) / 100 * (mpf(3) / 2 - mpf(1) / m) - mpf(1) / 4))


def test_threshold_crude():
    """The crude chain: log(4(m-2)) + 2rho' < 17/5 + 1/(2 sin_lb m) < G_lb(m)."""
    # log(4(m-2)) < 17/5 for m <= 9, since 28 < e^3 * e^(2/5) and e^3 > 20.08,
    # e^(2/5) >= 1 + 2/5 + (2/5)^2/2 + (2/5)^3/6 = 1.4906...
    e04 = 1 + mpf(2) / 5 + (mpf(2) / 5) ** 2 / 2 + (mpf(2) / 5) ** 3 / 6
    assert e04 <= exp(mpf(2) / 5)
    assert 4 * (max(MS) - 2) < mpf("20.08") * e04 <= exp(mpf(17) / 5)
    worst = None
    for m in MS:
        assert sin_lb(m) < sigma(m) and cos_lb(m) < cos(pi / m), m
        assert g_lb(m) < mlGap(m) * firstEdge(m), m
        lhs = mpf(17) / 5 + 1 / (2 * sin_lb(m))
        assert log(4 * (m - 2)) + 2 * rhoD(m) < lhs, m
        chk(lhs < g_lb(m), f"crude circle m={m}")
        ratio = g_lb(m) / lhs
        if worst is None or ratio < worst[1]:
            worst = (m, ratio)
    print(f"  crude chain: 17/5 + 1/(2 sin_lb m) < G_lb(m); tightest m = {worst[0]}, "
          f"ratio {mp.nstr(worst[1], 5)}")


def test_no_zero_below_disc():
    """firstEdge^m < p2^{-m/2}: what MLPowerSum already proves, re-measured here."""
    worst = None
    for m in MS:
        e1 = factorial(m - 1) / factorial(2 * m - 1)
        e2 = factorial(m - 1) / factorial(3 * m - 1)
        bound = 1 / sqrt(e1 ** 2 - 2 * e2)
        chk(firstEdge(m) ** m < bound, f"p2 edge m={m}")
        ratio = bound / firstEdge(m) ** m
        if worst is None or ratio < worst[1]:
            worst = (m, ratio)
    short = [m for m in MS
             if not firstEdge(m) ** m < factorial(2 * m - 1) / factorial(m - 1)]
    print(f"  p2 edge holds for m = 3..9, tightest m = {worst[0]} "
          f"ratio {mp.nstr(worst[1], 5)}; e1 alone is short at m = {short}")


def test_align_criteria_k1():
    """hside, hcritgap, hcritcirc of align_from at k0 = 1, radius rho = 1/(8 sigma)."""
    worst = None
    for m in MS:
        r, sg = rho(m), sigma(m)
        s1, s2 = mlZero(m, 1), mlZero(m, 2)
        chk(r <= (s2 - r) * sg, f"hside m={m}")
        g = mlGeom(m, s1 + r)
        chk(g / (1 - g) < sin(r * sg), f"hcritgap m={m}")
        h = mlGeom(m, s2 - r)
        chk(2 * exp(2 * r * sin(2 * pi / m)) * (h / (1 - h))
            < 2 * r * sg * (1 - 2 * r * sg), f"hcritcirc m={m}")
        ratio = sin(r * sg) / (g / (1 - g))
        if worst is None or ratio < worst[1]:
            worst = (m, ratio)
    print(f"  criteria hold at k0 = 1 for m = 3..9; tightest is hcritgap at m = {worst[0]}, "
          f"ratio {mp.nstr(worst[1], 5)}")


def test_align_criteria_crude():
    """The sigma-free exponent, and the crude constant the Lean clears it with."""
    for m in MS:
        lhs = 4 * sin(2 * pi / m) * (mlZero(m, 1) + rho(m)) / m
        rhs = (cos(pi / m) / m) * (8 * pi * (mpf(3) / 2 - mpf(1) / m) + 1)
        assert abs(lhs - rhs) < mpf(10) ** -25, m
    for m in MS:
        lhs = 4 * sin(2 * pi / m) * (mlZero(m, 2) - rho(m)) / m
        rhs = (cos(pi / m) / m) * (8 * pi * (mpf(5) / 2 - mpf(1) / m) - 1)
        assert abs(lhs - rhs) < mpf(10) ** -25, m
    # both criteria are cleared by the single constant 3: exp 3 > 20 > 10, and
    # sin(1/8) > 383/3072 needs only exp E > 1 + 3072/383 = 9.02 for the gap
    worst = None
    for m in MS:
        gap_lb = cos_lb(m) / m * (8 * mpf(314) / 100 * (mpf(3) / 2 - mpf(1) / m) + 1)
        cir_lb = cos_lb(m) / m * (8 * mpf(314) / 100 * (mpf(5) / 2 - mpf(1) / m) - 1)
        assert gap_lb < 4 * sin(2 * pi / m) * (mlZero(m, 1) + rho(m)) / m, m
        assert cir_lb < 4 * sin(2 * pi / m) * (mlZero(m, 2) - rho(m)) / m, m
        chk(3 <= gap_lb, f"crude gap exponent m={m}")
        chk(3 <= cir_lb, f"crude circle exponent m={m}")
        for r in (gap_lb / 3, cir_lb / 3):
            if worst is None or r < worst[1]:
                worst = (m, r)
    assert log(1 + mpf(3072) / 383) < 3 and log(20) < 3 and 20 < exp(3)
    print(f"  crude exponents both clear 3 (gap needs log(1+3072/383) = "
          f"{mp.nstr(log(1 + mpf(3072)/383), 5)}, circle needs log 20 = "
          f"{mp.nstr(log(20), 5)}); tightest m = {worst[0]}, ratio {mp.nstr(worst[1], 5)}")


def test_disc_geometry():
    """rho' = 2 rho, so the disc identification hands align_from both inputs at k0 = 1."""
    for m in MS:
        r, rd = rho(m), rhoD(m)
        assert abs(rd - 2 * r) < mpf(10) ** -30, m
        # hupprev: w_0 < mlZero m 1 + rho' <= mlZero m 2 - rho, i.e. 3 rho <= spacing
        chk(mlZero(m, 1) + rd <= mlZero(m, 2) - r, f"hupprev room m={m}")
        # hlowprev: w_1 >= mlZero m 1 + rho' > mlZero m 1 + rho
        chk(r < rd, f"hlowprev room m={m}")
        chk(2 * rd * sigma(m) < 1, f"disc radius_sin m={m}")
    print("  rho' = 2 rho; 3 rho <= pi/sin(pi/m) gives hupprev, rho < rho' gives hlowprev")


def test_count_route_is_silent():
    """The Hadamard-gap count needs 5(k0+1) <= m, so it says nothing below m = 10."""
    for m in MS:
        chk(not any(k >= 1 and 5 * (k + 1) <= m for k in range(0, m + 1)),
            f"count silent m={m}")
    assert any(k >= 1 and 5 * (k + 1) <= 10 for k in range(0, 11))
    print("  the count route admits no k0 >= 1 for m <= 9, and admits k0 = 1 at m = 10")


for _t in (test_gap_identity, test_threshold_reduction, test_threshold_crude,
           test_no_zero_below_disc, test_align_criteria_k1, test_align_criteria_crude,
           test_disc_geometry, test_count_route_is_silent):
    _t()

if fails:
    raise SystemExit("check_ml_small_m_base: FAIL\n  " + "\n  ".join(fails))
print("check_ml_small_m_base: PASS")
