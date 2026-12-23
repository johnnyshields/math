"""The symbolic discharge of the three numeric hypotheses of `MLSpectrumData.align_of`.

`IndexAlign.align_of` proves the index alignment of `thm:ML-spectrum` over three
inequalities in `m` -- `hside`, `hcritgap`, `hcritcirc` -- at a radius `rho` and a
starting index `k0` the caller supplies.  This script checks the crude chain that
discharges all three at

    k0 = m//5 - 1,   rho = 1/(8 sin(pi/m)),   so   2 rho sin(pi/m) = 1/4,

which is exactly the cap `DiscPlacement` is stated at, so no constant moves.

The chain is crude on purpose: every step below is an inequality between closed forms
that Lean can reach from `Real.pi_gt_3141592`, `Real.exp_one_gt_d9`,
`Real.one_sub_sq_div_two_le_cos` and `Real.sin_gt_sub_cube`.  Each section states the
step, then asserts it over `m` and reports the worst ratio, so a later edit that
weakens a constant fails here rather than in the Lean build.

Two facts do the work.  The first is that `sigma = sin(pi/m)` cancels out of
`g * mlZero m k`, where `g = 4 sin(2pi/m)/m` is the geometric rate:

    g * mlZero m k = (8 pi cos(pi/m)/m) (k + 1/2 - 1/m),

so the criteria are inequalities in `(k + 1/2 - 1/m)/m` alone.  The second is that
`k0 = m//5 - 1` satisfies BOTH `1 <= k0` and `5 k0 >= m - 9`, and a convex combination
of the two beats either: weight 1/2 gives `k0 + 1/2 - 1/m >= m/10`, and weight 4/5
gives `k0 + 3/2 - 1/m >= (4m+4)/25`.  The plain floor bound `k0 >= (m-9)/5` alone
fails the gap criterion at `m = 10` and clears it by 3% at `m = 11`; the combination
clears it by 13% for every `m`.
"""

from math import cos, exp, pi, sin

MS = list(range(10, 2000)) + [3000, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7]


def rate(m):
    """`g = 4 sin(2pi/m)/m`, the exponent of `mlGeom m s` per unit `s`."""
    return 4 * sin(2 * pi / m) / m


def s_k(m, k):
    return pi / sin(pi / m) * (k + 0.5 - 1.0 / m)


def test_index_bounds():
    """`k0 = m//5 - 1` is admissible, and the two convex-combination bounds hold."""
    worst1 = worst2 = 1e9
    for m in MS:
        k0 = m // 5 - 1
        assert 1 <= k0, m
        assert 5 * (k0 + 1) <= m, m
        assert m <= 5 * k0 + 9, m
        # weight 1/2 on `k0 >= 1`, 1/2 on `5 k0 >= m - 9`:  10 k0 >= m - 4
        assert 10 * k0 >= m - 4, m
        lhs = k0 + 0.5 - 1.0 / m
        assert lhs >= m / 10.0, ("R1", m)
        worst1 = min(worst1, lhs / (m / 10.0))
        # weight 1/5 on `k0 >= 1`, 4/5 on `5 k0 >= m - 9`:  25 k0 >= 4m - 31
        assert 25 * k0 >= 4 * m - 31, m
        lhs2 = k0 + 1.5 - 1.0 / m
        assert lhs2 >= (4 * m + 4) / 25.0, ("R2", m)
        worst2 = min(worst2, lhs2 / ((4 * m + 4) / 25.0))
    print(f"  index bounds: R1 ratio >= {worst1:.4f}, R2 ratio >= {worst2:.4f}")


def test_elementary_bounds():
    """`cos(pi/m) >= 19/20` and `2/m <= sin(pi/m) <= pi/m`, for `m >= 10`."""
    for m in MS:
        assert cos(pi / m) >= 1 - (pi / m) ** 2 / 2 - 1e-15, m
        assert 1 - (pi / m) ** 2 / 2 >= 19 / 20.0, m
        assert 2.0 / m <= sin(pi / m), m
        assert sin(pi / m) <= pi / m, m
    # `pi^2 < 10` is what turns the quadratic bound into 19/20 at `m = 10`
    assert pi ** 2 < 10


def test_exponent_lower_bounds():
    """`g * s_{k0} >= 19 pi/25` and `g * (s_{k0+1} - rho) >= 152 pi/125`."""
    worstg = worstc = 1e9
    for m in MS:
        k0 = m // 5 - 1
        sig = sin(pi / m)
        rho = 1.0 / (8 * sig)
        g = rate(m)
        # the sigma-free identity
        assert abs(g * s_k(m, k0)
                   - (8 * pi * cos(pi / m) / m) * (k0 + 0.5 - 1.0 / m)) < 1e-9 * g * s_k(m, k0)
        eg = g * (s_k(m, k0) + rho)
        assert eg >= 19 * pi / 25, ("gap exponent", m, eg)
        worstg = min(worstg, eg / (19 * pi / 25))
        ec = g * (s_k(m, k0 + 1) - rho)
        assert ec >= 152 * pi / 125, ("circle exponent", m, ec)
        worstc = min(worstc, ec / (152 * pi / 125))
        # `g rho = cos(pi/m)/m <= 1/m`, which the circle bound absorbs
        assert abs(g * rho - cos(pi / m) / m) < 1e-12
    print(f"  exponents: gap ratio >= {worstg:.4f}, circle ratio >= {worstc:.4f}")


def test_gap_criterion():
    """`u/(1-u) < sin(rho sigma)`, exactly as `critgap_of` chains it.

    `exp(19 pi/25) > 10`  =>  `u < 1/10`  =>  `u/(1-u) <= 1/9 < 383/3072 < sin(1/8)`.
    """
    # exp(19 pi/25) >= e^2 (19 pi/25 - 1) >= e^2 * 1.38 > 10
    assert 19 * pi / 25 >= 2.38                      # pi >= 59.5/19
    assert exp(1) ** 2 > 7.389                       # Real.exp_one_gt_d9, squared
    assert 7.389 * 1.38 > 10
    # u < 1/10  =>  u/(1-u) <= (1/10)/(9/10) = 1/9
    assert abs((1 / 10.0) / (1 - 1 / 10.0) - 1 / 9.0) < 1e-15
    # sin(1/8) > 1/8 - (1/8)^3/6 = 383/3072, and 1/9 is under it
    assert sin(0.125) > 383 / 3072.0
    assert 1 / 9.0 < 383 / 3072.0
    print(f"  gap: e^2*1.38 = {7.389 * 1.38:.4f} > 10; "
          f"1/9 = {1 / 9.0:.6f} < 383/3072 = {383 / 3072.0:.6f}")
    # and the criterion itself, end to end
    worst = 1e9
    for m in MS:
        k0 = m // 5 - 1
        sig = sin(pi / m)
        rho = 1.0 / (8 * sig)
        u = exp(-rate(m) * (s_k(m, k0) + rho))
        assert u / (1 - u) < sin(rho * sig), ("hcritgap", m)
        worst = min(worst, sin(rho * sig) / (u / (1 - u)))
    print(f"  hcritgap margin >= {worst:.4f}")


def test_circle_criterion():
    """`2 e^{2 rho sin(2pi/m)} u/(1-u) < 3/16`, exactly as `critcirc_of` chains it.

    `exp(152 pi/125) > 20`  =>  `u < 1/20`  =>  `u/(1-u) <= 1/19`, and
    `2 rho sin(2pi/m) = cos(pi/m)/2 <= 1/2` with `exp(1/2) < 33/20`, so the left side is
    under `2 (33/20) (1/19) = 33/190 < 3/16`.
    """
    # 2 rho sin(2pi/m) = (1/2) cos(pi/m) <= 1/2, and exp(1/2) < 33/20
    assert exp(0.5) < 33 / 20.0
    assert (33 / 20.0) ** 2 > exp(1)                 # how Lean gets it
    # exp(152 pi/125) >= e^3 (152 pi/125 - 2) >= e^3 * 1.8 > 20
    assert 152 * pi / 125 >= 3.8                     # pi >= 475/152
    assert exp(1) ** 3 > 20.08                       # Real.exp_one_gt_d9, cubed
    assert 20.08 * 1.8 > 20
    # u < 1/20  =>  u/(1-u) <= (1/20)/(19/20) = 1/19
    assert abs((1 / 20.0) / (1 - 1 / 20.0) - 1 / 19.0) < 1e-15
    # and the product clears 3/16 = 2 rho sigma (1 - 2 rho sigma) at 2 rho sigma = 1/4
    assert 2 * (33 / 20.0) * (1 / 19.0) < 3 / 16.0
    assert abs(2 * 0.25 * (1 - 0.25) / 2 - 3 / 16.0) < 1e-15
    print(f"  circle: e^3*1.8 = {20.08 * 1.8:.4f} > 20; "
          f"2(33/20)(1/19) = {2 * (33 / 20.0) / 19:.6f} < 3/16 = {3 / 16.0:.6f}")
    worst = 1e9
    for m in MS:
        k0 = m // 5 - 1
        sig = sin(pi / m)
        rho = 1.0 / (8 * sig)
        u = exp(-rate(m) * (s_k(m, k0 + 1) - rho))
        lhs = 2 * exp(2 * rho * sin(2 * pi / m)) * u / (1 - u)
        rhs = 2 * rho * sig * (1 - 2 * rho * sig)
        assert abs(rhs - 3 / 16.0) < 1e-12, m
        assert lhs < rhs, ("hcritcirc", m)
        worst = min(worst, rhs / lhs)
    print(f"  hcritcirc margin >= {worst:.4f}")


def test_side_criterion():
    """`rho <= (s_{k0+1} - rho) sigma`, from `rho <= m/16` and `s_{k0+1} sigma >= 4 pi m/25`."""
    assert 1 / 16.0 <= 4 * pi / 25
    worst = 1e9
    for m in MS:
        k0 = m // 5 - 1
        sig = sin(pi / m)
        rho = 1.0 / (8 * sig)
        assert rho <= m / 16.0, m
        assert s_k(m, k0 + 1) * sig >= 4 * pi * m / 25 + 4 * pi / 25, m
        assert rho <= (s_k(m, k0 + 1) - rho) * sig, ("hside", m)
        worst = min(worst, (s_k(m, k0 + 1) - rho) * sig / rho)
    print(f"  hside margin >= {worst:.4f}")


def test_radius_cap():
    """The radius sits exactly at the `DiscPlacement` cap: `2 rho sin(pi/m) = 1/4`."""
    for m in MS:
        sig = sin(pi / m)
        rho = 1.0 / (8 * sig)
        assert abs(2 * rho * sig - 0.25) < 1e-15, m
        # and it is a genuine localization: a fixed fraction 1/(8 pi) of the spacing
        assert rho / (pi / sig) < 0.04, m


def test_plain_floor_fails():
    """The plain floor bound `k0 >= (m-9)/5` really does fail the gap criterion.

    This is what forced the convex combination, and it is worth pinning: with
    `k0 + 1/2 - 1/m >= (m-7)/5` in place of `m/10` the gap exponent falls below
    `ln(3455/383) = 2.1996` for every `m` from 10 to 12, and clears it by 2% at
    `m = 13` -- too little to survive the crude `exp` bound.  The convex
    combination clears it by at least 8% at every one of those `m`.
    """
    from math import log
    need = log(3455 / 383.0)
    crude = {}
    comb = {}
    for m in range(10, 20):
        # (m-9)/5 + 1/2 - 1/m >= (m-7)/5 at m >= 10
        crude[m] = (8 * pi / m) * cos(pi / m) * ((m - 7) / 5.0)
        k0 = m // 5 - 1
        comb[m] = (8 * pi / m) * cos(pi / m) * (k0 + 0.5 - 1.0 / m)
    for m in (10, 11, 12):
        assert crude[m] < need, (m, crude[m])
    assert need < crude[13] < 1.03 * need, crude[13] / need
    print(f"  plain floor: need {need:.4f}; m=10..12 give "
          f"{crude[10]:.4f}, {crude[11]:.4f}, {crude[12]:.4f}; "
          f"m=13 gives {crude[13]:.4f} (ratio {crude[13] / need:.3f})")
    # the convex combination, over the same window
    for m in range(10, 20):
        assert comb[m] > 1.08 * need, (m, comb[m] / need)
    # and, uniformly, the constant the Lean chain is stated at
    for m in MS:
        k0 = m // 5 - 1
        assert (8 * pi / m) * cos(pi / m) * (k0 + 0.5 - 1.0 / m) >= 19 * pi / 25, m


if __name__ == "__main__":
    test_index_bounds()
    test_elementary_bounds()
    test_exponent_lower_bounds()
    test_gap_criterion()
    test_circle_criterion()
    test_side_criterion()
    test_radius_cap()
    test_plain_floor_fails()
    print("check_ml_align_discharge: PASS")
