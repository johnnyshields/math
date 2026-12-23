"""Independent check of the geometric ratio of `eq:exterior-determinant-asymptotic`.

The asymptotic's error is bounded by `K q^n` with

    q = (s/s0)^k (s0/R),

where `s0` and `s` are the cluster's extreme moduli, `k` its size, and `R` the gap radius.  The
Lean development (`ExtSinc.ClusterRatio`) proves three things about it, all checked here:

1. **`q < 1` iff `(s/s0)^k < R/s0`** -- the gap enters only through its reciprocal, so the whole
   content of the condition is a bound on the spread raised to the cluster size
   (`ratio_lt_one_iff`);
2. **an annulus decides it by monotonicity** -- a cluster confined to `sigma <= |a_i| <= tau` has
   `q <= (tau/sigma)^k (tau/R)`, so a ratio below `1` for the annulus is one for the cluster
   (`ratio_lt_one_of_confined`);
3. **a cluster on one circle of radius `m < R` always admits such an annulus**, explicitly
   `sigma = m/c`, `tau = mc` with `c^(2k+1) < R/m` (`exists_confining_radii`).

The third is the one worth measuring rather than reading: the exponent `2k+1` forces `c` toward
`1` as the cluster grows, so the construction has to be checked to still succeed at large `k`.  It
is exercised up to `k = 40`, and the resulting annulus is confirmed to satisfy the second point's
inequality and to contain the circle strictly.

The sharpness of point 1 is checked too, at parameters straddling the boundary: at
`(s/s0)^k = R/s0` exactly, `q = 1`, so the condition is an equality boundary and not a slack one.
"""

import mpmath as mp

mp.mp.dps = 40


def q_of(s0, s, R, k):
    """The asymptotic's geometric ratio."""
    return (s / s0) ** k * (s0 / R)


def check_equivalence():
    """Point 1: `q < 1` iff `(s/s0)^k < R/s0`, including at the boundary."""
    cases = []
    for s0 in [mp.mpf(1) / 2, mp.mpf(1), mp.mpf(3)]:
        for R in [s0 * mp.mpf(11) / 10, s0 * 2, s0 * 10]:
            for k in [1, 2, 3, 5, 8, 13]:
                for spread in [mp.mpf(1), mp.mpf(101) / 100, mp.mpf(6) / 5, mp.mpf(2)]:
                    s = s0 * spread
                    q = q_of(s0, s, R, k)
                    lhs = q < 1
                    rhs = (s / s0) ** k < R / s0
                    assert lhs == rhs, (
                        f"equivalence fails at s0={mp.nstr(s0, 6)}, spread={mp.nstr(spread, 6)}, "
                        f"R={mp.nstr(R, 6)}, k={k}: q={mp.nstr(q, 12)}")
                    cases.append((s0, s, R, k, q, lhs))
    both = sum(1 for *_, ok in cases if ok)
    assert 0 < both < len(cases), "the sweep must produce both verdicts, not one of them"
    return len(cases), both


def check_boundary():
    """Point 1 is an equality boundary: `(s/s0)^k = R/s0` gives exactly `q = 1`."""
    for s0, R, k in [(mp.mpf(1), mp.mpf(2), 3), (mp.mpf(3), mp.mpf(7), 5),
                     (mp.mpf(1) / 4, mp.mpf(9) / 4, 2)]:
        spread = (R / s0) ** (mp.mpf(1) / k)
        s = s0 * spread
        q = q_of(s0, s, R, k)
        assert abs(q - 1) < mp.mpf(10) ** (-30), (
            f"boundary: q = {mp.nstr(q, 20)}, expected 1")
        # A hair either side flips the verdict.
        assert q_of(s0, s * (1 - mp.mpf(10) ** (-10)), R, k) < 1
        assert q_of(s0, s * (1 + mp.mpf(10) ** (-10)), R, k) > 1


def check_monotonicity():
    """Point 2: confinement bounds `q` by the annulus's own ratio."""
    worst = mp.mpf(0)
    for sigma, tau, R, k in [(mp.mpf(1), mp.mpf(11) / 10, mp.mpf(3), 4),
                             (mp.mpf(2), mp.mpf(21) / 10, mp.mpf(5), 7),
                             (mp.mpf(1) / 2, mp.mpf(51) / 100, mp.mpf(4), 12)]:
        annulus = (tau / sigma) ** k * (tau / R)
        for i in range(1, 20):
            for j in range(i, 20):
                s0 = sigma + (tau - sigma) * mp.mpf(i) / 20
                s = sigma + (tau - sigma) * mp.mpf(j) / 20
                q = q_of(s0, s, R, k)
                assert q <= annulus + mp.mpf(10) ** (-30), (
                    f"confinement fails: q = {mp.nstr(q, 12)} exceeds "
                    f"annulus ratio {mp.nstr(annulus, 12)}")
                worst = max(worst, q / annulus)
    assert worst > mp.mpf(1) / 2, "the bound was never approached; the sweep is not exercising it"
    return worst


def check_construction(ks):
    """Point 3: the explicit annulus `m/c <= |a| <= mc` with `c^(2k+1) < R/m`."""
    rows = []
    for m, R in [(mp.mpf(1), mp.mpf(2)), (mp.mpf(3), mp.mpf(31) / 10),
                 (mp.mpf(1) / 10, mp.mpf(1))]:
        for k in ks:
            # The Lean proof takes any c > 1 with c^(2k+1) < R/m; the extremal one is the root.
            c_max = (R / m) ** (mp.mpf(1) / (2 * k + 1))
            c = 1 + (c_max - 1) / 2
            assert c > 1, f"m={mp.nstr(m, 6)}, k={k}: no admissible base above 1"
            assert c ** (2 * k + 1) < R / m
            sigma, tau = m / c, m * c
            assert 0 < sigma < m < tau, "the annulus must contain the circle strictly"
            assert tau <= R, f"m={mp.nstr(m, 6)}, k={k}: tau = {mp.nstr(tau, 12)} exceeds R"
            ratio = (tau / sigma) ** k * (tau / R)
            assert ratio < 1, (
                f"m={mp.nstr(m, 6)}, k={k}: annulus ratio {mp.nstr(ratio, 12)} is not below 1")
            rows.append((m, R, k, c, ratio))
    return rows


def main():
    n, both = check_equivalence()
    print(f"equivalence q < 1  <->  (s/s0)^k < R/s0: {n} parameter points, "
          f"{both} below 1 and {n - both} not")

    check_boundary()
    print("boundary (s/s0)^k = R/s0 gives q = 1 exactly, and flips either side of it")

    worst = check_monotonicity()
    print(f"confinement bounds q by the annulus ratio at every interior pair; "
          f"the bound is approached to within a factor {mp.nstr(worst, 6)}")

    ks = [1, 2, 3, 5, 8, 13, 21, 40]
    rows = check_construction(ks)
    print(f"the explicit annulus exists at every cluster size tested (k up to {max(ks)}):")
    for m, R, k, c, ratio in rows[:4]:
        print(f"  m = {mp.nstr(m, 6):>8}, R = {mp.nstr(R, 6):>8}, k = {k:>2}: "
              f"c = {mp.nstr(c, 12)}, annulus ratio = {mp.nstr(ratio, 10)}")
    tight = [r for r in rows if r[2] == max(ks)]
    for m, R, k, c, ratio in tight[:1]:
        print(f"  at k = {k} the base has closed to c = {mp.nstr(c, 12)}, "
              f"and the annulus ratio is still {mp.nstr(ratio, 10)}")

    print("PASS check_cluster_ratio")


if __name__ == "__main__":
    main()
