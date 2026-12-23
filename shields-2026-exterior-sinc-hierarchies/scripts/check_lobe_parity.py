"""Independent check of the rank placement behind `lem:staircase-boundary-pair`.

The Lean development proves that at a negative level `c` the solutions of `f(z) = c` of modulus
strictly below a radius `R` with `f(R) > c` are **even in number**, that at most two share a
modulus, and hence that a conjugate pair sits at ranks `(k, k+1)` with `k` odd -- the chain
`s_{k-1} < s_k = s_{k+1} < s_{k+2}` that `lem:bulk-two-channel` opens with.  This script measures
that on a concrete function of the paper's class.

The class matters, and a wrong choice is caught here rather than assumed away.  The paper's `f` is

    f(t) = e^{gamma t} prod_{n>=1} (1 - t/x_n),      x_n > 0,

with a **one-sided** zero set: the zeros are positive reals.  That one-sidedness is what circular
rigidity needs.  `sin(t)/t` looks like the obvious sinc-type test function and is not admissible --
its zeros are `+-n pi`, it is even, and a solution `z` therefore comes with `-z`, `conj z` and
`-conj z`, four points on one modulus circle.  Check 4 below fails on it, correctly.

The test function used instead is

    F(t) = prod_{n>=1} (1 - t/n^2) = sin(pi sqrt t) / (pi sqrt t),

entire in `t` (the square roots cancel, `sin w / w` being even), with `F(0) = 1` and simple zeros
at `t = n^2`, all positive.  Four things are checked:

1. `F > 0` below the first zero, so a negative level has no solution there and every real solution
   sits strictly inside a gap `(n^2, (n+1)^2)` -- `lpReal_pos_of_lt_head`,
   `exists_gap_of_neg_level`;
2. each gap the level reaches is crossed **exactly twice**, the crossings straddle the gap's
   critical point, and `F` stays strictly below the level between them, so a radius where `F > c`
   cannot separate a lobe pair -- `LobeData.lpReal_lt_of_between`, `LobeData.lt_iff_lt_of_gt`;
3. the count of solutions of modulus below `R` is even wherever `F(R) > c` --
   `FactoredOn.even_card_lt_radius`;
4. the placement -- `FactoredOn.conj_pair_placement`.  The solutions in a disk are located by
   Newton from a grid and their number checked against the argument principle, so completeness is
   verified rather than assumed; then at most two share a modulus, and the count strictly inside a
   tie's circle is even, putting every tie at ranks `(odd, even)`.
"""

import mpmath as mp

mp.mp.dps = 25


def F(t):
    """prod_{n>=1} (1 - t/n^2) = sin(pi sqrt t)/(pi sqrt t), extended by 1 at the origin."""
    if t == 0:
        return mp.mpf(1)
    w = mp.pi * mp.sqrt(mp.mpc(t))
    val = mp.sin(w) / w
    if isinstance(t, mp.mpc):
        return val
    return val.real


def zeros(n):
    """The first `n` zeros, `x_j = (j+1)^2`."""
    return [mp.mpf((j + 1) ** 2) for j in range(n)]


def critical_point(a, b):
    """The unique critical point of F in the gap (a, b)."""
    return mp.findroot(lambda t: mp.diff(F, t), (a + b) / 2)


def crossings_in_gap(a, b, c):
    """The solutions of F(t) = c strictly inside (a, b), bracketed off the critical point."""
    tau = critical_point(a, b)
    v = F(tau)
    if not (min(0, v) < c < max(0, v)):
        return None
    lo = mp.findroot(lambda t: F(t) - c, (a, tau), solver="bisect",
                     tol=mp.mpf(10) ** (-22), maxsteps=300)
    hi = mp.findroot(lambda t: F(t) - c, (tau, b), solver="bisect",
                     tol=mp.mpf(10) ** (-22), maxsteps=300)
    return lo, tau, hi


def check_gaps_and_lobes(c, ngaps=8):
    """Checks 1 and 2."""
    x = zeros(ngaps + 1)

    # Nothing below the first zero: F > 0 there, on both sides of the origin.
    below = [mp.mpf(i) / 60 * x[0] for i in range(1, 60)] + [mp.mpf(-i) for i in range(1, 30)]
    assert all(F(t) > 0 for t in below), "F must be positive below its first zero"
    assert abs(F(0) - 1) < mp.mpf(10) ** (-20)

    lobes = []
    for j in range(ngaps):
        a, b = x[j], x[j + 1]
        found = crossings_in_gap(a, b, c)
        if found is None:
            continue
        lo, tau, hi = found
        assert a < lo < tau < hi < b, f"gap {j}: crossings must straddle the critical point"
        assert abs(F(lo) - c) < mp.mpf(10) ** (-16)
        assert abs(F(hi) - c) < mp.mpf(10) ** (-16)
        # The level is undershot strictly between the crossings.
        for s in [lo + (hi - lo) * mp.mpf(i) / 20 for i in range(1, 20)]:
            assert F(s) < c, f"gap {j}: F must stay below the level between the crossings"
        # Exactly two sign changes of F - c across the gap: no third crossing.
        grid = [a + (b - a) * mp.mpf(i) / 400 for i in range(401)]
        vals = [F(s) - c for s in grid]
        changes = sum(1 for u, v in zip(vals, vals[1:]) if u * v < 0)
        assert changes == 2, f"gap {j}: {changes} sign changes, expected exactly 2"
        lobes.append((j, lo, hi))
    return lobes


def count_solutions_in_disk(c, R):
    """Solutions of F(t) = c with |t| < R, by the argument principle.  F(0) - c != 0, so there is
    no spurious zero at the origin to discount."""
    g = lambda t: F(t) - c

    def integrand(theta):
        t = R * mp.expj(theta)
        return mp.diff(g, t) / g(t) * mp.j * t

    n = mp.quad(integrand, [0, 2 * mp.pi]) / (2 * mp.pi * mp.j)
    m = int(mp.nint(n.real))
    assert abs(n - m) < mp.mpf(1) / 100, f"argument principle did not return an integer: {n}"
    return m


def check_parity(c, radii):
    """Check 3: the enclosed count is even at every radius where F(R) > c."""
    results = []
    for R in radii:
        fr = F(R)
        if not fr > c:
            continue
        count = count_solutions_in_disk(c, R)
        assert count % 2 == 0, f"R = {mp.nstr(R, 8)}: enclosed count {count} is odd"
        results.append((R, fr, count))
    return results


def solutions_in_disk(c, R, step):
    """All solutions of F(t) = c with |t| < R, by Newton from a grid, deduplicated."""
    g = lambda t: F(t) - c
    found = []
    n = int(mp.floor(R / step))
    starts = [mp.mpc(i * step, j * step) for i in range(-n, n + 1) for j in range(-n, n + 1)]
    for t0 in starts:
        try:
            t = mp.findroot(g, t0, maxsteps=100)
        except Exception:
            continue
        if abs(t) >= R or abs(g(t)) > mp.mpf(10) ** (-15):
            continue
        if not any(abs(t - w) < mp.mpf(10) ** (-8) for w in found):
            found.append(t)
    return found


def check_placement(c, R, step):
    """Check 4: at most two per modulus, and an even count strictly inside every tie."""
    roots = solutions_in_disk(c, R, step)
    expected = count_solutions_in_disk(c, R)
    assert len(roots) == expected, (
        f"located {len(roots)} solutions inside R = {mp.nstr(R, 6)}, "
        f"argument principle says {expected}")
    tol = mp.mpf(10) ** (-7)
    moduli = sorted(abs(t) for t in roots)
    ties = []
    for m in moduli:
        same = [w for w in moduli if abs(w - m) < tol]
        assert len(same) <= 2, (
            f"modulus {mp.nstr(m, 10)} carries {len(same)} solutions; circular rigidity fails, so "
            f"the test function is not of the paper's one-sided class")
        if len(same) == 2 and not any(abs(m - u) < tol for u in ties):
            ties.append(m)
    ranks = []
    for m in ties:
        below = sum(1 for w in moduli if w < m - tol)
        assert below % 2 == 0, (
            f"tie at modulus {mp.nstr(m, 10)} has {below} solutions strictly inside (odd)")
        # A tie is a conjugate pair: both members nonreal, and each the other's conjugate.
        members = [t for t in roots if abs(abs(t) - m) < tol]
        assert len(members) == 2
        z, w = members
        assert abs(z.imag) > tol and abs(w.imag) > tol, (
            f"tie at modulus {mp.nstr(m, 10)} is not a nonreal pair")
        assert abs(mp.conj(z) - w) < mp.mpf(10) ** (-8), (
            f"tie at modulus {mp.nstr(m, 10)} is not a conjugate pair")
        ranks.append((m, below + 1))
    return len(roots), ranks


def main():
    tie_total = 0
    for c in [mp.mpf(-1) / 20, mp.mpf(-1) / 10, mp.mpf(-1) / 5]:
        print(f"level c = {mp.nstr(c, 6)}")
        lobes = check_gaps_and_lobes(c)
        print(f"  {len(lobes)} gaps reached; every real solution sits strictly inside a gap,")
        print("  each reached gap crossed exactly twice with F < c between the crossings")
        for j, lo, hi in lobes[:3]:
            print(f"    gap ({(j + 1) ** 2}, {(j + 2) ** 2}): "
                  f"crossings {mp.nstr(lo, 10)}, {mp.nstr(hi, 10)}")

        radii = [mp.mpf(r) for r in [1, 3, 7, 13, 22, 33, 46]]
        rows = check_parity(c, [R for R in radii if F(R) > c])
        for R, fr, count in rows:
            print(f"    R = {mp.nstr(R, 6):>7}  F(R) = {mp.nstr(fr, 8):>12}  "
                  f"enclosed = {count} (even)")
        assert rows, "no admissible radius was tested"

        R = mp.mpf(46)
        total, ranks = check_placement(c, R, step=mp.mpf(4))
        tie_total += len(ranks)
        print(f"    placement at R = {mp.nstr(R, 4)}: {total} solutions located, matching the "
              f"argument principle;")
        if ranks:
            for m, k in ranks:
                assert k % 2 == 1
                print(f"      conjugate pair at modulus {mp.nstr(m, 10)}: "
                      f"ranks ({k}, {k + 1}), k odd")
        else:
            print("      no equal-modulus tie at this level: every solution is real")
        print()

    assert tie_total > 0, "no conjugate pair was exercised; the placement check ran vacuous"
    print(f"{tie_total} conjugate pairs exercised, every one at ranks (odd, even)")
    print("PASS check_lobe_parity")


if __name__ == "__main__":
    main()
