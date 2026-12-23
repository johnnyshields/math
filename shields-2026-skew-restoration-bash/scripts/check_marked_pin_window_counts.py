"""Pin-window counts of placed primes at the literal equal-start entrances.

Paper section: `rs:equal-end-middle`, the same-prime branch of "The original middle-window
response".  Lean: `Exit/TwoTailSplitEqMarkedExtract.lean` (`marked_pair_sum_eq_source`,
`tts_marked_change_counts`).

For every literal equal-start entrance of the census of `check_same_prime_branches.py` (14
entrances, span 11, period 6, width 5, `M = 3` pins), and for each of the two readings of the
source (`F` and its half-turn), every irreducible block of the proper flags is a placed prime
`(start a, span k, Schur function)`.  For every prime class occurring and every span `b <= w` the
script counts the placed copies with start in the cap window `[1, w - b]`, in the first pin window
`[p, p + w - b]` and in the last pin window `[(M - 1) p, (M - 1) p + w - b]`, in both readings, and
asserts

 * reflection: the first-window count of the half-turn is the last-window count of `F`
   (`privatePlacedCount_rotate_eq`, instantiated at `a = p`, `w' = w`);
 * the equal source counts used by the pairing hypothesis of `tts_marked_change_counts`: the first
   pin window of `F` and of its half-turn carry the same number of copies of every prime;
 * the pin-window counts are constant over the interior pins;
 * every start of every prime of span `b` lies in the cap window `[1, w - b]`, or at or after `p`
   (no start in `(w - b, p)` at these entrances), so the cap count is the number of all starts below
   the first pin: `n` of the middle window is disjoint from the lead count `r`;
 * the same-prime entrances with `G != 0` (greatest nonzero index `b = 1`): the cap counts of the
   prime of span 1 are `(r_true, r_false) = (1, 0)` and `(0, 1)`, the first-window counts are 0, so
   the paired count `first + last = 2 n` holds with `n = 0`.

No Lean data is read.
"""
import itertools
import sys
from collections import Counter

import sympy as sp

from check_same_prime_branches import (N, P, M, build, entrance, analyse, compose, row, rotate,
                                       marks_at, skew, norm)
from check_slot_residual_cut import words
from check_equal_start_entrance import schur


def blocks(S):
    n, X, Y = words(S)
    R = [k for k in range(1, n) if X[k] == 1]
    C = [k for k in range(1, n) if Y[k] == 1]
    h = lambda k: sum(1 for c in C if c <= k) - sum(1 for r in R if r <= k)
    out, a = [], None
    for k in range(1, n):
        assert h(k) >= 0
        if h(k) > 0 and a is None:
            a = k
        if h(k) == 0 and a is not None:
            key = sp.srepr(schur([r - a for r in R if a <= r <= k], [c - a for c in C if a <= c <= k]))
            out.append((a, k - a, key))
            a = None
    return n, out


def count(bl, key, lo, hi):
    return sum(1 for a, b, kk in bl if kk == key and lo <= a <= hi)


def main():
    seen, entrances = set(), []
    for A in itertools.product((0, 1), repeat=N - 1):
        for B in itertools.product((0, 1), repeat=N - 1):
            E = build(A, B)
            if E is None or not skew(E):
                continue
            E = norm(E)
            if E in seen:
                continue
            seen.add(E)
            try:
                ms = marks_at(E, P)
            except AssertionError:
                continue
            for mk in ms:
                if mk.case != 'a' or not mk.W or mk.w != 5:
                    continue
                r = entrance(mk)
                if r is None:
                    continue
                cf, d, distinct, caps = r
                g = analyse(mk, caps, d)
                entrances.append((mk, cf, d, distinct, g))
    assert len(entrances) == 14
    stats = Counter()
    for mk, cf, d, distinct, g in entrances:
        p, w = mk.p, mk.w
        F = compose(row(M), mk)
        n, bf = blocks(F)
        _, bt = blocks(rotate(F))
        assert n == M * p + w
        keys = {(b, kk) for a, b, kk in bf + bt if 1 <= b <= w}
        for b, key in keys:
            ff = count(bf, key, p, p + w - b)       # first window, F (false reading)
            ft = count(bt, key, p, p + w - b)       # first window, half-turn (true reading)
            lf = count(bf, key, (M - 1) * p, (M - 1) * p + w - b)
            lt = count(bt, key, (M - 1) * p, (M - 1) * p + w - b)
            assert ft == lf and ff == lt, ('reflection', b)
            assert ff == ft, ('equal source counts', b, ff, ft)
            for j in range(1, M):
                assert count(bf, key, j * p, j * p + w - b) == ff
                assert count(bt, key, j * p, j * p + w - b) == ft
            cap_f, cap_t = count(bf, key, 1, w - b), count(bt, key, 1, w - b)
            for bl in (bf, bt):
                assert all(a <= w - b or a >= p for a2, b2, kk in bl if kk == key for a in [a2]), ('gap start', b)
            stats[('classes checked',)] += 1
            if ff > 0:
                # starts of both readings in [0, w - b] number cap_f + cap_t; a source list that has
                # `lead + mid` below the cutoff w - b, with `mid = n` copies of the pin window in each
                # reading, would need cap_f + cap_t + 2 n of them
                stats[('n > 0: (span, cap_f, cap_t, n), starts below w-b+1 = cap_f + cap_t < cap_f + cap_t + 2n',
                       b, cap_f, cap_t, ff)] += 1
            if ff > 0:
                stats[('class with first-window count > 0',)] += 1
            if g[1] != 0 and b == 1 and not distinct and not any(x != 0 for x in g[2:]):
                stats[('G != 0 entrance, span-1 prime: (r_true, r_false, n)', cap_t, cap_f, ff)] += 1
                assert (cap_t, cap_f) in ((1, 0), (0, 1)) and ff == 0
    for k, v in sorted(stats.items(), key=str):
        print(v, k)
    assert stats[('G != 0 entrance, span-1 prime: (r_true, r_false, n)', 1, 0, 0)] == 1
    assert stats[('G != 0 entrance, span-1 prime: (r_true, r_false, n)', 0, 1, 0)] == 1
    print('PASS')


if __name__ == '__main__':
    main()
