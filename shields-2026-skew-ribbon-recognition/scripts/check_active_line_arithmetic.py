r"""Is the weight line forced by the private ranges alone?

Paper section `sec:comparison`, label ph:matrix-powers.

For a private active pair `(g0, g1)` of a mixed landing the clock exponent of the entry satisfies
`(s - t) m = s + r + delta + t - g0 - g1`.  The weight line `g0 + g1 = r + s + t + delta` is `m = 0`.
This enumerates every parameter set with `0 <= t < s <= v < r`, `0 < w < r`, `w != v`,
`delta = v - w`, and `v < g, v < g - delta, g < r, g - delta < r` for both inputs, and records those
with `m` a nonzero integer.  Asserted: such parameter sets exist (so the private ranges and the phase
inequalities do not force `m = 0`), including with `g0 != g1` (the diagonal entry of a skew matrix
vanishes), and the smallest one is the one printed.  The statement needs a valuation argument or the
`p != 0` bridge; arithmetic alone does not close it.
"""
import itertools

R_MAX = 12


def main():
    sols = []
    for r in range(3, R_MAX + 1):
        for v in range(1, r):
            for w in range(1, r):
                if w == v:
                    continue
                d = v - w
                rng = [g for g in range(v + 1, r) if v < g - d < r]
                for t in range(0, v):
                    for s in range(t + 1, v + 1):
                        for g0, g1 in itertools.combinations_with_replacement(rng, 2):
                            x = s + r + d + t - g0 - g1
                            if x != 0 and x % (s - t) == 0:
                                sols.append((r, v, w, d, s, t, g0, g1, x // (s - t)))
    distinct = sorted(x for x in sols if x[6] != x[7])
    print('private parameter sets with m != 0:', len(sols), 'with g0 != g1:', len(distinct))
    print('smallest with g0 != g1 (r, v, w, delta, s, t, g0, g1, m):', distinct[0])
    assert distinct, 'the private ranges force m = 0 arithmetically'
    assert distinct[0] == (6, 1, 2, -1, 1, 0, 2, 3, 1)
    print('ALL PASS')


if __name__ == '__main__':
    main()
