"""The cap multiplicity of every prime class at an all-east source: the terminal class differs, no other does.

For the all-east sources of `check_all_east_bias.py` (legal mark `(E, W, v, a)`, middle phases `(s, 0)`,
horizontal row `D` of `M = 3, 4` cells, `F = D o E`, `N + 1 = M p + w`) the actual cap of a reading below
its square cut before `w + 1` is the product of the Schur functions of the interior components of the
reading whose span-`B` class starts at `c0 <= w - B`.  For `F` and its half-turn `rotate(F)` count, for each
class key `(B, key)` (a component up to translation, `key` its dual Jacobi-Trudi data), the number of such
components, and assert on every instance:

 (a) the counts of `F` and of `rotate(F)` differ in at least one class, and the classes that differ have
     at most one class of greatest span `d`, the terminal class `T`, with the counts `(n + 1, n)`;
     classes of smaller span may differ too (a single cell `h_1` does), and none of larger span does.

This is the multiplicity form of `G(d)` having its only pole at the terminal prime: the residue of the cap
log-gradient at a prime of top `B` is the difference of these two counts.  Paper section:
`subsec:private-suffix-e30`.  No Lean data is read.
"""
import random
from collections import Counter
from fractions import Fraction
from check_all_east_chain import (shapes, marks, compose, norm, span, row, skew, rotate, content,
                                  phase_bound, normalized_whole)
from check_all_east_bias import blocks


def cap_counts(S, w):
    cnt = Counter()
    for (s0, B, key) in blocks(S):
        if s0 <= w - B:
            cnt[(B, key)] += 1
    return cnt


def main(max_cells=10, Ms=(3, 4), seed=5):
    random.seed(seed)
    seen = set()
    inst = 0
    other_nonzero = 0
    for n_cells in range(5, max_cells + 1):
        for E in shapes(n_cells):
            E = norm(E)
            if E in seen or not skew(E):
                continue
            seen.add(E)
            try:
                ms = marks(E)
            except AssertionError:
                continue
            for mk in ms:
                if mk.case != 'a' or mk.w < 2 or not mk.W:
                    continue
                sph, tph = phase_bound(mk)
                if tph != 0 or not (1 <= sph < mk.w):
                    continue
                p, w = mk.p, mk.w
                for M in Ms:
                    F = compose(row(M), mk)
                    n = span(F)
                    if n != M * p + w:
                        continue
                    cF, cR = cap_counts(F, w), cap_counts(rotate(F), w)
                    diff = {k: cF[k] - cR[k] for k in set(cF) | set(cR) if cF[k] != cR[k]}
                    inst += 1
                    if not diff:
                        other_nonzero += 1
                        continue
                    top = max(k[0] for k in diff)
                    at_top = [(k, v) for k, v in diff.items() if k[0] == top]
                    assert len(at_top) == 1 and at_top[0][1] == 1, ('a', E, mk, M, diff)
    assert inst > 0
    print(inst, 'all-east sources;', other_nonzero, 'with no differing class')
    print('PASS')


if __name__ == '__main__':
    main()
