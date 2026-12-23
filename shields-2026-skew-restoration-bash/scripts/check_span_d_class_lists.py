"""The start lists of every prime class of the terminal span `d` at an all-east source.

On the all-east sources of `check_all_east_bias.py`, with `c = w - d` and `d` the greatest `q >= 1` with
`c_1(q) != 0`, take every class `K` of interior components of `F` of span exactly `d` (a class is a
component up to translation).  Let `Lp(K)` and `Lm(K)` be its start lists in `F` and in `rotate(F)`.
Assert on every instance, for every such class:

 (a) when `Lp(K)` has a start at `c` (the terminal class), its cap list ends at `c`, `Lm(K)` has no start at
     `c`, and `Lm(K) cap [1, c]` is the reflection `y -> c - y` of the starts of `Lp(K)` below `c`;
 (b) when `Lp(K)` has no start at `c`, `Lm(K)` has none either and `Lm(K) cap [1, c]` is the reflection of
     `Lp(K) cap [1, c]`; so `|Lp(K) cap [1, c]| - |Lm(K) cap [1, c]|` is `1` for the terminal class and `0`
     for every other class of span `d`.

On every instance tried the terminal class is the only class of span `d`, so (b) is asserted but never
exercised.

This is the multiplicity form of the absence of a second pole of the cap log-gradient at a prime of top
`d`.  Paper section: `subsec:private-suffix-e30`.  No Lean data is read.
"""
import random
from fractions import Fraction
from check_all_east_chain import (shapes, marks, compose, norm, span, row, skew, rotate, content,
                                  phase_bound, normalized_whole)
from check_all_east_bias import blocks


def main(max_cells=10, Ms=(3, 4), seed=5):
    random.seed(seed)
    seen = set()
    inst = 0
    classes_checked = 0
    others = 0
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
                    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
                    try:
                        _, Qf = normalized_whole(F, rawv)
                        _, Qt = normalized_whole(rotate(F), rawv)
                    except StopIteration:
                        continue
                    nz = [q for q in range(1, w + 1)
                          if (Qf[p][p + q] - Qt[p][p + q] if p + q < n else Fraction(0)) != 0]
                    if not nz:
                        continue
                    d = max(nz)
                    c = w - d
                    bF, bR = blocks(F), blocks(rotate(F))
                    keys = {k for (s0, b, k) in bF if b == d} | {k for (s0, b, k) in bR if b == d}
                    inst += 1
                    for key in keys:
                        Lp = sorted(s0 for (s0, b, k) in bF if b == d and k == key)
                        Lm = sorted(s0 for (s0, b, k) in bR if b == d and k == key)
                        capP = [x for x in Lp if x <= c]
                        capM = [x for x in Lm if x <= c]
                        terminal = c in Lp
                        classes_checked += 1
                        if terminal:
                            assert capP[-1] == c and c not in Lm, ('a-term', E, mk, M)
                            assert capM == sorted(c - x for x in capP[:-1]), ('a-term2', E, mk, M)
                            assert len(capP) - len(capM) == 1, ('b-term', E, mk, M)
                        else:
                            others += 1
                            assert c not in Lm, ('a-other', E, mk, M)
                            assert capM == sorted(c - x for x in capP), ('a-other2', E, mk, M)
                            assert len(capP) == len(capM), ('b-other', E, mk, M)
    assert inst > 0
    print(inst, 'all-east sources;', classes_checked, 'span-d classes,', others, 'non-terminal')
    print('PASS')


if __name__ == '__main__':
    main()
