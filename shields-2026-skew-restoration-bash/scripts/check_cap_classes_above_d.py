"""Which classes of span at least `d` occur in the caps of an all-east source.

On the all-east sources of `check_all_east_bias.py`, with `d` the greatest `q >= 1` with `c_1(q) != 0` and
the terminal class `T` the class of span `d` with a start at `c = w - d`, count the classes `(B, key)` of
interior components with `B >= d` that occur in the cap of `F` or in the cap of its half-turn (a component
of span `B` is in the cap when its start is at most `w - B`), other than `T`.  Report how many
instances have such a class and, for each, whether its two cap counts agree.  Assert that counts agree.

This measures how often the premise `hSpanDBalanced` is non-vacuous.  Paper section:
`subsec:private-suffix-e30`.  No Lean data is read.
"""
import random
from collections import Counter
from fractions import Fraction
from check_all_east_chain import (shapes, marks, compose, norm, span, row, skew, rotate, phase_bound,
                                  normalized_whole)
from check_all_east_bias import blocks


def main(max_cells=10, Ms=(3, 4), seed=5):
    random.seed(seed)
    seen = set()
    inst = nonvac = 0
    tops = Counter()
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
                    term = {k for (s0, b, k) in bF if b == d and s0 == c}
                    cF, cR = Counter(), Counter()
                    for S, C in ((bF, cF), (bR, cR)):
                        for (s0, B, key) in S:
                            if B >= d and s0 <= w - B and not (B == d and key in term):
                                C[(B, key)] += 1
                    inst += 1
                    keys = set(cF) | set(cR)
                    if keys:
                        nonvac += 1
                        for k in keys:
                            tops[k[0]] += 1
                    assert all(cF[k] == cR[k] for k in keys), ('unbalanced', E, mk, M)
    print(inst, 'all-east sources;', nonvac, 'with a non-terminal class of span >= d in a cap;',
          dict(sorted(tops.items())))
    print('PASS')


if __name__ == '__main__':
    main()
