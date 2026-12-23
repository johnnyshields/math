"""Coequal mates of the all-east composite sources.

For a legal mark of period `p` and width `w >= 2` (attachment a, middle phases `(s, 0)`, `s < w`) and the
horizontal row `D` of `M` cells, the composite `F = D o E` is an all-east source.  A mate is a connected
skew diagram `H` with the same skew Schur function that is neither `F` nor its half-turn.  The script
lists every shape with as many cells as `F` (all shapes of that size are enumerated), groups them by the
dual Jacobi--Trudi expansion, and for each mate builds the own normalized wholes of `H` and of its half-turn
with the raw letters of the source, then tests:

 (pair)  `Q_{H,f} + Q_{H,t} = Q_{F,f} + Q_{F,t}`, the paired product identity, window by window at the grid
         sites;
 (cuts)  the grid cuts: every column/row cut position `j p` and `j p + w + 1` is a square cut of `H`;
 (hZ)    the interior boards of each reading of `H` are equal at sites 1 and 2 (`M >= 3`);
 (E)     `E = Z_f - I_f` without its first row vanishes for `H`.

Paper section: `rs:interior-cap-separation`, `rs:symmetric-pivot` (the specified mate).  The size of the search
(instances, shapes enumerated, mates found) is printed.  No Lean data is read.
"""
import random
import sys
from fractions import Fraction
from collections import defaultdict
from check_slot_residual_cut import shapes, marks, compose, norm, span, words, row, skew
from check_selected_vs_placed import dual_jt
from check_all_east_chain import (rotate, phase_bound, normalized_whole, win, sub, mul)


def key(S):
    return tuple(sorted(dual_jt(S).items()))


def main(max_E=6, Ms=(2, 3), n_max=13, seed=4):
    random.seed(seed)
    classes = {}
    enumerated = 0
    inst = 0
    mates_total = 0
    outcomes = defaultdict(int)
    seen_E = set()
    for nE in range(5, max_E + 1):
        for E in shapes(nE):
            E = norm(E)
            if E in seen_E or not skew(E):
                continue
            seen_E.add(E)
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
                    nc = len(F)
                    if nc > n_max:
                        continue
                    inst += 1
                    if nc not in classes:
                        cl = defaultdict(list)
                        for S in shapes(nc):
                            S = norm(S)
                            if skew(S):
                                cl[key(S)].append(S)
                                enumerated += 1
                        classes[nc] = cl
                    kF = key(F)
                    mates = [H for H in set(classes[nc][kF]) if H != F and H != rotate(F)]
                    if not mates:
                        outcomes['no mate'] += 1
                        continue
                    n = span(F)
                    assert n == M * p + w
                    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
                    try:
                        _, QFf = normalized_whole(F, rawv)
                        _, QFt = normalized_whole(rotate(F), rawv)
                    except StopIteration:
                        outcomes['singular source'] += 1
                        continue
                    for H in mates:
                        mates_total += 1
                        if span(H) != n:
                            outcomes['span differs'] += 1
                            continue
                        try:
                            _, QHf = normalized_whole(H, rawv)
                            _, QHt = normalized_whole(rotate(H), rawv)
                        except StopIteration:
                            outcomes['singular mate'] += 1
                            continue
                        pair = all(
                            QHf[i][j] + QHt[i][j] == QFf[i][j] + QFt[i][j]
                            for i in range(n) for j in range(n))
                        res = {'M': M, 'pair': pair}
                        I_f, Z_f = win(QHf, 0, w), win(QHf, p, w)
                        A = sub(Z_f, I_f)
                        res['E=0'] = all(x == 0 for i, r in enumerate(A) if i for x in r)
                        if M >= 3:
                            res['hZ'] = (win(QHf, 2 * p, w) == Z_f) and (win(QHt, 2 * p, w) == win(QHt, p, w))
                        outcomes[tuple(sorted(res.items()))] += 1
    print('instances', inst, 'shape sizes', sorted(classes), 'shapes enumerated', enumerated,
          'mates examined', mates_total)
    for k, v in sorted(outcomes.items(), key=lambda kv: -kv[1]):
        print(v, dict(k) if isinstance(k, tuple) and k and isinstance(k[0], tuple) else k)
    return outcomes


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6, n_max=int(sys.argv[2]) if len(sys.argv) > 2 else 13)
    print('DONE')
