r"""Low rows and low columns of the ordinary readers (ph:ordinary-zero, ph:first-response).

For a legal ordinary finer J (r, v, s, t) and 0 < w < r, w != v (delta = v - w), the first response
`responses` of check_first_matrix.py is sampled at a generic rational point with its exact tangent
Jacobian.  A response entry is *constant* when its Jacobian row vanishes at two generic points.

Low rows: an absent outside numerator i > v with x = i - delta a row of J, 0 < x <= v (x != s since
s is not a row).  The reader says the response F_{1,P_i} is not constant.
Low columns: an outside denominator j > v, j a column, with d = j - delta, 0 < d <= v and d not a
column of J.  The reader says F_{1,G_j} is not constant.

The script counts, over all finers through J_CELLS cells and r <= MAX_R, the low pairs and how many
have a constant entry (a counterexample to the reader), and records which outside coordinates the
non-constant entries depend on.
"""
import random
import sys
from fractions import Fraction as Fr

from _gluing_common import intersection_mark, legal
from check_first_matrix import _jacobian
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 6
rng = random.Random(11)


def sample(J):
    X, Y = betas(J)
    base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in range(1, X[0]) if i not in X}
    base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
    base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
    return base


def main():
    stats = {'row': [0, 0], 'col': [0, 0]}
    dep = {}
    for J in diagrams(J_CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(J)
            N = X[0]
            for w in range(1, r):
                if w == v:
                    continue
                d0 = v - w
                runs = []
                for _ in range(2):
                    res = _jacobian(J, mk, w, sample(J))
                    if res is None:
                        runs = None
                        break
                    runs.append(res)
                if runs is None:
                    continue
                labels = list(runs[0][0])
                for kind, label_kind in (('row', 'P'), ('col', 'G')):
                    for idx, lab in enumerate(labels):
                        if lab[0] != label_kind:
                            continue
                        pos = lab[1]
                        if kind == 'row':
                            x = pos - d0
                            ok = pos > v and pos not in X and 0 < x <= v and x in X
                        else:
                            d = pos - d0
                            ok = pos > v and pos in Y and 0 < d <= v and d not in Y and pos != r + t + d0
                        if not ok:
                            continue
                        const = all(all(val == 0 for val in run[1][idx]) for run in runs)
                        stats[kind][0] += 1
                        stats[kind][1] += const
                        if not const:
                            deps = tuple(labels[k] for k in range(len(labels))
                                         if any(run[1][idx][k] != 0 for run in runs))
                            key = (kind, 'P' in {d_[0] for d_ in deps}, 'G' in {d_[0] for d_ in deps})
                            dep[key] = dep.get(key, 0) + 1
    print(f'low rows: {stats["row"][0]} pairs, constant entries: {stats["row"][1]}')
    print(f'low columns: {stats["col"][0]} pairs, constant entries: {stats["col"][1]}')
    print('non-constant entries by (kind, depends on a P coordinate, depends on a G coordinate):', dep)
    assert stats['row'][0] > 0 and stats['col'][0] > 0 and stats['row'][1] == 0 and stats['col'][1] == 0, (
        'a low reader entry is constant', stats)


if __name__ == '__main__':
    main()
