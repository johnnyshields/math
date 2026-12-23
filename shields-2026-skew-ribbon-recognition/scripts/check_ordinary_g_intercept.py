r"""Ordinary finer: is the returned intercept of the G-row response, F_{G_g} - sum_c A_{G_g, c} x_c
(first response minus its linearization at the chart point, over every coordinate), zero at an
active entry?  Equivalent to the clock-freedom of F_0 at the denominator input (OrdinaryClockFree).

Every legal case-(a) mark of a finer J (at most J_CELLS cells, nonempty mark), every 0 < w < r with
w != v, the first matrix A at one random chart point (check_first_matrix._jacobian); pure-PG skew
matrices only; every nonzero entry A[P_p][G_g] on the weight line p + g = s + r + delta + t.  The
intercept of the G_g row and of the P_p row are tallied, split by whether s + t = v and by whether
the entry is private (p, g < r)."""
import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
rng = random.Random(31)


def main():
    tally = {}
    for J in diagrams(J_CELLS):
        X, Y = betas(J)
        N = X[0]
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            for w in range(1, r):
                if w == v:
                    continue
                d = v - w
                Pc = [i for i in range(1, N) if i not in set(X)]
                base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in Pc}
                base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
                base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
                try:
                    res = cf._jacobian(J, mk, w, base)
                except Exception:
                    continue
                if res is None:
                    continue
                F, A = res
                labels = list(F)
                idx = {lab: k for k, lab in enumerate(labels)}
                if any(A[idx[a]][idx[b]] != 0 for a in labels for b in labels if a[0] == b[0]):
                    continue
                if any(A[idx[a]][idx[b]] != -A[idx[b]][idx[a]] for a in labels for b in labels):
                    continue
                for a in labels:
                    for b in labels:
                        if not (a[0] == 'P' and b[0] == 'G') or A[idx[a]][idx[b]] == 0:
                            continue
                        if a[1] + b[1] != s + r + d + t:
                            continue
                        outside = [c for c in labels if c in base]
                        interG = F[b] - sum(A[idx[b]][idx[c]] * base[c] for c in outside)
                        interP = F[a] - sum(A[idx[a]][idx[c]] * base[c] for c in outside)
                        key = ('s+t=v' if s + t == v else 's+t!=v',
                               'private' if a[1] < r and b[1] < r else 'terminal',
                               'G intercept 0' if interG == 0 else 'G intercept !=0',
                               'P intercept 0' if interP == 0 else 'P intercept !=0')
                        tally[key] = tally.get(key, 0) + 1
    for k in sorted(tally):
        print(k, tally[k])
    assert tally and all(k[2] == 'G intercept 0' and k[3] == 'P intercept 0' for k in tally), tally
    print('ALL PASS')


if __name__ == '__main__':
    main()
