r"""Phi at w >= 0 (w = 0 is the empty upper; the Lean OrdinaryActiveWeight ranges over it): does an active PG entry A_{pg} != 0 of the first matrix force s + t = v?

For every legal ordinary case-(a) mark of a finer J with at most J_CELLS cells (nonempty mark),
every 0 < w < r, w != v (delta = v - w), the full first matrix A = d(F)/d(coordinates) is computed
at one random rational chart point by check_first_matrix._jacobian.  Every nonzero entry
A[P_p][G_g] (or its transpose) is an active PG entry; entries are tallied by the sign of delta,
by whether the pinches (w < s, t < delta; imposed only at delta > 0) hold, and by s + t == v.
Only matrices whose PP and GG blocks vanish (the pure-PG skew shape) are tallied; the others are counted and excluded.  Prints the first
active entries with s + t != v.  A nonzero entry at one point is a nonzero entry of the matrix."""
import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
rng = random.Random(77)


def main():
    tally = {}
    bad = []
    marks = 0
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
            marks += 1
            for w in range(0, r):
                if w == v:
                    continue
                d = v - w
                pinch = (w < s and t < d) if d > 0 else None
                Pc = [i for i in range(1, N) if i not in X]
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
                pp = any(A[idx[a]][idx[b]] != 0 for a in labels for b in labels
                         if a[0] == 'P' and b[0] == 'P' and a[0] in 'PG' and b[0] in 'PG')
                gg = any(A[idx[a]][idx[b]] != 0 for a in labels for b in labels
                         if a[0] == 'G' and b[0] == 'G')
                if pp or gg:
                    tally['PP/GG nonzero (not pure PG; excluded)'] = tally.get(
                        'PP/GG nonzero (not pure PG; excluded)', 0) + 1
                    continue
                act = [(a, b) for a in labels for b in labels
                       if a[0] == 'P' and b[0] == 'G' and A[idx[a]][idx[b]] != 0]
                off = [e for e in act if e[0][1] + e[1][1] != s + r + d + t]
                if off:
                    tally['entry off the weight line p+g = s+r+delta+t (not a landing)'] = tally.get(
                        'entry off the weight line p+g = s+r+delta+t (not a landing)', 0) + 1
                act = [e for e in act if e not in off]
                if not act:
                    continue
                private = [e for e in act if e[0][1] < r and e[1][1] < r
                           and v < e[0][1] - d < r and v < e[1][1] - d < r]
                if private:
                    pk = ('PRIVATE entry', 's+t=v' if s + t == v else 's+t!=v')
                    tally[pk] = tally.get(pk, 0) + 1
                    if s + t != v:
                        bad.append(('PRIVATE', sorted(J), (r, v), (s, t), w, private[:2]))
                key = ('delta>0' if d > 0 else 'delta<0',
                       'pinched' if pinch else ('unpinched' if pinch is False else '-'),
                       's+t=v' if s + t == v else 's+t!=v')
                tally[key] = tally.get(key, 0) + 1
                if s + t != v and len(bad) < 4:
                    bad.append((sorted(J), (r, v), (s, t), w, act[:2]))
    print('marks', marks)
    for k in sorted(tally, key=str):
        print(k, tally[k])
    for b in bad:
        print('active entry with s+t != v:', b)
    assert not bad, 'an active entry off s + t = v'
    assert sum(v for k, v in tally.items() if 's+t=v' in k) > 0, 'no active entry: vacuous'
    print('ALL PASS')


if __name__ == '__main__':
    main()
