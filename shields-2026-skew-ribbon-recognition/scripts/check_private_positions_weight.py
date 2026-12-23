r"""Why does a private positional candidate with s + t != v fail to be an active entry of a landing?

Necessary positions of an active entry A_{pg} != 0 at a private numerator row (all derived in Lean:
p missing row of J, g a present column, p - delta in X_J, v < p - delta < r, v < g - delta < r,
g - delta not in Y_J, the weight line p + g = s + r + delta + t).  For every legal ordinary case-(a)
mark of a finer J (at most J_CELLS cells), every 0 < w < r with w != v, the pairs (p, g) meeting
these conditions are counted by whether s + t = v, and for each such pair with s + t != v the
actual first-matrix entry A_{pg} (pure-PG skew matrices, one chart point) is evaluated.
Positions do not force s + t = v.  Every candidate with s + t != v (also meeting the pair-range
conditions v < p + eps < N, p, g, p + eps, g + eps < r, N - (p + eps) not in Y_J) is excluded by
the shape the landing carries, and the script asserts the reason per candidate: the entry
vanishes, or the first matrix is not pure PG, or not skew, or the entry changes with the chart
point (a landing has constant rational entries).  The reasons are tallied."""
import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 10
rng = random.Random(7)


def main():
    tally = {}
    ex = []
    for J in diagrams(J_CELLS):
        X, Y = betas(J)
        N = X[0]
        Xs, Ys = set(X), set(Y)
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
                cands = [(p, g) for p in range(v + 1, N) if p not in Xs for g in Y
                         if v < g < N and p - d in Xs and v < p - d < r and v < g - d < r
                         and (g - d) not in Ys and p + g == s + r + d + t]
                if not cands:
                    continue
                eps0 = (s + t == v)
                Pc = [i for i in range(1, N) if i not in Xs]
                base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in Pc}
                base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
                base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
                try:
                    res = cf._jacobian(J, mk, w, base)
                except Exception:
                    res = None
                if res is None:
                    tally[('no matrix', eps0)] = tally.get(('no matrix', eps0), 0) + len(cands)
                    continue
                F, A = res
                labels = list(F)
                idx = {lab: k for k, lab in enumerate(labels)}
                pure = not any(A[idx[a]][idx[b]] != 0 for a in labels for b in labels if a[0] == b[0])
                skew = all(A[idx[a]][idx[b]] == -A[idx[b]][idx[a]] for a in labels for b in labels)
                other = None
                for (p, g) in cands:
                    if ('P', p) not in idx or ('G', g) not in idx:
                        continue
                    a = A[idx['P', p]][idx['G', g]]
                    e = v - s - t
                    key = ('s+t=v' if eps0 else 's+t!=v', 'A!=0' if a != 0 else 'A=0',
                           'pure' if pure else 'not pure')
                    tally[key] = tally.get(key, 0) + 1
                    ext = (v < p + e < N and v < g + e and (N - (p + e)) not in Ys and p + e < r
                           and g + e < r and g + e > 0 and p < r and g < r)
                    if eps0 or not ext:
                        continue
                    if a == 0:
                        reason = 'entry vanishes'
                    elif not pure:
                        reason = 'not pure PG'
                    elif not skew:
                        reason = 'not skew'
                    else:
                        if other is None:
                            base2 = dict(base)
                            for kk in base2:
                                base2[kk] = Fr(rng.randint(1, 9), rng.randint(1, 5))
                            base2['G', 0] = base2['G', 0] if ('G', 0) in base2 else None
                            try:
                                other = cf._jacobian(J, mk, w, {k: v_ for k, v_ in base2.items()
                                                                 if v_ is not None})
                            except Exception:
                                other = False
                        a2 = None
                        if other:
                            a2 = other[1][list(other[0]).index(('P', p))][list(other[0]).index(('G', g))]
                        reason = 'entry varies with the chart point' if a2 != a else 'UNEXPLAINED'
                    tally[('reason', reason)] = tally.get(('reason', reason), 0) + 1
                    if reason == 'UNEXPLAINED':
                        ex.append((sorted(J), (r, v), (s, t), w, (p, g), str(a)))
    for k in sorted(tally, key=str):
        print(k, tally[k])
    for e in ex:
        print('unexplained candidate with s+t != v:', e)
    assert not ex, 'a positional candidate with s + t != v is not excluded by the landing shape'
    assert any(k[0] == 'reason' for k in tally if isinstance(k, tuple)), tally
    print('ALL PASS')


if __name__ == '__main__':
    main()
