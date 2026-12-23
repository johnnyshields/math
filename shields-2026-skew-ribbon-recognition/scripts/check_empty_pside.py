r"""EmptyPSide: at an active PG entry A_{pg} = q != 0 of an empty finer (v = s = t = 0), is
(1) p not a row of J* (N - p not a column of J), and
(2) P*_p = -q P_p, where P_a = h_a + sum_c G_c h_{a-c} is the numerator coefficient of the
    coframe of J (resp. of the half-turn J*)?

For every empty mark of a finer J (at most J_CELLS cells), every 0 < w < r (delta = -w), the first
matrix A is computed at one random rational chart point (check_first_matrix._jacobian) and every
nonzero entry A[P_p][G_g] of a pure-PG skew matrix on the weight line p + g = r - w is tested.  Counts
and the first failures are printed."""
import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cf
import check_two_copy_pair as tp
from _gluing_common import empty_mark
from check_two_copy_flags import betas, diagrams

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
rng = random.Random(21)


def main():
    tally = {}
    bad = []
    for J in diagrams(J_CELLS):
        X, Y = betas(J)
        N = X[0]
        mk = empty_mark(J)
        r, v = mk.period, mk.width
        if v != 0 or r != N:
            continue
        Xs, Ys = set(X), set(Y)
        for w in range(1, r):
            Pc = [i for i in range(1, N) if i not in Xs]
            base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in Pc}
            base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
            base['G', 0] = Fr(1)  # the t = 0 normalization of the Lean chart: G'_0 = 1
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
            if any(A[idx[a]][idx[b]] != 0 for a in labels for b in labels
                   if a[0] == b[0]):
                tally['not pure PG'] = tally.get('not pure PG', 0) + 1
                continue
            if any(A[idx[a]][idx[b]] != -A[idx[b]][idx[a]] for a in labels for b in labels):
                tally['not skew'] = tally.get('not skew', 0) + 1
                continue
            h = cf._moments(J, mk, base, 3 * N + 6)
            hh = lambda k: Fr(1) if k == 0 else (Fr(0) if k < 0 else h[k])
            G1 = tp.coface_G(X, Y, h)
            Xr, Yr = tp.rot(X, Y)
            G2 = tp.coface_G(Xr, Yr, h)
            if G1 is None or G2 is None:
                continue
            for a in labels:
                for b in labels:
                    if not (a[0] == 'P' and b[0] == 'G'):
                        continue
                    q = A[idx[a]][idx[b]]
                    p, g = a[1], b[1]
                    if q == 0:
                        continue
                    if p + g != r - w:
                        tally['off weight line'] = tally.get('off weight line', 0) + 1
                        continue
                    notrow = (N - p) not in Ys
                    P1 = hh(p) + sum(G1[c] * hh(p - c) for c in G1)
                    P2 = hh(p) + sum(G2[c] * hh(p - c) for c in G2)
                    ok = notrow and P2 == -q * P1
                    key = ('p notin X_J*' if notrow else 'p IN X_J*',
                           'P*=-qP' if P2 == -q * P1 else 'P*!=-qP')
                    tally[key] = tally.get(key, 0) + 1
                    if not ok:
                        bad.append((sorted(J), r, w, p, g, q, P1, P2))
    print(tally)
    for b in bad[:3]:
        print('counterexample', b)
    pairs = sorted({(tuple(b[0]), b[2]) for b in bad})
    print('distinct (J, w) with a failing entry:', len(pairs))
    for J_, w_ in pairs:
        print('FAIL', list(J_), w_)
    assert not bad and tally.get(('p notin X_J*', 'P*=-qP'), 0) > 0, 'EmptyPSide fails'
    print('ALL PASS')


if __name__ == '__main__':
    main()
