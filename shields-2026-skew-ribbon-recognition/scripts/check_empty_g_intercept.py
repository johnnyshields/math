r"""Empty finer: is the intercept of the G-row response, F_{G_g} - sum_j A_{G_g, j} x_j (the first
response minus its linearization at the chart point), zero?  Compared across active entries.

Same enumeration as check_empty_pside (empty mark, every 0 < w < r, pure-PG matrices, entries on the
weight line p + g = r - w).  For each active entry (P_p, G_g) the intercept of the G_g row is
reported, tallied against whether the P-side identity (p not in X_J*, P*_p = -q P_p) holds."""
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
    for J in diagrams(J_CELLS):
        X, Y = betas(J)
        N = X[0]
        mk = empty_mark(J)
        r = mk.period
        if mk.width != 0 or r != N:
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
            if any(A[idx[a]][idx[b]] != 0 for a in labels for b in labels if a[0] == b[0]):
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
            offline = any(A[idx[a]][idx[b]] != 0 and a[1] + b[1] != r - w for a in labels for b in labels
                          if a[0] == 'P' and b[0] == 'G')
            for a in labels:
                for b in labels:
                    if not (a[0] == 'P' and b[0] == 'G'):
                        continue
                    q = A[idx[a]][idx[b]]
                    if q == 0 or a[1] + b[1] != r - w:
                        continue
                    outside = [c for c in labels if c in base and c != 'R0']
                    inter = F[b] - sum(A[idx[b]][idx[c]] * base[c] for c in outside)
                    interP = F[a] - sum(A[idx[a]][idx[c]] * base[c] for c in outside)
                    p = a[1]
                    P1 = hh(p) + sum(G1[c] * hh(p - c) for c in G1)
                    P2 = hh(p) + sum(G2[c] * hh(p - c) for c in G2)
                    ok = (N - p) not in Ys and P2 == -q * P1
                    key = ('matrix has off-line entry' if offline else 'all entries on the weight line', 'Pside ok' if ok else 'Pside FAILS',
                           'G intercept 0' if inter == 0 else 'G intercept != 0',
                           'P intercept 0' if interP == 0 else 'P intercept != 0')
                    tally[key] = tally.get(key, 0) + 1
    for k in sorted(tally, key=str):
        print(k, tally[k])
    assert tally and all(k[2] == 'G intercept 0' for k in tally if isinstance(k, tuple)), tally
    print('ALL PASS')


if __name__ == '__main__':
    main()
