"""The order-one intercept b_1 = F_1 - A x at the numerator inputs of an ordinary finer
(ph:coface-data: "the only potential P intercept at order one is beyond N_J because s > w").

For every legal ordinary finer J (at most J_CELLS cells), every 0 < w < r, w != v, the sampled
response F_1 and Jacobian A of `check_first_matrix` are computed at a generic rational point, and
the intercept b_{1,P_p} = F_{1,P_p} - sum_j A_{pj} x_j of every outside numerator p is listed.
Reported: the positions p with a nonzero intercept and whether any lies below N_J = xi_0, for all
samples and for the natively closed samples (the genuine landings) separately."""
import sys
from fractions import Fraction as Fr

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
rng = cf.rng
stats = {"all": [0, 0, 0], "closed": [0, 0, 0], "s>w": [0, 0, 0], "s>w closed": [0, 0, 0]}
not_protected = []
examples = []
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
        Pc = [i for i in range(1, N) if i not in X]
        for w in range(1, r):
            if w == v:
                continue
            base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in Pc}
            base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
            base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
            result = cf._jacobian(J, mk, w, base)
            if result is None:
                continue
            F, A = result
            labels = list(F)
            closed = cf.closure(J, mk, w)
            for a, la in enumerate(labels):
                if la[0] != 'P':
                    continue
                b = F[la] - sum(A[a][c] * base[lb] for c, lb in enumerate(labels))
                if b != 0 and la[1] != r + s + (v - w):
                    not_protected.append((sorted(J), (r, v), (s, t), w, la[1], b))
                keys = ("all",) + (("closed",) if closed else ()) + (("s>w",) if s > w else ()) + \
                    (("s>w closed",) if s > w and closed else ())
                for key in keys:
                    stats[key][0] += 1
                    if b != 0:
                        stats[key][1] += 1
                        if la[1] < N:
                            stats[key][2] += 1
                            if len(examples) < 5:
                                examples.append((sorted(J), (r, v), (s, t), w, la[1], N, b))
print("nonzero intercepts away from the protected input p = r + s + delta:", len(not_protected), not_protected[:3])
print("P-rows (samples, nonzero intercept, nonzero with p < N_J), by class:", stats)
for e in examples:
    print(e)
assert stats['s>w closed'][0] > 0 and stats['s>w closed'][2] == 0, (
    'a natively closed landing with s > w has a nonzero order-one intercept below N_J')
