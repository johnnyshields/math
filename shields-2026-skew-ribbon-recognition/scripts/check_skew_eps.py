"""Is the sampled first matrix of an ordinary finer skew (and pure PG) only when eps = v - s - t = 0?

For every legal ordinary case-(a) mark of a finer J (at most J_CELLS cells) and every 0 < w < r,
w != v, the sampled Jacobian of `check_first_matrix` at a generic rational point is tabulated by
(eps == 0, skew, PP and GG zero, matrix zero)."""
import sys
from fractions import Fraction as Fr

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 9
rng = cf.rng
tab = {}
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
            res = cf._jacobian(J, mk, w, base)
            if res is None:
                continue
            F, A = res
            labels = list(F)
            n = len(labels)
            zero = all(A[i][j] == 0 for i in range(n) for j in range(n))
            if zero:
                continue
            skew = all(A[i][j] == -A[j][i] for i in range(n) for j in range(n))
            pure = (all(A[i][j] == 0 for i in range(n) for j in range(n) if labels[i][0] == labels[j][0]))
            key = (("eps0" if s + t == v else "eps!=0"), ("skew" if skew else "notskew"),
                   ("purePG" if pure else "notpure"), ("d>0" if v - w > 0 else "d<0"))
            tab[key] = tab.get(key, 0) + 1
print("nonzero sampled Jacobians by (eps, skew, pure PG, sign delta):")
for k, v_ in sorted(tab.items()):
    print("  ", k, v_)
assert tab and not any(k[0] == "eps!=0" and k[1] == "skew" and k[2] == "purePG" for k in tab), (
    "a skew pure-PG sampled matrix occurs at eps != 0")
assert any(k[0] == "eps0" and k[1] == "skew" and k[2] == "purePG" for k in tab)
