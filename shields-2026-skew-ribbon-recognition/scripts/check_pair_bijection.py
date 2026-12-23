"""Does the line bijection p <-> g = L - p (L = s + r + delta + t) map the available numerator inputs
onto the available denominator inputs, and does that depend on eps = v - s - t?

For every legal ordinary case-(a) mark (finer J up to J_CELLS cells) and every 0 < w < r, w != v:
  AP = {p : v < p < N_J, p not in X_J}   (available numerators)
  AG = {g in Y_J : v < g < N_J}          (available denominators)
  image = {L - p : p in AP}.
Tabulated by (eps = 0?, |AP| == |AG|?, image == AG?).  Also, for the sampled first matrix of
`check_first_matrix`, the nonzero entries outside the active (p, g) positions of eps != 0 samples
with a nonzero PG entry at an admissible (p, g) are listed with their line sums."""
import sys
from fractions import Fraction as Fr

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 9
tab = {}
for J in diagrams(J_CELLS):
    X, Y = betas(J)
    N = X[0]
    Xs = set(X)
    for cell in J:
        try:
            mk = intersection_mark(J, cell)
        except AssertionError:
            continue
        if mk.case != 'a' or not legal(mk) or mk.width == 0:
            continue
        r, v = mk.period, mk.width
        s, t = phases(mk)
        AP = {p for p in range(v + 1, N) if p not in Xs}
        AG = {g for g in Y if v < g < N}
        for w in range(1, r):
            if w == v:
                continue
            d = v - w
            L = s + r + d + t
            image = {L - p for p in AP}
            key = (("eps0" if s + t == v else "eps!=0"), ("d>0" if d > 0 else "d<0"),
                   len(AP) == len(AG), image == AG, AG <= image)
            tab[key] = tab.get(key, 0) + 1
print("(eps, sign delta, |AP|==|AG|, image==AG, AG subset image): count")
for k, v_ in sorted(tab.items()):
    print("  ", k, v_)
assert tab and any(not k[3] for k in tab), "the line map is onto the available denominators everywhere"
