"""Ranges of an active ordinary PG pair (ph:ordinary-pair), on every legal ordinary finer.

For every legal case-(a) mark of a connected J (at most J_CELLS cells, 0 < w < r, w != v), the
sampled first matrix of `check_first_matrix` is computed at a generic rational point, for the
natively closed (mate-satisfying) `w` only, which are the genuine landings.  Every
nonzero PG entry between the outside numerator i and the outside denominator j is tested against

  line    i + j = s + r + delta + t
  P-side  i - delta in X_J and v < i - delta < r           (Lean `ordinary_active_target_mem`)
  G-side  j - delta not in Y_J                              (Lean `ordinary_active_G_target`)
  ranges  v < j - delta < r                                 (the two range hypotheses of
                                                             `ordinaryPairRat_of_active`)
and the failures of each are counted and the first few are printed with the finer."""
import sys
from fractions import Fraction as Fr

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
rng = cf.rng
tested = 0
bad = {"line": [], "Pside": [], "Gside": [], "Grange_lo": [], "Grange_hi": [], "Prange": []}
for J in diagrams(J_CELLS):
    X, Y = betas(J)
    for cell in J:
        try:
            mk = intersection_mark(J, cell)
        except AssertionError:
            continue
        if mk.case != 'a' or not legal(mk) or mk.width == 0:
            continue
        r, v = mk.period, mk.width
        s, t = phases(mk)
        Pc = [i for i in range(1, X[0]) if i not in X]
        for w in range(1, r):
            if w == v:
                continue
            base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in Pc}
            base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
            base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
            result = cf._jacobian(J, mk, w, base)
            if result is None:
                continue
            if not cf.closure(J, mk, w):
                continue
            F, A = result
            labels = list(F)
            d = v - w
            for a, la in enumerate(labels):
                for b, lb in enumerate(labels):
                    if la[0] == 'P' and lb[0] == 'G' and A[a][b] != 0:
                        i, j = la[1], lb[1]
                        tested += 1
                        info = (sorted(J), (mk.period, mk.width), (s, t), w, i, j)
                        if i + j != s + r + d + t:
                            bad["line"].append(info)
                        if not (i - d in X and v < i - d < r):
                            if not (v < i - d < r):
                                bad["Prange"].append(info)
                            else:
                                bad["Pside"].append(info)
                        if j - d in Y:
                            bad["Gside"].append(info)
                        if not j - d > v:
                            bad["Grange_lo"].append(info)
                        if not j - d < r:
                            bad["Grange_hi"].append(info)
print("nonzero PG entries tested:", tested)
for k, v_ in bad.items():
    print(k, "failures:", len(v_))
    for x in v_[:3]:
        print("   ", x)
assert not any(bad.values()), {k: len(v_) for k, v_ in bad.items()}
print('no active pair occurs at a natively closed legal finer; the range conditions are vacuous' if tested == 0 else 'ranges verified on every active pair')
