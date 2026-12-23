"""Result: the columns of the actual mixed source E are the square baseline with exactly the s-slots
jr+s, j in the row flags xi of V, replaced by the t-slots kr+t, k in the column flags zeta of V.

Paper: sec:comparison, ph:source-chart, ph:mixed-baseline-det, ph:effective-current.  For every
connected finer J of at most CELLS cells, every legal case (d) mark, and every connected coarse V of
span M <= MAXSPAN, build E = V o_mu J and assert

* baseline := (columns of E off the residues s, t) u {jr+s : 0 <= j <= M};
* columns of E = (baseline \\ {jr+s : j in xi}) u {kr+t : k in zeta}, the two replaced and replacing
  sets disjoint from the rest, |xi| = |zeta| = n (so the replaced positions are the flags of V, not
  all M+1 positions, and n < M occurs);
* the fixed columns (off residues s, t) are the same in E and in the baseline, and E has the same
  size as the baseline and as its row set.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from _gluing_common import compose, intersection_mark, legal  # noqa: E402
from check_two_copy_flags import betas, diagrams, phases  # noqa: E402
from check_mixed_baseline_det import CELLS, MAXSPAN  # noqa: E402

coarse = [V for V in diagrams(MAXSPAN + 2)
          if max(j - i for i, j in V) - min(j - i for i, j in V) + 1 <= MAXSPAN]
coarse = coarse + [frozenset({(0, 0)})]
pairs = partial = 0
for J in diagrams(CELLS):
    for cell in J:
        try:
            mu = intersection_mark(J, cell)
        except AssertionError:
            continue
        if mu.case != 'd' or not legal(mu):
            continue
        r = mu.period
        s, t = phases(mu)
        for V in coarse:
            M = max(j - i for i, j in V) - min(j - i for i, j in V) + 1
            xi, zeta = betas(V)
            XE, YE = betas(E := compose(V, mu))
            YE = set(YE)
            fixed = {y for y in YE if y % r not in (s, t)}
            baseline = fixed | {j * r + s for j in range(M + 1)}
            replaced = {j * r + s for j in xi}
            replacing = {k * r + t for k in zeta}
            assert len(xi) == len(zeta)
            assert replaced <= baseline and not (replacing & baseline)
            assert YE == (baseline - replaced) | replacing
            assert len(YE) == len(baseline) == len(XE)
            pairs += 1
            partial += len(xi) < M + 1
assert pairs > 0 and partial > 0
print("pairs", pairs, "with fewer replaced positions than M+1:", partial)
