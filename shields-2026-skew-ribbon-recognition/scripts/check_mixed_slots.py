"""Result: the t-slots of E are exactly the column flags zeta of V, and the s-slots of E are the
complement of the row flags xi of V in 0..M.  Slot structure of the actual mixed source E = V o_mu J (case d).  For each period slot
j = 0..M, which of the columns j r + s and j r + t belong to E, against the beta flags of V.
Records: whether each slot carries exactly one of the two, the t-slot set against the column flags
zeta of V and its complement, and the s-slot set against the row flags xi of V."""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(__file__))
from _gluing_common import compose, intersection_mark, legal  # noqa: E402
from check_two_copy_flags import betas, diagrams, phases  # noqa: E402
from check_mixed_baseline_det import CELLS, MAXSPAN  # noqa: E402

coarse = [V for V in diagrams(MAXSPAN + 2)
          if max(j - i for i, j in V) - min(j - i for i, j in V) + 1 <= MAXSPAN]
coarse = coarse + [frozenset({(0, 0)})]
ex = None
stats = {"pairs": 0, "one_per_slot": 0, "t_eq_zeta": 0, "s_eq_xi": 0, "cols_eq_rows": 0,
         "n_lt_M": 0}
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
            XV, YV = betas(V)
            E = compose(V, mu)
            XE, YE = betas(E)
            tslots = {j for j in range(M + 1) if j * r + t in YE}
            sslots = {j for j in range(M + 1) if j * r + s in YE}
            stats["pairs"] += 1
            stats["cols_eq_rows"] += len(XE) == len(YE)
            stats["one_per_slot"] += (tslots | sslots == set(range(M + 1))
                                      and not (tslots & sslots))
            stats["t_eq_zeta"] += tslots == set(YV)
            stats["s_eq_xi"] += sslots == set(range(M + 1)) - set(XV)
            stats["n_lt_M"] += len(XV) < M
            if ex is None and len(XV) < M:
                allt = [y for y in YE if y % r == t]
                alls = [y for y in YE if y % r == s]
                ex = dict(M=M, r=r, s=s, t=t, nV=len(XV), tslots=sorted(tslots), sslots=sorted(sslots), YE=len(YE), tcols=len(allt), scols=len(alls), zeta=sorted(YV), xi=sorted(XV))
print(stats)
print(ex)
assert stats["pairs"] > 0 and stats["cols_eq_rows"] == stats["pairs"]
assert stats["t_eq_zeta"] == stats["pairs"] and stats["s_eq_xi"] == stats["pairs"]
