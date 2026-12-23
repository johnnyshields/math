r"""The mixed column response against the left coframe at an absent column.

Paper section `sec:comparison`, labels ph:mixed-flags, ph:zero-matrix; appendix `app:cofaces`,
ph:coface-data.

For a mixed case (d) finer J of period r, width v, phases 0 <= t < s <= v and span N = r + v, with
the flags of ph:mixed-flags
    X_J = X_W + B_- + (r + X_W),   Y_J = (Y_W + {s}) + C_- + (r + (Y_W - {t})),
put rows = X_W + B_-, cols = (Y_W - {t}) + C_- + {s}, D(u) = (h_{nr + b - c}), the row record
l = e_s^T D(u)^{-1}, and Theta_d = sum_b l_b H_{b-d}(u).  At random rational letters the check
compares [u^1] Theta_d with eta * S_d, S_d = sum_{x in X_J} C_{N-x} h_{x-d} (the left coframe
numerator Q_{N-d}), eta = [u^0] l_v, for every absent column d, 0 < d < r, d not in Y_J.

Findings recorded by the asserts: see main().
"""
import itertools
import random
from fractions import Fraction

import sympy as sp


def build(r, v, s, t, XW, YW, Bm, Cm, seed):
    rnd = random.Random(seed)
    hv = {k: sp.Rational(rnd.randint(-9, 9) or 1, rnd.randint(1, 5)) for k in range(4 * r + 4)}
    h = lambda k: hv[k] if k >= 0 else sp.Integer(0)
    rows = sorted(XW + Bm)
    cols = sorted([c for c in YW if c != t] + Cm + [s])
    XJ = sorted(rows + [r + x for x in XW])
    YJ = sorted(YW + [s] + Cm + [r + c for c in YW if c != t])
    N = r + v
    if len(rows) != len(cols) or len(XJ) != len(YJ) or len(set(XJ)) != len(XJ) \
            or len(set(YJ)) != len(YJ):
        return None
    height = lambda k: sum(1 for y in YJ if y <= k) - sum(1 for x in XJ if x <= k)
    if any(height(k) < 1 for k in range(0, N)):
        return None
    k = len(rows)
    D = [sp.Matrix(k, k, lambda i, j: h(n * r + rows[i] - cols[j])) for n in range(2)]
    if D[0].det() == 0:
        return None
    ycols = [y for y in YJ if y != 0]
    Mt = sp.Matrix(len(XJ), len(ycols), lambda i, j: h(XJ[i] - ycols[j]))
    top = XJ.index(N)
    others = [i for i in range(len(XJ)) if i != top]
    P = Mt.extract(others, list(range(len(ycols))))
    if P.det() == 0:
        return None
    D0i = D[0].inv()
    l0 = D0i.row(cols.index(s))
    l1 = (-D0i * D[1] * D0i).row(cols.index(s))
    c = -Mt.row(top) * P.inv()
    C = {N - XJ[others[i]]: c[i] for i in range(len(others))}
    C[0] = sp.Integer(1)
    eta = l0[rows.index(v)]
    res = []
    for d in range(1, r):
        if d in YJ:
            continue
        th0 = sum(l0[i] * h(rows[i] - d) for i in range(k))
        th1 = sum(l0[i] * h(r + rows[i] - d) + l1[i] * h(rows[i] - d) for i in range(k))
        S = sum(C[N - x] * h(x - d) for x in XJ)
        res.append((d, th0, th1, eta * S))
    return res, XJ, YJ


def instances(r, v):
    for t in range(0, v):
        for s in range(t + 1, v + 1):
            for xw in itertools.product([0, 1], repeat=v - 1):
                XW = [i + 1 for i in range(v - 1) if xw[i]] + [v]
                for yw in itertools.product([0, 1], repeat=v):
                    YW = [i for i in range(v) if yw[i]]
                    if t not in YW or 0 not in YW or s in YW:
                        continue
                    pr = list(range(v + 1, r))
                    for nb in range(len(pr) + 1):
                        for Bm in itertools.combinations(pr, nb):
                            for Cm in itertools.combinations(pr, nb):
                                yield s, t, XW, YW, list(Bm), list(Cm)


def main():
    """The identity [u^1] Theta_d = eta S_d holds at every absent column d when t = 0 and at every
    absent column d > v when t > 0.  At t > 0 and d <= v it fails in some legal-looking finers
    (the same low-row failure as the numerator response in check_mixed_one_period_coframe.py)."""
    tally = {}
    for r, v in [(5, 3), (6, 3), (6, 2), (7, 3)]:
        for s, t, XW, YW, Bm, Cm in instances(r, v):
            out = build(r, v, s, t, XW, YW, Bm, Cm, 1)
            if out is None:
                continue
            res, XJ, YJ = out
            height = lambda k: sum(1 for y in YJ if y <= k) - sum(1 for x in XJ if x <= k)
            if height(v) != 1 or height(r - 1) != 1:
                continue
            for d, th0, th1, es in res:
                key = (t > 0, d <= v)
                tally.setdefault(key, [0, 0])[th1 == es] += 1
    assert tally[(False, True)][0] == 0 and tally[(False, False)][0] == 0
    assert tally[(True, False)][0] == 0
    assert tally[(True, True)][0] > 0 and tally[(True, True)][1] > 0
    print("identity holds for t=0 (all d) and for d>v (t>0); fails at t>0, d<=v in "
          "%d of %d instances" % (tally[(True, True)][0], sum(tally[(True, True)])))


if __name__ == "__main__":
    main()
    print("PASS")
