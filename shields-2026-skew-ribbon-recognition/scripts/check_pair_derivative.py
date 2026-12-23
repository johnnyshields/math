r"""Derivative of the first response in an outside denominator coordinate of an ordinary chart.

Paper section `sec:comparison`, labels ph:first-response, ph:ordinary-pair.

For a legal ordinary finer J (enumerated as in check_row_record_coframe.py) with marks
(r, v, s, t), N = r + v, epsilon = v - s - t, take generic rational letters h_0..h_N, the base
denominator G (supported on Y_J, g_t = 1, rows X minus {r+s}) and the chart alphabet h = P/G with
P = [h G]_{<2r}.  Moving one outside coefficient, G = G_base + x z^g with g not in Y_J and
P fixed, moves the letters by dh_n/dx = -[z^n](z^g h / G_base).  The first response at a private
row b (v < b < r, b in X) is F_b = -cf_b(h) / cf_{r+s}(h), cf the left coframe of J.  The check
asserts that dF_b/dx is homogeneous of weight w = r + s + t - b - g under h_n -> lam^n h_n (h_n has\nweight n, G_g weight g - t, F_b weight r + s - b), at two values of lam.  Hence a nonzero entry is\nconstant only on the line b + g = r + s + t, i.e. p + g = N + delta - epsilon with p = b + delta.
"""
import random
from collections import Counter
from fractions import Fraction

import sympy as sp

import check_row_record_coframe as base

rng = random.Random(7)
LAMS = (sp.Integer(1), sp.Integer(2), sp.Rational(3, 2))


def run(r, v, s, t, X, Y, stats):
    N = r + v
    H = [sp.Rational(rng.randint(1, 9), rng.randint(1, 5)) * rng.choice([1, 1, -1]) for _ in range(N + 1)]
    res = [entries(r, v, s, t, X, Y, [lam ** n * H[n] for n in range(N + 1)]) for lam in LAMS]
    if res[0] is None:
        return
    stats["finers"] += 1
    for key, d1 in res[0].items():
        b, g = key
        w = r + s + t - b - g
        for lam, rr in zip(LAMS, res):
            assert rr[key] == sp.Rational(lam) ** w * d1, (r, v, s, t, X, Y, key, lam)
        stats["entries"] += 1
        if d1 != 0:
            stats["nonzero"] += 1
            if w == 0:
                stats["nonzero_on_line"] += 1
            else:
                stats["nonzero_off_line"] += 1
                # a nonzero weight-w entry is a nonconstant function of the letters
                stats["offline_nonconstant"] += 1
        elif w == 0:
            stats["zero_on_line"] += 1


def entries(r, v, s, t, X, Y, H):
    N = r + v
    height = lambda k: sum(1 for y in Y if y <= k) - sum(1 for x in X if x <= k)
    if any(height(k) < 1 for k in range(0, N)) or height(v) != 1 or height(r - 1) != 1:
        return
    if len(X) != len(Y) or (r + s) not in X:
        return
    h = lambda n: H[n] if 0 <= n <= N else sp.Integer(0)
    # base denominator
    cols = [y for y in Y if y != t]
    rows = [x for x in X if x != r + s]
    M = sp.Matrix([[h(x - y) for y in cols] for x in rows])
    if M.det() == 0:
        return
    sol = M.solve(sp.Matrix([-h(x - t) for x in rows]))
    G = [sp.Integer(0)] * (N + 1)
    for y, val in zip(cols, sol):
        G[y] = val
    G[t] = sp.Integer(1)
    if G[0] == 0:
        return
    # the chart alphabet P/G agrees with h through degree N
    gam = [sp.Integer(0)] * (N + 1)
    gam[0] = 1 / G[0]
    for n in range(1, N + 1):
        gam[n] = -sum(G[k] * gam[n - k] for k in range(1, n + 1)) / G[0]
    # coframe
    crows = [x for x in X if x != N]
    ycols = [y for y in Y if y != 0]
    A = lambda hh: sp.Matrix([[hh(x - y) for x in crows] for y in ycols])
    A0 = A(h)
    if A0.det() == 0:
        return
    c = A0.solve(sp.Matrix([-h(N - y) for y in ycols]))
    cf = dict(zip(crows, c))
    cf[N] = sp.Integer(1)
    if cf[r + s] == 0:
        return
    private = [b for b in X if v < b < r]
    out = {}
    for g in range(1, N + 1):
        if g in Y:
            continue
        d = lambda n: -sum(h(n - g - m) * gam[m] for m in range(0, n - g + 1)) if n >= g else sp.Integer(0)
        rhs = sp.Matrix([-d(N - y) for y in ycols]) - A(d) * c
        cd = dict(zip(crows, A0.solve(rhs)))
        cd[N] = sp.Integer(0)
        for b in private:
            out[(b, g)] = -(cd[b] * cf[r + s] - cf[b] * cd[r + s]) / cf[r + s] ** 2
    return out


def main():
    stats = Counter()
    for r, v, s, t, X, Y in base.instances():
        if r > 7:
            continue
        run(r, v, s, t, X, Y, stats)
    print(dict(stats))
    assert stats["nonzero"] > 0 and stats["nonzero_on_line"] > 0 and stats["nonzero_off_line"] > 0


if __name__ == "__main__":
    main()
    print("PASS")
