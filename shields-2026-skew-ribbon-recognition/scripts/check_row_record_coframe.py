r"""The first-order row record of an ordinary finer is the left coframe at its private rows.

Paper section `sec:comparison` (Finite comparisons on actual composition charts), labels
ph:ordinary-flags, ph:first-response; appendix `app:cofaces`, ph:coface-data.

For a legal ordinary case (a) finer J of period r, width v, phases (s, t) and span N = r + v, put
B_0 = X_J cap (0, r), C_0 = (Y_J cap [0, r)) minus {t}, the series H_d(u) = sum_n h_{nr+d} u^n,
D(u) = (H_{b-c}(u)), and L = H_{s - C_0} D^{-1}.  The check asserts, at random positive rational
values of the letters h_n, that the coefficient [u^1] L_b equals kappa times the left coframe
coordinate c_b of J (the left null vector of the proper Jacobi-Trudi matrix with c_N = 1) at every
private native row b, v < b < r.  This is the algebraic content of the ordinary first-response
equations F_{1,P_i} = -G*'_{N_J + delta - i} with b = i - delta, up to the row-independent factor
kappa = A_{v,t}(W) / Gamma = 1 / g_t* of the one-period mark solve, with Gamma = A_{s,t}(W),
g_t* = Gamma / A_{v,t}(W), X_W = (X_J cap (0, v]) union {s}, Y_W = Y_J cap [0, v], and with the
sign (-1)^{1 + #(X_J cap (s, v])} (A_{v,t} is read as Gamma when s = v).

The factor and sign are absorbed by the normalization of the half-turn J*: with G*' the right
coframe of J* (flags N - Y, N - X) normalized at its returned column t* = v - s, the check also
asserts F_{1,P_i} = [u^1] L_b = -G*'_{N - b}, the paper's equation, at every private row.

It also asserts that the identity (with its factor) FAILS at some low mark row when t > 0: the row-record reading at
a mark row is not the coframe coordinate there, which is why the private band is the range of the
pair statement.

J ranges over all pairs of flags X, Y with the word constraints of the ordinary finer
(X(s) = 0, X(r) = 0, X(N) = 1, X(r + b) = X(b) + [b = s], Y(t) = 1, Y(v) = 0, Y(r) = [t > 0],
Y(r + b) = Y(b) - [b = t]), the height word hwd(k) >= 1 on [0, N), hwd(v) = hwd(r - 1) = 1, and
nonzero full and proper determinants at the sample letters.
"""
import itertools
import random
from fractions import Fraction

import sympy as sp

rng = random.Random(2)
HV = {n: Fraction(rng.randint(1, 9), rng.randint(1, 5)) for n in range(0, 80)}


def h(n):
    return sp.Rational(HV[n].numerator, HV[n].denominator) if n >= 0 else sp.Integer(0)


def minor(rows, cols):
    if not rows:
        return sp.Integer(1)
    return sp.Matrix([[h(x - y) for y in cols] for x in rows]).det()


def row_record_vs_coframe(r, v, s, t, X, Y):
    n = r + v
    height = lambda k: sum(1 for y in Y if y <= k) - sum(1 for x in X if x <= k)
    if any(height(k) < 1 for k in range(0, n)) or height(v) != 1 or height(r - 1) != 1:
        return None
    rows = [x for x in X if x != n]
    cols = [y for y in Y if y != 0]
    if len(rows) != len(cols):
        return None
    proper = sp.Matrix([[h(i - y) for y in cols] for i in rows])
    full = sp.Matrix([[h(x - y) for y in Y] for x in X])
    if proper.det() == 0 or full.det() == 0:
        return None
    left = sp.Matrix([[h(x - y) for x in rows] for y in cols]).solve(
        sp.Matrix([-h(n - y) for y in cols]))
    coframe = dict(zip(rows, left))
    b0 = [x for x in X if 0 < x < r]
    c0 = [y for y in Y if 0 <= y < r and y != t]
    if len(b0) != len(c0):
        return None
    k = len(b0)
    H = lambda d, m: h(m * r + d)
    d0 = sp.Matrix(k, k, lambda i, j: H(b0[i] - c0[j], 0))
    d1 = sp.Matrix(k, k, lambda i, j: H(b0[i] - c0[j], 1))
    if d0.det() == 0:
        return None
    di = d0.inv()
    hs0 = sp.Matrix([[H(s - c, 0) for c in c0]])
    hs1 = sp.Matrix([[H(s - c, 1) for c in c0]])
    l1 = hs1 * di - hs0 * di * d1 * di
    xw = sorted([x for x in X if 0 < x <= v] + [s])
    yw = [y for y in Y if 0 <= y <= v]
    gamma = minor([x for x in xw if x != s], [y for y in yw if y != t])
    a_vt = minor([x for x in xw if x != v], [y for y in yw if y != t]) if s < v else gamma
    assert gamma != 0
    sign = -1 if (1 + sum(1 for x in X if s < x <= v)) % 2 else 1
    kappa = sign * a_vt / gamma
    return [(b, l1[i], kappa * coframe[b]) for i, b in enumerate(b0)]


def star_coframe(r, v, s, X, Y):
    """Right coframe G*' of the half-turn J* (flags X* = N - Y, Y* = N - X), normalized at t* = v - s."""
    n = r + v
    xs = sorted(n - y for y in Y)
    ys = sorted(n - x for x in X)
    rows2 = [x for x in xs if x != n]
    cols2 = [y for y in ys if y != 0]
    if len(rows2) != len(cols2):
        return None
    t2 = sp.Matrix([[h(i - y) for y in cols2] for i in rows2])
    if t2.det() == 0:
        return None
    g = dict(zip(cols2, t2.solve(sp.Matrix([-h(i) for i in rows2]))))
    g[0] = sp.Integer(1)
    if g.get(v - s, 0) == 0:
        return None
    return {k: val / g[v - s] for k, val in g.items()}


def instances():
    for r, v in [(5, 2), (6, 2), (6, 3), (7, 3), (7, 2)]:
        n = r + v
        for s in range(1, v + 1):
            for t in range(0, v):
                for xb in itertools.product([0, 1], repeat=v):
                    low = {b + 1: xb[b] for b in range(v)}
                    if low[s] != 0 or any(low[b] + (b == s) > 1 for b in range(1, v)):
                        continue
                    for pb in itertools.product([0, 1], repeat=r - v - 1):
                        xs = [b for b in low if low[b]] + [v + 1 + i for i in range(r - v - 1) if pb[i]]
                        xs += [r + b for b in range(1, v) if low[b] + (b == s)] + [n]
                        for ya in itertools.product([0, 1], repeat=v - 1):
                            lowy = {b + 1: ya[b] for b in range(v - 1)}
                            lowy[v] = 0
                            if t > 0 and lowy.get(t, 0) != 1:
                                continue
                            for qb in itertools.product([0, 1], repeat=r - v - 1):
                                ys = [0] + [b for b in lowy if lowy[b]]
                                ys += [v + 1 + i for i in range(r - v - 1) if qb[i]]
                                if t > 0:
                                    ys.append(r)
                                ys += [r + b for b in range(1, v) if lowy[b] - (b == t) == 1]
                                if t == 0 and 0 not in ys:
                                    continue
                                yield r, v, s, t, sorted(set(xs)), sorted(set(ys))


def main():
    checked = 0
    private_rows = 0
    mark_failures = 0
    for r, v, s, t, X, Y in instances():
        res = row_record_vs_coframe(r, v, s, t, X, Y)
        if res is None:
            continue
        checked += 1
        for b, resp, coef in res:
            if b > v:
                assert resp == coef, (r, v, s, t, X, Y, b)
                private_rows += 1
            elif t > 0 and resp != coef:
                mark_failures += 1
    star_rows = 0
    for r, v, s, t, X, Y in instances():
        res = row_record_vs_coframe(r, v, s, t, X, Y)
        gp = star_coframe(r, v, s, X, Y) if res else None
        if gp is None:
            continue
        for b, resp, _ in res:
            if b > v and gp.get(r + v - b, 0) != 0:
                assert resp == -gp[r + v - b], (r, v, s, t, X, Y, b)
                star_rows += 1
    assert star_rows > 100
    assert checked > 100 and private_rows > 100
    assert mark_failures > 0
    print(f"F_1 = -G*' (half-turn right coframe normalized at t* = v - s) at {star_rows} rows")
    print(f"row record = kappa * left coframe at {private_rows} private rows over {checked} finers; "
          f"{mark_failures} low-row failures at t > 0")


if __name__ == "__main__":
    main()
    print("PASS")
