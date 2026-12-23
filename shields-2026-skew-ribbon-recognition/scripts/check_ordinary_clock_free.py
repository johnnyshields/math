r"""OrdinaryClockFree, exactly: is dF_0(inr g)/dR_0 identically zero for the active denominator
inputs g of an ordinary finer, where F_0(inr g) = h_{s-d} - sum_b L0_b h_{b-d}, d = g - delta,
L0 = (h_{s-c})_c D0^{-1}, D0 = (h_{b-c}), the order-zero coefficient of the residual Theta_d?

The alphabet is the ratio P/G of the chart (the clock R_0 = P_s symbolic, the other coordinates
random rationals), so h_m depends on R_0 exactly for m >= s.  For every legal case-(a) mark of a
finer (at most J_CELLS cells) and every 0 < w < r, w != v, the derivative is computed with sympy
for every outside denominator input g (v < g < N, g in Y) and tallied by whether g occurs in an
active entry of the pure-PG skew first matrix (same enumeration as check_ordinary_g_intercept) and
by whether the derivative vanishes.  Asserts that it vanishes at every active g."""
import random
import sys
from fractions import Fraction as Fr

import sympy as sp

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 6
rng = random.Random(31)
R = sp.Symbol('R')


def sym_moments(X, Y, s, t, base, count):
    G = {j: (sp.Integer(1) if j == t else sp.Rational(base['G', j].numerator, base['G', j].denominator))
         for j in Y}
    P = {i: sp.Rational(base['P', i].numerator, base['P', i].denominator)
         for i in range(1, X[0]) if i not in X}
    P[s] = R
    h = [sp.Integer(1)]
    for k in range(1, count):
        h.append(sp.together((P.get(k, 0) - sum(G.get(j, 0) * h[k - j]
                                                 for j in range(1, k + 1))) / G[0]))
    return h


def clock_derivative(J, mk, w, base, d):
    r, v = mk.period, mk.width
    s, t = phases(mk)
    X, Y = betas(J)
    N = X[0]
    XW = sorted(x - r for x in X if x >= r)
    Bm = sorted(x for x in X if v < x < r)
    YW = sorted(y for y in Y if y <= v)
    Cm = sorted(y for y in Y if v < y < r)
    B0 = sorted((set(XW) - {s}) | set(Bm))
    C0 = sorted((set(YW) - {t}) | set(Cm))
    if len(B0) != len(C0):
        return None
    K = 2 * r + N + 4
    h = sym_moments(X, Y, s, t, base, K)
    H = lambda m: h[m] if 0 <= m < K else sp.Integer(0)
    m = len(B0)
    a = H(s - d)
    if m:
        D0 = sp.Matrix(m, m, lambda i, j: H(B0[i] - C0[j]))
        row = sp.Matrix(1, m, lambda i, j: H(s - C0[j]))
        col = sp.Matrix(m, 1, lambda i, j: H(B0[i] - d))
        a = a - (row * D0.inv() * col)[0, 0]
    return sp.simplify(sp.diff(a, R))


def main():
    tally = {}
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
            for w in range(1, r):
                if w == v:
                    continue
                dl = v - w
                Pc = [i for i in range(1, N) if i not in set(X)]
                base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in Pc}
                base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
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
                    continue
                active = {b[1] for a in labels for b in labels
                          if a[0] == 'P' and b[0] == 'G' and A[idx[a]][idx[b]] != 0
                          and a[1] + b[1] == s + r + dl + t}
                for g in [y for y in Y if v < y < N and y - dl > 0]:
                    if r + t - g + dl == 0:
                        continue
                    dv = clock_derivative(J, mk, w, base, g - dl)
                    if dv is None:
                        continue
                    key = ('active g' if g in active else 'inactive g',
                           'dF0/dR = 0' if dv == 0 else 'dF0/dR != 0')
                    tally[key] = tally.get(key, 0) + 1
    for k in sorted(tally):
        print(k, tally[k])
    assert tally.get(('active g', 'dF0/dR = 0'), 0) > 0
    assert not tally.get(('active g', 'dF0/dR != 0')), tally
    print('ALL PASS')


if __name__ == '__main__':
    main()
