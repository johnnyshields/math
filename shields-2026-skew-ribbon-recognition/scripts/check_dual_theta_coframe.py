r"""The order-one residual of the antitranspose J^dag as a coframe sum (ph:gradient, ph:transpose).

Companion of check_opposite_duality_entries.py: the point of J^dag is the transport of a generic
point of J, and the response reader of J^dag runs the case (a) code with the swapped phases
(S, T) = (t, s) = (0, v), clock at 0 and erased column v.  At that point, with `h` the letters of
J^dag, `Theta_d = h_{S-d} - L h_{B0-d}` the residual of the case (a) code on the flags (X^dag, Y^dag)
and `cf` the left coframe of J^dag (`cf_N = 1`, `sum_x cf_x h_{x-y} = 0` for every column y != 0 of
J^dag), the script records for every outside denominator position g and d = g - delta whether

    [u^1] Theta_d  ==  sum_{x in X^dag} cf_x h_{x-d}          (the (v, 0) closed form)

holds.  It does not in general at S = 0; what holds on every instance is the normalized form

    cf_{r+S} * [u^1] Theta_d  ==  sum_{x in X^dag} cf_x h_{x-d},

with `r + S` a row of J^dag, which is asserted.
"""
import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cfm
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases
from check_opposite_duality_entries import Mk, dual_flags

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rng = random.Random(23)


def dual_point(X, Y, N, s, t, base):
    R0 = base['R0']
    sg = lambda a: -1 if (a - s) % 2 else 1
    Xd, Yd = dual_flags(X, Y)
    Pfull = {i: base['P', i] for i in range(1, N) if i not in X}
    Pfull[s] = R0
    Pfull[0] = base['G', 0]
    Gfull = {j: base['G', j] for j in Y}
    dual = {}
    for a in range(1, N):
        if a not in Xd:
            dual['P', a] = sg(a) * Gfull.get(a, Fr(0)) / R0
    for a in Yd:
        dual['G', a] = sg(a) * Pfull.get(a, Fr(0)) / R0
    dual['G', s] = Fr(1)
    dual['R0'] = sg(t) * Gfull[t] / R0
    return Xd, Yd, dual


def theta_data(Xd, Yd, r, v, S, T, dual, d):
    """Return ([u^0], [u^1]) of Theta_d and the letter function h of the case (a) code on (Xd, Yd)."""
    N = Xd[0]
    XW = sorted(x - r for x in Xd if x >= r)
    Bm = sorted(x for x in Xd if v < x < r)
    YW = sorted(y for y in Yd if y <= v)
    Cm = sorted(y for y in Yd if v < y < r)
    K = 2 * r + N + 4
    cfm.betas = lambda J: J
    cfm.phases = lambda mk: mk.ph
    h = cfm._moments((Xd, Yd), Mk(r, v, S, T), dual, K)

    def Hm(m, n):
        return h[n * r + m] if 0 <= n * r + m < K else Fr(0)
    B0 = sorted((set(XW) - {S}) | set(Bm))
    C0 = sorted((set(YW) - {T}) | set(Cm))
    if len(B0) != len(C0):
        return None
    m = len(B0)
    L0 = L1 = []
    if m:
        D0 = [[Hm(b - c, 0) for c in C0] for b in B0]
        D1 = [[Hm(b - c, 1) for c in C0] for b in B0]
        D0i = cfm.solve(D0, [[Fr(int(i == j)) for j in range(m)] for i in range(m)])
        if D0i is None:
            return None
        L0 = cfm.mm([[Hm(S - c, 0) for c in C0]], D0i)[0]
        t1 = cfm.mm([L0], D1)[0]
        L1 = cfm.mm([[Hm(S - c, 1) - x for c, x in zip(C0, t1)]], D0i)[0]
    a = [Hm(S - d, 0), Hm(S - d, 1)]
    if m:
        h0 = [Hm(b - d, 0) for b in B0]
        h1 = [Hm(b - d, 1) for b in B0]
        a = [a[0] - sum(x * y for x, y in zip(L0, h0)),
             a[1] - sum(x * y + z * u for x, y, z, u in zip(L0, h1, L1, h0))]
    return a, (lambda k: h[k] if 0 <= k < K else Fr(0))


def left_coframe(Xd, Yd, h):
    """cf on Xd with cf_N = 1 and sum_x cf_x h(x-y) = 0 for the columns y != 0 of Yd."""
    N = Xd[0]
    xs = [x for x in Xd if x != N]
    ys = [y for y in Yd if y != 0]
    if len(xs) != len(ys):
        return None
    if not xs:
        return {N: Fr(1)}
    A = [[h(x - y) for x in xs] for y in ys]
    rhs = [[-h(N - y)] for y in ys]
    sol = cfm.solve(A, rhs)
    if sol is None:
        return None
    cf = {x: sol[i][0] for i, x in enumerate(xs)}
    cf[N] = Fr(1)
    return cf


def main():
    inst = closed = ratio_const = fail = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(D)
            N = X[0]
            base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5))
                    for i in range(1, N) if i not in X}
            base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
            base['G', t] = Fr(1)
            base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
            Xd, Yd = dual_flags(X, Y)
            if len(Xd) != len(Yd):
                continue
            Xd, Yd, dual = dual_point(X, Y, N, s, t, base)
            S, T = t, s
            ratios = []
            ok_all = True
            for g in [g for g in Yd if v < g < N]:
                for w in range(1, r):
                    if w == v:
                        continue
                    d = g - (v - w)
                    res = theta_data(Xd, Yd, r, v, S, T, dual, d)
                    if res is None:
                        continue
                    (th0, th1), h = res
                    cf = left_coframe(Xd, Yd, h)
                    if cf is None:
                        continue
                    rhs = sum(c * h(x - d) for x, c in cf.items())
                    inst += 1
                    norm = cf.get(r + S)
                    assert norm is not None and norm != 0, ('r + S is not a row of J^dag', sorted(D), r, v)
                    assert th1 * norm == rhs, ('normalized closed form', sorted(D), r, v, S, T, g, w)
                    if th1 == rhs:
                        closed += 1
                    else:
                        ok_all = False
                        if rhs != 0:
                            ratios.append((r + S, th1 / rhs, cf.get(r + S)))
            if ratios and len({q for _, q, _ in ratios}) == 1:
                ratio_const += 1
            if not ok_all:
                fail += 1
    print(f'(d, g) instances {inst}: closed form holds {closed}; marks with failures {fail}; '
          f'failures with a constant ratio {ratio_const}')
    assert inst > 0
    print('DONE')


if __name__ == '__main__':
    main()
