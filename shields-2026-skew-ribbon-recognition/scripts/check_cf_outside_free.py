r"""OUTSIDE-FREENESS of the normalizing coframe values (ph:first-response, ph:transpose).

At neutral points of an ordinary finer J (no returned shift) and the transported point of J^dag,
let cf be the left null vector of M = (h_{x-y})_{x in X, y in Y}, normalized by cf_N = 1, and cf^dag
that of J^dag.  For two points sharing every non-outside coordinate (the P_i, G_j with i, j <= v,
G_t = 1, R_0) and differing in the outside ones, the script counts how often
  (i) cf_{r+s} (J) is equal at the two points,
 (ii) cf^dag_{r+t} (J^dag) is equal at the two points,
(iii) the ratio cf_{r+s} / cf^dag_{r+t} is equal at the two points,
and asserts the one that the entry duality needs (see the output).
"""
import random
import sympy as sp
import sympy as sp
import sys
from fractions import Fraction as Fr

import check_first_matrix as cfm
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rng = random.Random(17)
ONLYT = len(sys.argv) > 4 and sys.argv[4] == 'tnonzero'


class Mk:
    def __init__(self, r, v, s, t):
        self.period, self.width, self.ph = r, v, (s, t)
        self.lower = True


cfm.betas = lambda J: J
cfm.phases = lambda mk: mk.ph


def dual_flags(X, Y):
    N = X[0]
    Xd = sorted(({k for k in range(1, N) if k not in Y} | {N}), reverse=True)
    Yd = sorted(({k for k in range(1, N) if k not in X} | {0}), reverse=True)
    return Xd, Yd


def transport(X, Y, Xd, Yd, base, r0, s, t, N):
    sg = lambda a: -1 if (a - s) % 2 else 1
    Pfull = {i: base['P', i] for i in range(1, N) if i not in X}
    Pfull[s] = base['R0']
    Pfull[0] = base['G', 0]
    Gfull = {j: base['G', j] for j in Y}
    dual = {}
    for a in range(1, N):
        if a not in Xd:
            dual['P', a] = sg(a) * Gfull.get(a, Fr(0)) / base['R0']
    for a in Yd:
        dual['G', a] = sg(a) * Pfull.get(a, Fr(0)) / base['R0']
    dual['G', s] = Fr(1)
    dual['R0'] = sg(t) * Gfull[t] / base['R0']
    return dual


def transport(X, Y, Xd, Yd, base, r0, s, t, N):
    sg = lambda a: -1 if (a - s) % 2 else 1
    Pfull = {i: base['P', i] for i in range(1, N) if i not in X}
    Pfull[s] = base['R0']
    Pfull[0] = base['G', 0]
    Gfull = {j: base['G', j] for j in Y}
    dual = {}
    for a in range(1, N):
        if a not in Xd:
            dual['P', a] = sg(a) * Gfull.get(a, Fr(0)) / base['R0']
    for a in Yd:
        dual['G', a] = sg(a) * Pfull.get(a, Fr(0)) / base['R0']
    dual['G', s] = Fr(1)
    dual['R0'] = sg(t) * Gfull[t] / base['R0']
    return dual


def cfvec(X, Y, mk, base, count):
    h = cfm._moments((X, Y), mk, base, count)
    M = sp.Matrix(len(X), len(Y), lambda i, j: h[X[i] - Y[j]] if X[i] - Y[j] >= 0 else 0)
    ns = M.T.nullspace()
    if len(ns) != 1 or ns[0][0] == 0:
        return None
    v = ns[0] / ns[0][0]
    return {X[i]: v[i] for i in range(len(X))}


def main():
    inst = ci = cd = cr = nzt = allx = 0
    hyp = {'x>=r': 0, 'x>=r+s': 0, 'x in r+X_low(<=v)': 0, 'x<=v': 0}
    tot = dict.fromkeys(hyp, 0)
    viol = dict.fromkeys(hyp, 0)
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
            Xd, Yd = dual_flags(X, Y)
            if len(Xd) != len(Yd):
                continue
            w = 1
            rnd = lambda: Fr(rng.randint(1, 9), rng.randint(1, 5))
            low = {('P', i): rnd() for i in range(1, v + 1) if i not in X}
            lowG = {('G', j): rnd() for j in Y if j <= v}
            R0 = rnd()

            def point():
                b = dict(low)
                b.update(lowG)
                for i in range(v + 1, N):
                    if i not in X:
                        b['P', i] = rnd()
                for j in Y:
                    if j > v:
                        b['G', j] = rnd()
                b['G', t] = Fr(1)
                b['R0'] = R0
                return b
            vals = []
            for b in (point(), point()):
                c1 = cfvec(X, Y, Mk(r, v, s, t), b, N + 1)
                c2 = cfvec(Xd, Yd, Mk(r, v, t, s), transport(X, Y, Xd, Yd, b, R0, s, t, N), N + 1)
                if c1 is None or c2 is None or (r + s) not in c1 or (r + t) not in c2 or c2[r + t] == 0:
                    vals = None
                    break
                vals.append((c1[r + s], c2[r + t], c1))
            if vals is None:
                continue
            inst += 1
            nzt += t != 0
            allx += vals[0][2] == vals[1][2]
            eq = {x for x in vals[0][2] if vals[0][2][x] == vals[1][2][x]}
            for name, pred in (('x>=r', lambda x: x >= r), ('x>=r+s', lambda x: x >= r + s),
                               ('x in r+X_low(<=v)', lambda x: x >= r and x - r <= v),
                               ('x<=v', lambda x: x <= v)):
                for x in vals[0][2]:
                    if pred(x):
                        tot[name] += 1
                        viol[name] += x not in eq
            ci += vals[0][0] == vals[1][0]
            cd += vals[0][1] == vals[1][1]
            cr += vals[0][0] / vals[0][1] == vals[1][0] / vals[1][1]
    print(f'instances {inst}: cf_(r+s) equal {ci}, cf^dag_(r+t) equal {cd}, ratio equal {cr}; whole cf vector equal {allx} (sensitivity control); t != 0: {nzt}')
    for k in hyp:
        print(f'  rows with {k}: {tot[k]}, outside-dependent: {viol[k]}')
    assert inst > 0 and ci == inst and cd == inst and cr == inst and allx < inst


if __name__ == '__main__':
    main()
