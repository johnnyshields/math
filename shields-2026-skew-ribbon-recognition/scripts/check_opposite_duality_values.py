r"""VALUE-LEVEL shape of the entry duality at neutral points (ph:first-response, ph:transpose).

At the neutral point (no returned shift) of an ordinary finer J, with J^dag at the transported point,
let V1_p be the first response of J at the numerator outside position p and V2_g that of J^dag at the
denominator outside position g = p.  With kappa the single factor of the entry duality and
U_g = eps_g R_0 V2_g (eps_a = (-1)^(a-s)), the script asserts that
    U_g - kappa V1_p
takes the same value at two points that share every non-outside coordinate (the low P_i, G_j with
i, j <= v, G_t = 1, R_0) and differ in the outside coordinates.  This is the value-level statement
phi(F_1^N(anti, g)) = kappa' F_1^N(J, p) + c with c free of the outside coordinates, whose
derivative is the entry duality of check_opposite_duality_entries.py.
"""
import random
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


def main():
    inst = nonzero = bad = nzt = 0
    MUT = len(sys.argv) > 3 and sys.argv[3] == 'mutate'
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
            if ONLYT and t == 0:
                continue
            X, Y = betas(D)
            N = X[0]
            Xd, Yd = dual_flags(X, Y)
            if len(Xd) != len(Yd):
                continue
            sg = lambda a: -1 if (a - s) % 2 else 1
            for w in range(1, r):
                if w == v:
                    continue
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
                b1, b2 = point(), point()
                for b in (b1, b2):
                    hmom = cfm._moments((X, Y), Mk(r, v, s, t), b, N + 1)
                    Mm = sp.Matrix(len(X), len(Y), lambda i, j: hmom[X[i] - Y[j]] if X[i] - Y[j] >= 0 else 0)
                    assert Mm.det() == 0
                outs = []
                for b in (b1, b2):
                    r1 = cfm._jacobian((X, Y), Mk(r, v, s, t), w, b)
                    r2 = cfm._jacobian((Xd, Yd), Mk(r, v, t, s), w,
                                       transport(X, Y, Xd, Yd, b, R0, s, t, N))
                    if r1 is None or r2 is None:
                        outs = None
                        break
                    outs.append((r1, r2))
                if outs is None:
                    continue
                inst += 1
                (r1a, r2a), (r1b, r2b) = outs
                lab1, A1 = list(r1a[0]), r1a[1]
                lab2, A2 = list(r2a[0]), r2a[1]
                P1 = sorted([k for k, l in enumerate(lab1) if l[0] == 'P' and l[1] > v],
                            key=lambda k: lab1[k][1])
                G2 = sorted([k for k, l in enumerate(lab2) if l[0] == 'G' and l[1] > v],
                            key=lambda k: lab2[k][1])
                if [lab1[k][1] for k in P1] != [lab2[k][1] for k in G2]:
                    continue
                kap = None
                for a, ka in enumerate(P1):
                    for b_, kb in enumerate(P1):
                        x1, x2 = A1[ka][kb], A2[G2[a]][G2[b_]]
                        if x1 != 0 and x2 != 0:
                            kap = x2 / x1 * sg(lab1[ka][1]) * sg(lab1[kb][1])
                if kap is None:
                    continue
                nonzero += 1
                nzt += t != 0
                for a, ka in enumerate(P1):
                    g = lab1[ka][1]
                    cs = []
                    for (ra, rb) in ((r1a, r2a), (r1b, r2b)):
                        V1 = ra[0][lab1[ka]]
                        V2 = rb[0][lab2[G2[a]]]
                        if MUT and (ra is r1b):
                            V2 += 1
                        cs.append(sg(g) * R0 * V2 - kap * V1)
                    if cs[0] != cs[1]:
                        bad += 1
                        if bad <= 3:
                            print('FAIL', sorted(D), r, v, s, t, w, g, cs)
    print(f'instances {inst}, with nonzero PP block {nonzero}, value-shape failures {bad}, nonzero with t != 0: {nzt}')
    assert nonzero > 0 and bad == 0
    print('PASS')


if __name__ == '__main__':
    main()
