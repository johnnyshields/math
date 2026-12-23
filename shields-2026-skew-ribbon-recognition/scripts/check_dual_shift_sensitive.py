SENS = {'compared': 0, 'jac_changed': 0, 'value_changed': 0}
r"""SENSITIVE VERSION: also asserts that deleting the shift changes some first-response value of J^dagger
(so the check can fail) while no first-matrix entry changes.  Parent description:

LIMIT: the parent script tests nothing about the returned shifts.  Deleting the shift from J, from J^dagger, or from
both leaves every first-matrix entry and the assertion unchanged (mutation-tested over 347 instances), so a PASS
here is the unshifted entry duality only.  Original description follows.

WITH RETURNED SHIFTS: J carries the numerator shift R_j z^(s+jr) (R_1 = 3/7, R_2 = -2/5, constants), J^dagger the
transported denominator shift (-1)^(jr) R_j / R_0 at the same positions (G^dag = I(P)).  Entry-wise opposite duality (ph:gradient, ph:transpose): the numerator block of the first matrix
of an ordinary finer J against the denominator block of the first matrix of its antitranspose J^dag.

`OppositeDualityAnti` asks, for the landing L and L.anti (phases (s, t) and (t, s)), a nonzero
factor kappa and a coordinate homomorphism phi with phi(A^dag_{GG}(g, g')) = kappa A_{PP}(g, g').
The homomorphism is the transport of ph:transpose on the returned coordinates:
    G^dag'_a = (-1)^{a-s} P'_a / R_0,   P^dag'_a = (-1)^{a-s} G'_a / R_0     (a = 0 .. N),
with R_0 = P'_s, G'_t = 1, P'_0 = G'_0.  So the point of J^dag is the transport of a generic point
of J, and the first matrix of J^dag is evaluated at the transported point, with the phases swapped
(the response reader of J^dag uses `s_arg = t`, erased column `s`).

For each legal case (a) finer J through J_CELLS cells (period at most MAX_R) and each 0 < w < r,
w != v, the exact first matrices (Fractions, exact tangent Jacobian) are computed for J at a random
point and for J^dag at the transported point.  The script asserts that the numerator outside
positions of J equal the denominator outside positions of J^dag, and that the ratio
A^dag_GG(g, g') / A_PP(g, g') is, wherever A_PP(g, g') is nonzero, of the form
kappa * eps_g * eps_g' with eps_a = (-1)^{a-s} and one kappa per instance; it counts instances with
a nonzero block and reports the failures.

Both placements of the transported shift of J^dag are asserted: in the denominator (as above) and in
the numerator, where the case (b) chart of `L.anti` carries its returned shift.  The entry duality
does not depend on the placement.
"""
import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cfm
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rng = random.Random(17)


class Mk:
    def __init__(self, r, v, s, t):
        self.period, self.width, self.ph = r, v, (s, t)
        self.lower = True


RJ = {1: Fr(3, 7), 2: Fr(-2, 5)}
PLACE = 'G'
STATE = {}


def moments_shift(J, mk, base, count):
    X, Y = J
    s, t = mk.ph
    G = {j: (Fr(1) if j == t else base['G', j]) for j in Y}
    P = {i: base['P', i] for i in range(1, X[0]) if i not in X}
    P[s] = base['R0']
    for pos, (kind, c) in STATE.get('shift', {}).items():
        if kind == 'P':
            P[pos] = P.get(pos, Fr(0)) + c
        else:
            G[pos] = G.get(pos, Fr(0)) + c
    m = [Fr(1)]
    for k in range(1, count):
        m.append((P.get(k, 0) - sum(G.get(j, 0) * m[k - j] for j in range(1, k + 1))) / G[0])
    return m


cfm._moments = moments_shift
cfm.betas = lambda J: J
cfm.phases = lambda mk: mk.ph


def dual_flags(X, Y):
    N = X[0]
    Xd = sorted(({k for k in range(1, N) if k not in Y} | {N}), reverse=True)
    Yd = sorted(({k for k in range(1, N) if k not in X} | {0}), reverse=True)
    return Xd, Yd


def main():
    inst = nonzero = bad = posbad = 0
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
            for w in range(1, r):
                if w == v:
                    continue
                base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5))
                        for i in range(1, N) if i not in X}
                base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
                base['G', t] = Fr(1)
                R0 = Fr(rng.randint(1, 9), rng.randint(1, 5))
                base['R0'] = R0
                STATE['shift'] = {s + j * r: ('P', RJ[j]) for j in (1, 2)}
                res = cfm._jacobian((X, Y), Mk(r, v, s, t), w, base)
                if res is None:
                    continue
                sg = lambda a: -1 if (a - s) % 2 else 1
                Pfull = {i: base['P', i] for i in range(1, N) if i not in X}
                Pfull[s] = R0
                Pfull[0] = base['G', 0]
                Gfull = {j: base['G', j] for j in Y}
                dual = {}
                for a in range(0, N):
                    if a in Yd and a != 0 or (a == 0):
                        pass
                for a in range(1, N):
                    if a not in Xd:
                        dual['P', a] = sg(a) * Gfull.get(a, Fr(0)) / R0
                for a in Yd:
                    dual['G', a] = sg(a) * Pfull.get(a, Fr(0)) / R0
                dual['G', s] = Fr(1)
                dual['R0'] = sg(t) * Gfull[t] / R0
                STATE['shift'] = {s + j * r: (PLACE, sg(s + j * r) * RJ[j] / R0) for j in (1, 2)}
                res2 = cfm._jacobian((Xd, Yd), Mk(r, v, t, s), w, dual)
                sv = dict(STATE['shift']); STATE['shift'] = {}
                res20 = cfm._jacobian((Xd, Yd), Mk(r, v, t, s), w, dual)
                STATE['shift'] = sv
                if res2 is not None and res20 is not None:
                    SENS['compared'] += 1
                    SENS['jac_changed'] += res2[1] != res20[1]
                    SENS['value_changed'] += res2[0] != res20[0]
                if res2 is None:
                    continue
                inst += 1
                lab1, A1 = list(res[0]), res[1]
                lab2, A2 = list(res2[0]), res2[1]
                P1 = [k for k, l in enumerate(lab1) if l[0] == 'P']
                G2 = [k for k, l in enumerate(lab2) if l[0] == 'G']
                P1.sort(key=lambda k: lab1[k][1])
                G2.sort(key=lambda k: lab2[k][1])
                if [lab1[k][1] for k in P1] != [lab2[k][1] for k in G2]:
                    posbad += 1
                    continue
                kap = None
                ok = True
                any_nz = False
                for a, ka in enumerate(P1):
                    for b, kb in enumerate(P1):
                        x1 = A1[ka][kb]
                        x2 = A2[G2[a]][G2[b]]
                        ga, gb = lab1[ka][1], lab1[kb][1]
                        if x1 == 0 and x2 == 0:
                            continue
                        if x1 == 0 or x2 == 0:
                            ok = False
                            continue
                        any_nz = True
                        q = x2 / x1 * sg(ga) * sg(gb)
                        if kap is None:
                            kap = q
                        elif q != kap:
                            ok = False
                nonzero += any_nz
                if not ok:
                    bad += 1
                    if bad <= 3:
                        print('FAIL', sorted(D), r, v, s, t, w, 'kappa', kap)
    print(f'instances {inst}, with nonzero PP block {nonzero}, position mismatches {posbad}, '
          f'ratio failures {bad}')
    assert inst > 0 and posbad == 0 and bad == 0
    print('dual shift on/off:', SENS)
    assert SENS['compared'] > 0
    assert SENS['value_changed'] > 0, 'insensitive: deleting the shift changes no first response'
    assert SENS['jac_changed'] == 0, 'a first-matrix entry sees the shift'
    print('PASS (sensitive)')


if __name__ == '__main__':
    # The transported shift of J^dag placed in its denominator ('G') and in its numerator ('P', where
    # the case (b) chart of L.anti carries the returned shift): the entry duality holds for both.
    for PLACE in ('G', 'P'):
        print('shift placement:', PLACE)
        main()
