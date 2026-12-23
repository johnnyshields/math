r"""The returned low equation A_{w,0}(W) = A_{v,delta}(W) at actual landings of ph:endpoint-splice.

Paper section `app:endpoints`, `ph:endpoint-splice`, `ph:mixed-upper-sign`.  Landings are those of
`check_activation_current.py`: E = V o_mu J, U = V' o_mu J, V, V' Schur-equal connected of span at
least 3 and not translates, mu a legal ordinary case-(a) mark of a small J with phases (s, t) = (v, 0),
omega, omega' legal marks of E and U of one width 0 < w < v with equal whole parents (so the raised
currents agree, as `check_activation_current.py` asserts).  For each such landing the signed cofactors
A_{w,0}(W) and A_{v,delta}(W), delta = v - w, of the Jacobi-Trudi matrix of the lower diagram
W = (X_J cap [1, v]) u {v}, (Y_J cap [0, v]) u {0} are compared at random letters modulo a 61-bit
prime (a missing label reads as zero).  Reported: the landings by (upper case, equality).  Source
minimality of the chart is not imposed, as in `check_activation_current.py`.  Optional arguments: the
cell bounds of V and of J (defaults 5 and 6: 33 landings, about a minute; the finer needs v >= 2).
"""
import random
import sys

from _gluing_common import compose, intersection_mark, legal, schur, span, empty_mark
from check_activation_current import ROW2, diagrams
from check_self_inner_scalar import P, minor
from check_two_copy_flags import betas, phases

OUTER = int(sys.argv[1]) if len(sys.argv) > 1 else 5
INNER = int(sys.argv[2]) if len(sys.argv) > 2 else 6


def marks(E):
    yield empty_mark(E)
    for cell in E:
        try:
            yield intersection_mark(E, cell)
        except AssertionError:
            continue


def main():
    rng = random.Random(21)
    h = [1] + [rng.randrange(1, P) for _ in range(200)]
    hh = lambda m: 0 if m < 0 else h[m]
    classes = {}
    for V in diagrams(OUTER):
        if span(V) >= 3:
            classes.setdefault(schur(V), []).append(V)
    pairs = [(vs[i], vs[j]) for vs in classes.values() for i in range(len(vs))
             for j in range(i + 1, len(vs)) if span(vs[i]) == span(vs[j])]
    tab = {}
    ex = []
    for V, V2 in pairs:
        for J in diagrams(INNER):
            X, Y = betas(J)
            for mu in marks(J):
                if mu.case != 'a' or not mu.lower or not legal(mu):
                    continue
                v = mu.width
                if phases(mu) != (v, 0):
                    continue
                XW = sorted({x for x in X if 1 <= x <= v} | {v}, reverse=True)
                YW = sorted({y for y in Y if 0 <= y <= v} | {0}, reverse=True)
                if len(XW) != len(YW):
                    continue
                A = [[hh(x - y) for y in YW] for x in XW]

                def cof(x, y):
                    if x not in XW or y not in YW:
                        return 0
                    i, j = XW.index(x), YW.index(y)
                    return (-1) ** (i + j) * minor(A, i, j) % P

                E, U = compose(V, mu), compose(V2, mu)
                mE = [o for o in marks(E) if legal(o)]
                mU = [o for o in marks(U) if legal(o)]
                for om in mE:
                    w = om.width
                    if not (0 < w < v) or not om.lower:
                        continue
                    for om2 in mU:
                        if om2.width != w or not om2.lower:
                            continue
                        if schur(compose(ROW2, om)) != schur(compose(ROW2, om2)):
                            continue
                        eq = cof(w, 0) == cof(v, v - w)
                        key = (om.case, eq)
                        tab[key] = tab.get(key, 0) + 1
                        if not eq and len(ex) < 3:
                            ex.append((sorted(V), sorted(V2), sorted(J), v, w, om.case))
    for k, c in sorted(tab.items()):
        print('(upper case, A_{w,0}(W) = A_{v,delta}(W))', k, c)
    print('first violations:', ex)
    assert tab, 'no landing with a finer of phases (v, 0) and an ordinary upper of width 0 < w < v'
    assert not ex, 'the returned low equation fails at an actual landing'


if __name__ == '__main__':
    main()
