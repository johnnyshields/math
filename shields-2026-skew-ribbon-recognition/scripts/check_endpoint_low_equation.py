r"""The returned low equation A_{w,0}(W) = A_{v,delta}(W) of ph:endpoint-splice (and ph:mixed-upper-sign).

Paper section `app:endpoints`, `ph:endpoint-splice`, `ph:mixed-upper-sign`.  For every connected J with
a legal ordinary case-(a) mark of phases (s, t) = (v, 0) (so X_W = (X_J cap [1, v]) u {v}, Y_W = (Y_J cap [0, v]) u {0})
and every 0 < w < v, delta = v - w, the signed cofactors A_{w,0}(W) and A_{v,delta}(W) of the
Jacobi-Trudi matrix of W (a missing row or column label reads as zero) are compared at random letters
modulo a 61-bit prime.  Reported: the pairs (flags condition w in X_W <=> delta in Y_W, equality).  The
paper asserts the equality only at an actual landing, where it implies the flag equivalence; here the
equivalence is the necessary condition, and the script asserts that the equality never holds without it
and that, where the equivalence holds with both labels present, the two cofactors are nonzero.
"""
import random
import sys

from check_self_inner_scalar import P, det_mod, minor
from check_two_copy_flags import betas, diagrams, marks, phases

JCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8


def main():
    rng = random.Random(8)
    h = [1] + [rng.randrange(1, P) for _ in range(200)]
    hh = lambda m: 0 if m < 0 else h[m]
    tab = {}
    seen = set()
    for J in diagrams(JCELLS):
        X, Y = betas(J)
        for mu in marks(J):
            if mu.case != 'a' or not mu.lower:
                continue
            v = mu.width
            if phases(mu) != (v, 0):
                continue
            XW = sorted({x for x in X if 1 <= x <= v} | {v}, reverse=True)
            YW = sorted({y for y in Y if 0 <= y <= v} | {0}, reverse=True)
            if len(XW) != len(YW):
                continue
            key = (tuple(XW), tuple(YW))
            A = [[hh(x - y) for y in YW] for x in XW]
            n = len(XW)

            def cof(x, y):
                if x not in XW or y not in YW:
                    return 0
                i, j = XW.index(x), YW.index(y)
                return (-1) ** (i + j) * minor(A, i, j) % P

            for w in range(1, v):
                d = v - w
                k2 = key + (w,)
                if k2 in seen:
                    continue
                seen.add(k2)
                flags = (w in XW) == (d in YW)
                present = (w in XW) and (d in YW)
                eq = cof(w, 0) == cof(v, d)
                nz = cof(w, 0) != 0 and cof(v, d) != 0
                kk = (flags, present, eq, nz)
                tab[kk] = tab.get(kk, 0) + 1
    for k, c in sorted(tab.items()):
        print('(flags equivalent, both present, equal, both nonzero)', k, c)
    assert tab
    assert not any(k[2] and not k[0] for k in tab), 'equal cofactors without the flag equivalence'
    assert not any(k[1] and not k[3] for k in tab), 'a present mark cofactor vanishes'


if __name__ == '__main__':
    main()
