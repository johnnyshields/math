r"""Interlacing of the mixed (d) mark and private lists of a source (ph:mixed-compound).

Paper section `sec:comparison`, ph:mixed-compound.  For every legal mixed (d) upper mark omega of
width w < period on a source E = V o_mu J, with phases (t, s) read off the flags, the decreasing
lists pair as x_i >= y_i for the three weak skew blocks that the compound identity inverts:
G_t = JT(X_W, Y_W \ {t}), H = JT(X_W \ {w}, Y_W \ {s, t}) and N = JT(B, C).  This is the
criterion for each determinant to be a nonzero skew Schur function.  Run from scripts/.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from _gluing_common import compose, legal, schur, span
from check_two_copy_flags import betas, diagrams
from check_activation_current import marks

OUTER = int(sys.argv[1]) if len(sys.argv) > 1 else 4
INNER = int(sys.argv[2]) if len(sys.argv) > 2 else 4


def inter(X, Y):
    X = sorted(X, reverse=True)
    Y = sorted(Y, reverse=True)
    return len(X) == len(Y) and all(x >= y for x, y in zip(X, Y))


def main():
    seen = 0
    bad = {'G': 0, 'H': 0, 'N': 0}
    for V in diagrams(OUTER):
        if span(V) < 2:
            continue
        for J in diagrams(INNER):
            for mu in marks(J):
                if not legal(mu):
                    continue
                r = mu.period
                E = compose(V, mu)
                for om in marks(E):
                    if not (legal(om) and om.lower and om.case == 'd'):
                        continue
                    w = om.width
                    if not (0 <= w < r):
                        continue
                    Q = span(E) - w
                    X, Y = betas(E)
                    lowY = [y for y in Y if y <= w]
                    slots = sorted(y for y in lowY if (Q + y) not in Y)
                    if len(slots) != 2:
                        continue
                    t, s = slots
                    XW = [x for x in X if x <= w]
                    B = [x for x in X if w < x < Q]
                    C = [y for y in Y if w < y < Q]
                    seen += 1
                    bad['G'] += not inter(XW, [y for y in lowY if y != t])
                    bad['H'] += not inter([x for x in XW if x != w],
                                          [y for y in lowY if y not in (s, t)])
                    bad['N'] += not inter(B, C)
    print('cases', seen, 'failures', bad)
    assert seen > 0 and not any(bad.values())
    print('ALL PASS')


if __name__ == '__main__':
    main()
