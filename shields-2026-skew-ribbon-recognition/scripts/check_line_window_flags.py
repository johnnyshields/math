r"""Window flags of a legal upper mark of a line-finer source.

Companion to check_line_row_marks.py.  For E = V o_mu Row_{r+v}, every legal mark omega with
gcd(r, Q) = 1 and r not dividing Q: records which of the four open windows carry flags.
Row flags beta_X = X_E (right ends), column flags beta_Y = Y_E.  Reports the counts of marks with
a flag in each of: X in (0, w), Y in (0, w), X in (Q, S), Y in (Q, S).
"""
from math import gcd

from _gluing_common import compose, intersection_mark, span
from check_line_row_marks import all_legal_marks, rows_of
from check_two_copy_flags import betas, diagrams

V_CELLS = 5


def main():
    outers = [V for V in diagrams(V_CELLS) if span(V) >= 2 and rows_of(V) >= 2]
    counts = {'X low': 0, 'Y low': 0, 'X high': 0, 'Y high': 0}
    total = 0
    for r in (2, 3, 4):
        for v in range(1, r):
            J = frozenset((0, j) for j in range(r + v))
            mu = intersection_mark(J, (0, r))
            for V in outers:
                E = compose(V, mu)
                S = span(E)
                XE, YE = betas(E)
                for om in all_legal_marks(E):
                    w = om.width
                    Q = S - w
                    if Q % r == 0 or gcd(r, Q) != 1:
                        continue
                    total += 1
                    counts['X low'] += any(0 < x < w for x in XE)
                    counts['Y low'] += any(0 < y < w for y in YE)
                    counts['X high'] += any(Q < x < S for x in XE)
                    counts['Y high'] += any(Q < y < S for y in YE)
    print(total, counts)
    assert counts['X low'] == 0 and counts['Y high'] == 0
    print('ALL PASS')


if __name__ == '__main__':
    main()
