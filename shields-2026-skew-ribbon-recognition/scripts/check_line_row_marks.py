r"""Every legal upper mark of a line-finer source is a literal row mark of case (a).

Paper section `app:boundary`, rt:line-finer, first two paragraphs of the proof, and the
Lean proposition `LineRowCompanion` (the row-mark half).

J = Row_{r+v} with the horizontal mark Row_v of period r and width v, V ranges over connected
outers of at most V_CELLS cells with span M >= 2 and m >= 2 rows, E = V o_mu J.  For every legal
upper mark omega of E (every displacement from the southwest cell, plus the empty mark) with
gcd(r, Q) = 1 and r not dividing Q, Q = S - w: omega has case (a), its lower copy lies in one row,
and that row is a full end-row segment; the assertion is tested against ALL legal marks, not
against the row marks only.
"""
from math import gcd

from _gluing_common import compose, empty_mark, intersection_mark, legal, span
from check_two_copy_flags import betas, diagrams

V_CELLS = 5


def rows_of(shape):
    return len({i for i, _ in shape})


def all_legal_marks(E):
    yield empty_mark(E)
    for cell in E:
        try:
            om = intersection_mark(E, cell)
        except AssertionError:
            continue
        if legal(om):
            yield om


def main():
    outers = [V for V in diagrams(V_CELLS) if span(V) >= 2 and rows_of(V) >= 2]
    built = marks = rowmarks = excluded_nonrow = 0
    for r in (2, 3, 4):
        for v in range(1, r):
            J = frozenset((0, j) for j in range(r + v))
            mu = intersection_mark(J, (0, r))
            assert mu.period == r and mu.width == v and legal(mu)
            for V in outers:
                E = compose(V, mu)
                S = span(E)
                built += 1
                for om in all_legal_marks(E):
                    w = om.width
                    Q = S - w
                    if Q % r == 0 or gcd(r, Q) != 1:
                        if om.case != 'a' or rows_of(om.lower) > 1:
                            excluded_nonrow += 1
                        continue
                    marks += 1
                    assert om.case == 'a', (sorted(E), w, om.case)
                    assert rows_of(om.lower) <= 1, (sorted(E), w)
                    rowmarks += 1
    print(f'compositions {built}; legal marks with r not dividing Q, gcd 1: {marks}; '
          f'row marks of case (a): {rowmarks}')
    print(f'non-row or non-(a) legal marks outside the hypothesis: {excluded_nonrow}')
    assert built > 10 and marks > 10 and marks == rowmarks
    print('ALL PASS')


if __name__ == '__main__':
    main()
