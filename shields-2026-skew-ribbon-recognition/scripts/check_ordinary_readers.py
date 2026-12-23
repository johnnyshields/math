r"""Do the two readers of `ph:ordinary-zero` follow from a zero first matrix, as stated in Lean?

Paper section `sec:comparison`, labels ph:finite-block, ph:first-response, ph:ordinary-zero.
Lean: `OrdinaryRowReader`, `OrdinaryColReader` (Cofaces/OrdinaryFold.lean) as the conclusion of
`OrdinaryLink` (Cofaces/ResponseCoface.lean): every response entry independent of every outside
coordinate (the whole first matrix zero) implies

  RowReader:  v < i < N, 0 < i - delta < N, i not a row   =>  i - delta not a row;
  ColReader:  j a column, v < j < N, j != r + t + delta, 0 <= j - delta < N  =>  j - delta a column.

For every legal ordinary finer J through J_CELLS cells with r <= MAX_R, every 0 < w < r, w != v,
the exact first response (`responses` of check_first_matrix.py, with its exact tangent Jacobian)
is sampled at two generic rational points.  An instance is *flat* when the whole Jacobian is zero
at both points.  The script lists, over flat instances only, every violation of either reader,
split by the range the question is about (low x = i - delta <= v, low A = N + delta - j <= v).

Mate-free: the paper's implication also retains the upper-mate implications (ph:UM), which the
Lean `OrdinaryLink` does not.  A violation here is therefore a violation of the Lean statement as
written, not of the paper's lemma.  With the fifth argument `empty` the finers are the empty marks (width 0, phases (0, 0)).
"""
import random
import sys
from fractions import Fraction as Fr

from _gluing_common import compose, empty_mark, intersection_mark, legal, span
from check_first_matrix import _jacobian, _value
from check_two_copy_flags import betas, diagrams, marks, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 6
rng = random.Random(7)


def sample(J, mk):
    X, Y = betas(J)
    base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in range(1, X[0]) if i not in X}
    base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
    base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
    return base


def flat(J, mk, w):
    for _ in range(2):
        res = _jacobian(J, mk, w, sample(J, mk))
        if res is None:
            return None
        if any(v != 0 for row in res[1] for v in row):
            return False
    return True


def violations(J, mk, w):
    r, v = mk.period, mk.width
    s, t = phases(mk)
    X, Y = betas(J)
    N = X[0]
    d = v - w
    rows, cols = set(X), set(Y)
    out = []
    for i in range(v + 1, N):
        if i in rows or not (0 < i - d < N):
            continue
        if (i - d) in rows:
            out.append(('row', i, i - d, 'protected' if i - d == r + s else ('lowx' if i - d <= v else ('private' if i - d < r else 'high'))))
    for j in cols:
        if v < j < N and j != r + t + d and 0 <= j - d < N and (j - d) not in cols:
            out.append(('col', j, j - d, 'lowA' if N + d - j <= v else 'A>v'))
    return out


V_CELLS = int(sys.argv[3]) if len(sys.argv) > 3 else 4


def actual_coarse(J, mk, w):
    """A coarse V (at most V_CELLS cells, span >= 2) whose source E = V o_mk J carries a legal
    mark of width w: the necessary shadow of an actual comparison (mates hold at such an E)."""
    for V in diagrams(V_CELLS):
        if span(V) < 2:
            continue
        try:
            E = compose(V, mk)
        except AssertionError:
            continue
        for om in marks(E):
            try:
                if om.lower and om.width == w and legal(om):
                    return sorted(V), om.case
            except AssertionError:
                continue
    return None


def main():
    stats = {}
    total = flatn = 0
    bad = []
    EMPTY = len(sys.argv) > 5 and sys.argv[5] == 'empty'

    def finers():
        for J in diagrams(J_CELLS):
            if EMPTY:
                mk = empty_mark(J)
                if legal(mk):
                    yield J, mk
                continue
            for cell in J:
                try:
                    mk = intersection_mark(J, cell)
                except AssertionError:
                    continue
                if mk.case == 'a' and legal(mk) and mk.width != 0:
                    yield J, mk

    for J, mk in finers():
        if True:
            if mk.period > MAX_R:
                continue
            r, v = mk.period, mk.width
            for w in range(1, r):
                if w == v:
                    continue
                f = flat(J, mk, w)
                if f is None:
                    continue
                total += 1
                if not f:
                    continue
                flatn += 1
                for viol in violations(J, mk, w):
                    key = (viol[0], viol[3], 'delta>0' if v - w > 0 else 'delta<0')
                    stats[key] = stats.get(key, 0) + 1
                    bad.append((sorted(J), (r, v, phases(mk)), w, viol, mk))
    print(f'instances (nonsingular samples): {total}; flat (zero first matrix): {flatn}')
    print(f'reader violations among flat instances, by (reader, range, sign of delta): {stats}')
    for b in bad[:4]:
        print('  e.g.', b[:4])
    seen = {}
    bad_np = [b for b in bad if b[3][3] != 'protected']
    print(f'violations other than the protected row x = r + s: {len(bad_np)} (of {len(bad)})')
    for J, mkd, w, viol, mk in bad_np:
        seen.setdefault((tuple(J), w, mkd), mk)
    print(f'distinct violating (J, w): {len(seen)}; searching coarse V (<= {V_CELLS} cells) with a legal width-w mark on E')
    actual = 0
    for (J, w, mkd), mk in list(seen.items())[:int(sys.argv[4]) if len(sys.argv) > 4 else 12]:
        got = actual_coarse(frozenset(J), mk, w)
        print('  (J, w, (r,v,(s,t))) =', (list(J), w, mkd), '->', got)
        actual += got is not None
    print(f'violating instances with a legal width-w mark on some E = V o J: {actual}')
    print('NO VIOLATION OFF THE PROTECTED ROW' if not bad_np else 'VIOLATIONS PRESENT')
    assert actual == 0, 'a mate-free reader violation is realized by a legal mark on an actual composition'


def _ok(J, c):
    try:
        intersection_mark(J, c)
        return True
    except AssertionError:
        return False


if __name__ == '__main__':
    main()
