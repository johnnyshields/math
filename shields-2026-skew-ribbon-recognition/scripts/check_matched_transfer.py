r"""Does the whole-parent equality at domino outers force the two-copy equality at the transferred mark?

Paper `rt:preprocessing` and `ph:activation`.  Landings E = V o_mu J, U = V' o_mu J with V, V'
Schur-equal, span at least 3, not translates.  omega is a legal mark of E of width w, 0 <= w < r,
w != v; omega' is the actual transfer of omega to U (same lower overlap, same width and case,
legal on U).  The original outers are dominoes D, D' in {Row_2, Col_2}, and omega2 is any legal
mark of U of width w.  Whenever the whole parents agree, s(D o_omega E) = s(D' o_omega2 U), the
question is whether s(Row_2 o_omega E) = s(Row_2 o_omega' U).

Output: per (D, D') the number of whole-parent-equal instances, how many have omega2 equal to the
transfer omega', and how many two-copy equalities fail.  Small J only, instance-level time limit.
"""
import sys
import time

from _gluing_common import compose, empty_mark, intersection_mark, legal, schur, span
from check_two_copy_flags import diagrams

OUTER = 5
INNER = 3
ROW2 = frozenset({(0, 0), (0, 1)})
COL2 = frozenset({(0, 0), (1, 0)})
LIMIT = 240.0


def marks(E):
    yield empty_mark(E)
    for cell in E:
        try:
            yield intersection_mark(E, cell)
        except AssertionError:
            continue


def main():
    t0 = time.time()
    classes = {}
    for V in diagrams(OUTER):
        if span(V) >= 3:
            classes.setdefault(schur(V), []).append(V)
    pairs = [(vs[i], vs[j]) for vs in classes.values()
             for i in range(len(vs)) for j in range(i + 1, len(vs))]
    pairs = [(a, b) for a, b in pairs if span(a) == span(b)]
    print('pairs', len(pairs), flush=True)
    stats = {}
    example = None
    for V, V2 in pairs:
        for J in diagrams(INNER):
            for mu in marks(J):
                if not legal(mu):
                    continue
                r = mu.period
                E, U = compose(V, mu), compose(V2, mu)
                mE = [o for o in marks(E) if legal(o)]
                mU = [o for o in marks(U) if legal(o)]
                for om in mE:
                    w = om.width
                    if not (0 <= w < r) or w == mu.width:
                        continue
                    if not om.lower and mu.case in 'cd':
                        continue
                    trans = [o for o in mU if o.width == w and o.case == om.case
                             and frozenset(o.lower) == frozenset(om.lower)]
                    if not trans:
                        stats.setdefault('no-transfer', 0)
                        stats['no-transfer'] += 1
                        continue
                    two = schur(compose(ROW2, om))
                    for D, nD in ((ROW2, 'R'), (COL2, 'C')):
                        sF = schur(compose(D, om))
                        for D2, nD2 in ((ROW2, 'R'), (COL2, 'C')):
                            for om2 in mU:
                                if om2.width != w:
                                    continue
                                if schur(compose(D2, om2)) != sF:
                                    continue
                                is_tr = any(om2 == o for o in trans)
                                key = (nD, nD2, 'transfer' if is_tr else 'other')
                                ok = any(schur(compose(ROW2, o)) == two for o in trans)
                                s = stats.setdefault(key, [0, 0])
                                s[0] += 1
                                if not ok:
                                    s[1] += 1
                                    example = example or (sorted(V), sorted(V2), sorted(J),
                                                          mu.case, w, om.case, nD, nD2)
                if time.time() - t0 > LIMIT:
                    print('TIME LIMIT', flush=True)
                    print(stats, example, flush=True)
                    return
        print('pair done', stats, flush=True)
    print('FINAL (D, D2, which): [whole-parent-equal, twocopy-fails]')
    for k, v in sorted(stats.items(), key=str):
        print(k, v)
    print('first failing example:', example)
    assert stats and example is None and all(v[0] > 0 and v[1] == 0 for v in stats.values()), (
        'two-copy equality fails at a transferred mark', example)


if __name__ == '__main__':
    main()
