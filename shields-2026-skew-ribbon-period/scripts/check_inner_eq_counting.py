r"""Paper label `prop:noncell-realization` (`eq:capped-core-quotient`): the two inner windows identify the inners.

For legal marks of one period d that are both empty or both ordinary-(a) coincident, with inner
spans d + w < 2d, the window comparison of the inners and of their half-turns forces equal beta
lists.  Checks the counting route: (1) |Y cap [0,d)| = |X cap (0,d)| + 1 for every such mark, so
the two one-sided inclusions of each window pair are equalities on the window; (2) the bottom
window [0,d) and the top window (s-d, s] of the lists together cover [0,s]; (3) the spans of the
two inners agree whenever both windows hold; (4) the lists then agree.
"""
import sys
from collections import defaultdict
from _gluing_common import rotate
from _mark_builders import diagrams, betas, marks, phases

NIN = int(sys.argv[1]) if len(sys.argv) > 1 else 8


def coincident(mk):
    return (not mk.lower) or (mk.case == 'a' and phases(mk)[0] == phases(mk)[1])


def spanE(E):
    return max(betas(E)[0])


zs = defaultdict(list)
for E in diagrams(NIN):
    for mk in marks(E):
        if coincident(mk):
            X, Y = betas(E)
            s = max(X)
            d = mk.period
            if s < 2 * d:
                zs[d, bool(mk.lower)].append((mk, set(X), set(Y), s))
cnt = 0
for (d, kd), L in zs.items():
    for mk, X, Y, s in L:
        assert len([y for y in Y if 0 <= y < d]) == len([x for x in X if 0 < x < d]) + 1, (d, sorted(X), sorted(Y))
    for a in L:
        for b in L:
            def win(P, Q):
                return all(x in Q[1] for x in P[1] if 0 < x < d) and all(y in P[2] for y in Q[2] if y < d)
            def rot(P):
                X, Y = P[1], P[2]
                s = P[3]
                return (None, {s - y for y in Y}, {s - x for x in X}, s)
            if win(a, b) and win(rot(a), rot(b)):
                cnt += 1
                assert a[3] == b[3], ("span differs", d, sorted(a[1]), sorted(b[1]))
                assert a[1] == b[1] and a[2] == b[2], ("lists differ", d, sorted(a[1]), sorted(b[1]))
                assert a[3] - d < d
print("pairs with both windows:", cnt, "PASS")
