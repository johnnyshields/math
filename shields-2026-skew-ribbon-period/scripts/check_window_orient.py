r"""Paper label `eq:capped-core-quotient` (`prop:noncell-realization`): orientation of matched end windows at a coincident mark.

For empty or ordinary-(a) coincident legal marks zeta1, zeta2 of one period d and small connected
outers V1, V2, put E = zeta1 o V1, U = zeta2 o V2 and test the matched end windows (first-end
window at q = d q' and the same for the half-turns) for q' = 1, 2, 3.  Reports whether the windows
force zeta1 = zeta2 or zeta1 = rot zeta2 (as marks, inner up to translation), and the one-sided
variants.  Asserts the verdict printed at the bottom.
"""
import sys
from collections import defaultdict
from _gluing_common import (compose, normalize, rotate, rotated_mark, is_connected_skew, span)
from _mark_builders import diagrams, betas, marks, phases

NIN = int(sys.argv[1]) if len(sys.argv) > 1 else 7
NOUT = int(sys.argv[2]) if len(sys.argv) > 2 else 3


def coincident(mk):
    if not mk.lower:
        return True
    return mk.case == 'a' and phases(mk)[0] == phases(mk)[1]


def endwin(E, U, q):
    xE, yE = betas(E)
    xU, yU = betas(U)
    return all(x in xU for x in xE if 0 < x < q) and all(y in yE for y in yU)


def matched(E, U, q):
    return endwin(E, U, q) and endwin(rotate(E), rotate(U), q)


def mkey(mk):
    return (mk.inner, mk.lower, mk.displacement, mk.case)


zetas = defaultdict(list)
for E in diagrams(NIN):
    for mk in marks(E):
        if coincident(mk):
            zetas[mk.period].append(mk)
outers = list(diagrams(NOUT, 1)) + [frozenset({(0, 0)})]
cache = {}


def comp(mk, V):
    k = (mkey(mk), V)
    if k not in cache:
        try:
            cache[k] = compose(V, mk)
        except AssertionError:
            cache[k] = None
    return cache[k]


tot = defaultdict(int)
kind = defaultdict(int)
bad = {}
for d, zs in sorted(zetas.items()):
    for z1 in zs:
        for z2 in zs:
            same = mkey(z1) == mkey(z2)
            rr = mkey(rotated_mark(z1)) == mkey(z2)
            for V1 in outers:
                E = comp(z1, V1)
                if E is None:
                    continue
                for V2 in outers:
                    U = comp(z2, V2)
                    if U is None:
                        continue
                    for qq in (1, 2, 3):
                        if matched(E, U, d * qq):
                            tot[qq] += 1
                            kind[qq, 'same' if same else ('rot-only' if rr else 'other')] += 1
                            if not (same or rr):
                                bad.setdefault(qq, []).append(
                                    (d, len(z1.inner) + len(z2.inner), sorted(z1.inner), z1.lower and sorted(z1.lower),
                                     sorted(V1), sorted(z2.inner), z2.lower and sorted(z2.lower), sorted(V2)))
for qq in (1, 2, 3):
    print("q'=%d: matched pairs %d, not (same or rotated mark): %d" % (qq, tot[qq], len(bad.get(qq, []))))
    print("   kinds:", {k[1]: v for k, v in kind.items() if k[0] == qq})
    for b in sorted(bad.get(qq, []), key=lambda t: t[1])[:3]:
        print("   smallest:", b)
# Verdict.  (i) Marks of the same kind (both empty or both positive coincident) whose composites
# have matched end windows at any q = d q' have equal inners.  (ii) The only exceptions are an empty
# mark against a positive coincident mark at q' = 1, where the windows are the windows of the inners.
# (iii) The half-turn of a mark is never needed: no pair is rotated-only.
for qq in (1, 2, 3):
    for b in bad.get(qq, []):
        assert qq == 1 and (not b[3]) != (not b[6]), ("same-kind or q'>=2 failure", qq, b)
assert not any(k[1] == 'rot-only' for k in kind)
assert bad.get(1), "expected the empty-versus-positive exception at q' = 1"
assert all(tot[q] > 0 for q in (1, 2, 3))
print("PASS")
