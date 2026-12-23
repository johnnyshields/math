r"""Paper labels `eq:capped-core-quotient`, `prop:noncell-realization` (strengthened induction, orientation
and gauge steps).

The induction retains a literal quotient through the SUPPLIED fine mark.  Matched end windows pin only the
inner diagram of a transport (`inner_windows_eq`), and a diagram can carry several legal marks of one
period and width.  Measured on every empty or ordinary-(a) coincident mark of every inner up to 8 cells:

(1) MARK AMBIGUITY.  How many inners carry two distinct legal marks of equal period and width (an
    "ordinary double"); the count is printed and asserted positive, so equality of inners does not give
    equality of marks.
(2) LITERAL THROUGH THE OTHER MARK.  For a composite E = J o_nu1 U with a second legal mark nu2 of the
    same inner, period and width, whether E is also a literal composite through nu2.  Asserted TRUE for
    every pair in range: a second mark of one inner (the ordinary double) gives the same composites.
(3) ORIENTATION.  For E = rot(J o_nu U) with the matched end windows of (E, U) at the period, E is a
    literal composite through nu itself (asserted; the failures, if any, are printed).
"""
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, rotate  # noqa: E402
from _mark_builders import betas, diagrams, marks  # noqa: E402
from check_literal_agrees_recursion import matched  # noqa: E402


def key(mk):
    return (frozenset(mk.lower), frozenset(mk.upper), mk.case, mk.displacement)


def main():
    cnt = Counter()
    outers = list(diagrams(4, 2))
    for U in diagrams(8, 2):
        ms = list(marks(U))
        by = {}
        for m in ms:
            by.setdefault((m.period, m.width), []).append(m)
        for grp in by.values():
            for a in grp:
                if len(set(key(x) for x in grp)) > 1:
                    cnt['inner-with-two-marks'] += 1
                    break
            seen = []
            for a in grp:
                if key(a) not in seen:
                    seen.append(key(a))
            if len(seen) > 1:
                for a in grp:
                    for b in grp:
                        if key(a) == key(b):
                            continue
                        cnt['ordered-pairs-same-inner-period-width-phase'] += 1
                        lits_b = {frozenset(compose(J, b)) for J in outers}
                        for J in outers:
                            if frozenset(compose(J, a)) not in lits_b:
                                cnt['literal-through-a-not-through-b'] += 1
                                break
        for m in ms:
            q = m.period
            lits = {frozenset(compose(J, m)) for J in outers}
            for J in outers:
                E = rotate(compose(J, m))
                if matched(E, m.inner, q):
                    cnt['rot-windows-hold'] += 1
                    if frozenset(E) in lits:
                        cnt['rot-windows-hold-literal'] += 1
                    else:
                        cnt['rot-windows-hold-NOT-literal'] += 1
    for k, v in sorted(cnt.items()):
        print(v, k)
    assert cnt['rot-windows-hold-literal'] > 100
    assert cnt['rot-windows-hold-NOT-literal'] == 0
    assert cnt['ordered-pairs-same-inner-period-width-phase'] > 0, "no mark ambiguity in range"
    assert cnt['literal-through-a-not-through-b'] == 0, "a second mark of one inner gives other composites"
    print("ALL PASS")


if __name__ == "__main__":
    main()
