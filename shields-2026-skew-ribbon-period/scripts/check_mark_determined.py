r"""Paper labels `eq:capped-core-quotient`, `prop:noncell-realization` (a composite depends on the mark only
through its inner diagram, period, width and phase).

Over every legal mark (the empty mark included) of every inner up to 8 cells and every outer up to 4
cells, normalized composites are compared:

(D)  marks with the same inner, period, width, case and phases (s, t) give the same composites up to
     translation (asserted).
(D') marks with the same inner, period and width but different phases or case: the number of such
     pairs, and the number whose composites still all coincide, are printed.
(O)  a mark nu with rotate(nu).inner = nu.inner (as a translate): the phase of rotate(nu) is printed
     against the phase of nu, and whether the composites through the two coincide (asserted when the
     inners of rotate(nu) and nu agree, period and width agree, and phases agree).
"""
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, normalize, rotated_mark  # noqa: E402
from _mark_builders import diagrams, marks, phases  # noqa: E402


def comps(m, outers):
    return tuple(normalize(compose(J, m)) for J in outers)


def main():
    cnt = Counter()
    outers = list(diagrams(4, 2))
    smallest = None
    for U in diagrams(8, 2):
        ms = list(marks(U))
        by = {}
        for m in ms:
            by.setdefault((m.period, m.width), []).append(m)
        for grp in by.values():
            data = [(m, phases(m), comps(m, outers)) for m in grp]
            for i, (a, pa, ca) in enumerate(data):
                for (b, pb, cb) in data[i + 1:]:
                    if (a.lower, a.upper) == (b.lower, b.upper):
                        continue
                    cnt['distinct-marks-same-inner-period-width'] += 1
                    same = (a.case, pa) == (b.case, pb)
                    if same:
                        cnt['D-pairs'] += 1
                        if ca != cb:
                            cnt['D-FAIL'] += 1
                            if smallest is None or len(U) < len(smallest[0]):
                                smallest = (U, a, b)
                    else:
                        cnt["D'-pairs-different-case-or-phase"] += 1
                        if ca == cb:
                            cnt["D'-pairs-composites-coincide"] += 1
        for m in ms:
            if not m.lower:
                continue
            r = rotated_mark(m)
            if r.inner == m.inner and r.period == m.period and r.width == m.width:
                cnt['O-rot-inner-equal'] += 1
                cnt['O-rotate-mark-equals-mark' if r == m else 'O-rotate-mark-differs'] += 1
                same = (r.case, phases(r)) == (m.case, phases(m))
                cnt['O-same-phase' if same else 'O-different-phase'] += 1
                if comps(m, outers) == comps(r, outers):
                    cnt['O-composites-coincide'] += 1
                else:
                    cnt['O-composites-differ'] += 1
                    if same:
                        cnt['O-FAIL'] += 1
    for k, v in sorted(cnt.items()):
        print(v, k)
    if smallest:
        print("smallest D failure", sorted(smallest[0]), smallest[1], smallest[2])
    assert cnt['D-pairs'] == 0, "two distinct marks share inner, period, width, case and phases"
    assert cnt["D'-pairs-different-case-or-phase"] > 0
    assert cnt['D-FAIL'] == 0
    assert cnt['O-FAIL'] == 0
    print("ALL PASS")


if __name__ == "__main__":
    main()
