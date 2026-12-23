r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Antitransposition of a positive coincident mark (prop:noncell-realization, eq:positive-section, eq:phi).
For each census mark (E, w, v, phases) the antitransposed mark is (E^AT, w, v^AT = (-v_1, -v_0)) with
the same phases.  Asserts, over the census: (a) it is again a legal positive coincident mark;
(b) its row count r(E^AT) equals the column count c(E); (c) the type exchange: report which of
v_0 = 1 - r, v_0 = 2 - r the antitranspose satisfies for each type of the original.
"""
import random
from collections import Counter
from check_row_probe_caps import legal_marks, is_skew, connected, random_skew, content


def anti(cells):
    return {(-j, -i) for i, j in cells}


def norm(cells):
    mi = min(i for i, _ in cells)
    mj = min(j for _, j in cells)
    return frozenset((i - mi, j - mj) for i, j in cells)


def main(marks=100000):
    rng = random.Random(5)
    seen = set(); tries = 0; stat = Counter(); bad = []; other = []
    while sum(stat.values()) < marks and tries < 60000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 5))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 11:
            continue
        seen.add(E)
        rows = len({x[0] for x in E}); cols = len({x[1] for x in E})
        Ea = anti(E)
        ra = len({x[0] for x in Ea})
        assert ra == cols
        la = {(w, v): ph for w, v, ph in legal_marks(Ea)}
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w:
                continue
            typ = 'e' if v[0] == 1 - rows else 'h' if v[0] == 2 - rows else 'other'
            va = (-v[1], -v[0])
            if (w, va) not in la:
                bad.append(('illegal', sorted(E), w, v)); continue
            pha = la[(w, va)]
            if pha is None or pha[0] != pha[1]:
                bad.append(('phases', sorted(E), w, v, pha)); continue
            t2 = 'e' if va[0] == 1 - ra else 'h' if va[0] == 2 - ra else 'other'
            # exact relation: q = r + c - 1 - w, so v0' = -v1 = -(v0 + q) = (w - c) + (1 - r) - v0 ... checked directly
            assert va[0] == -(v[0] + (v[1] - v[0])) == -v[1] and v[1] - v[0] == rows + cols - 1 - w
            if typ == 'e':
                assert va[0] == w - cols
            if typ == 'h':
                assert va[0] == w - 1 - cols
            if typ == 'other':
                other.append((sorted(E), w, v, ph))
            stat[(typ, t2, w)] += 1
    print('census (type, type of anti):', dict(stat), 'bad', len(bad), bad[:3])
    assert not bad
    # the e/h dichotomy of the displacement fails on legal positive coincident marks of width 3
    assert other, 'expected a legal positive coincident mark with v_0 not in {1-r, 2-r}'
    print('dichotomy counterexample (E, w, v, phases):', other[0])
    for (a, b, w), n in sorted(stat.items()):
        assert (w > 2) or (a, b) in (('e', 'h'), ('h', 'e')), (a, b, w)
    print('PASS: for w = 2 anti exchanges e- and h-type; w > 2 reported above')


if __name__ == '__main__':
    main()
