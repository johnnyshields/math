r"""Paper section `sec:insertion` (Insertion into a marked gap).

Check the converse after `prop:obstruction` using `ex:seat` and `ex:pitch`
from `sec:sampling` (Sampling and the internal steps).  Compare complete
integer inventories with condition (i) of `prop:lift` by counting marked
sampled gaps with their actual ordered windows, without using the birth graph.
Check outer recovery in `thm:common-inner` by projecting both the sampled
and the full inventories onto the same pair of outer words.
"""

from collections import Counter
from itertools import combinations, pairwise

from check_birth_parity import by_class, contexts


def inventory(word):
    cuts = [i for i, bit in enumerate(word, 1) if bit == '1']
    counts = Counter()
    for k in range(len(cuts) + 1):
        for kept in combinations(cuts, k):
            stops = (0, *kept, len(word) + 1)
            counts[tuple(sorted(b - a for a, b in pairwise(stops)))] += 1
    return counts


def compare(f, g, d):
    weight = len(f) + 1
    assert len(g) == len(f) and weight % d == 0
    p, q = f[d - 1::d], g[d - 1::d]
    assert inventory(p) == inventory(q)
    blocks = tuple(f[i:i + d - 1] for i in range(0, weight, d))
    assert blocks == tuple(g[i:i + d - 1] for i in range(0, weight, d))

    # The zero residue is prescribed, not read from a join.
    gamma = [0] + [int(f[i - 1]) - int(f[-i]) for i in range(1, d)]
    assert all(gamma[i] == -gamma[-i] for i in range(d))
    assert all(int(f[i - 1]) - int(f[-i]) == gamma[i % d]
               for i in range(1, weight) if i % d)
    period = next(k for k in range(1, d + 1) if gamma[k:] + gamma[:k] == gamma)

    balanced = True
    for t, (left, right) in enumerate(zip(contexts(p), contexts(q), strict=True)):
        windows = [blocks[a:a + len(blocks) - t] for a in range(t + 1)]
        if by_class(left, windows) != by_class(right, windows):
            balanced = False
            break
    return period, inventory(f) == inventory(g), balanced


def project(counts, step):
    """Divide all-grid orders by their spacing, retaining multiplicities."""
    return Counter({tuple(x // step for x in parts): count
                    for parts, count in counts.items() if all(x % step == 0 for x in parts)})


def check_outers():
    # The common inner has weight six and reflected profile of period three.
    # Switches at six and twelve rule out any larger common inner weight.
    d, D = 3, 2
    f, g = ('01001' + '01001'.join(outer) + '01001' for outer in ('10', '01'))
    assert [i for i, (a, b) in enumerate(zip(f, g), 1) if a != b] == [6, 12]
    assert compare(f, g, d) == (d, True, True)
    expected = inventory('10')
    assert expected == inventory('01')
    for word in (f, g):
        sample = word[d - 1::d]
        assert project(inventory(sample), D) == project(inventory(word), d * D) == expected


def check():
    f, g = ('01' + '01'.join(outer) + '01' for outer in ('01100', '00110'))
    assert compare(f, g, 3) == (3, True, True)
    assert compare(f, g, 6) == (3, True, False)
    assert compare('11001100001010', '11000100011010', 5) == (5, False, False)
    check_outers()
    print('PASS: lift converse at periods 3 and 5; spacing 6 fails window balance in ex:pitch')
    print('PASS: outer recovery agrees on the sampled and full grids')


if __name__ == '__main__':
    check()
