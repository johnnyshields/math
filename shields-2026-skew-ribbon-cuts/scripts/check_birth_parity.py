r"""Paper section `sec:exchange` (Exchange of prefixes and marked gaps).

Check the parity criterion following `thm:positions` (i) against all marked
counts.  Use integer arithmetic and generate coherent partitions independently
of the birth graph, by imposing `eq:clip` one step at a time.
"""

from collections import Counter
from itertools import combinations, pairwise


def partitions(size):
    """Restricted growth words, with 0 labeling the class of the origin."""
    if size == 1:
        yield (0,)
        return
    for prefix in partitions(size - 1):
        for label in range(max(prefix) + 2):
            yield prefix + (label,)


def contexts(word):
    n = len(word) + 1
    cuts = [i for i, bit in enumerate(word, 1) if bit == '1']
    counts = [Counter() for _ in range(n)]
    for size in range(len(cuts) + 1):
        for kept in combinations(cuts, size):
            stops = (0, *kept, n)
            gaps = [b - a for a, b in pairwise(stops)]
            for k, gap in enumerate(gaps):
                exterior = tuple(sorted(gaps[:k] + gaps[k + 1:]))
                counts[n - gap][exterior, stops[k]] += 1
    return counts


def by_class(counts, labels):
    result = Counter()
    for (exterior, start), count in counts.items():
        result[exterior, labels[start]] += count
    return result


def check():
    # These turns switch first at 2. At 3 the common bit differs from that
    # at 1, and the two edges of lengths 2 and 3 connect every later interval.
    left, right = contexts('01100'), contexts('00110')
    witnesses = {2: (2,), 3: (1, 2)}
    # Each state records the last partition, exact balance and failed tests.
    states = [((0,), True, frozenset())]
    for t in range(1, len(left)):
        following = []
        for labels in partitions(t + 1):
            p, q = by_class(left[t], labels), by_class(right[t], labels)
            failed = set()
            if t in witnesses:
                key = (witnesses[t], 0)
                if (p[key] - q[key]) % 2:
                    failed.add(t)
            for prev, balanced, failures in states:
                if any(prev[i] == prev[j] and labels[i + h] != labels[j + h]
                       for i, j in combinations(range(t), 2) for h in (0, 1)):
                    continue
                exact = balanced and p == q
                missed = failures | failed
                assert exact == (not missed), (t, labels, missed)
                following.append((labels, exact, missed))
        states = following
        assert any(balanced for _, balanced, _ in states)
        # Dropping either birth test must let an unbalanced family pass.
        for birth in witnesses:
            if birth <= t:
                assert any(missed == {birth} for _, _, missed in states)
    print('PASS: all coherent families for 01100 and 00110 through every horizon')


if __name__ == '__main__':
    check()
