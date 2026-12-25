"""Exact checks for Coarser data (`subsec:coarse-descent`)."""
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, prod


def descent_counts(outer, inner):
    @cache
    def count(boundary, last_row, placed):
        if boundary == outer:
            return {0: 1}
        result = Counter()
        for row, (start, end) in enumerate(zip(boundary, outer)):
            if start == end or (row and boundary[row - 1] == start):
                continue
            successor = boundary[:row] + (start + 1,) + boundary[row + 1 :]
            descent = 1 << (placed - 1) if placed and last_row < row else 0
            for mask, multiplicity in count(successor, row, placed + 1).items():
                result[mask | descent] += multiplicity
        return result

    return count(inner, len(outer), 0)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def all_ones(outer, inner, m):
    matrix = []
    for i, row in enumerate(outer):
        indices = [row - col - i + j for j, col in enumerate(inner)]
        matrix.append([1 if k == 0 else choose(m + k - 1, k) for k in indices])
    n = len(outer)
    return sum(
        (-1) ** sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        * prod(matrix[i][p[i]] for i in range(n))
        for p in permutations(range(n))
    )


def check_support():
    first = descent_counts((4, 2, 1), (1, 0, 0))
    second = descent_counts((4, 3, 1), (2, 0, 0))
    assert set(first) == set(second) == set(range(2, 27)) - {7, 14, 15, 16, 23}
    assert (first[4], second[4]) == (1, 2)
    assert (sum(first.values()), sum(second.values())) == (35, 40)


def check_descent_numbers():
    shapes = (
        ((9, 3, 3, 3, 2), (2, 2, 1, 0, 0)),
        ((9, 3, 3, 2, 2), (2, 1, 1, 0, 0)),
    )
    frequencies = dict(enumerate((1680, 42420, 215460, 346794, 189504, 28812), 3))
    evaluations = (
        0, 0, 0, 0, 1680, 69300, 1122660, 10934154, 76167168,
        416506860, 1893183600, 7431611880, 25884647712, 81609311784,
        236472473160, 637275737700,
    )
    for shape, witness_count in zip(shapes, (2, 3)):
        counts = descent_counts(*shape)
        profile = Counter()
        for mask, multiplicity in counts.items():
            profile[mask.bit_count()] += multiplicity
        assert profile == frequencies and sum(counts.values()) == 824670
        assert counts[(1 << 8) | (1 << 10) | (1 << 12)] == witness_count
        assert tuple(all_ones(*shape, m) for m in range(16)) == evaluations
    assert tuple(sum(f * choose(m + 14 - d, 15) for d, f in frequencies.items())
                 for m in range(16)) == evaluations


def check_major_index():
    profiles = []
    for outer, witness_count in (((6, 3, 2, 2, 2), 1), ((5, 5, 2, 1, 1, 1), 0)):
        assert sum(i * length for i, length in enumerate(outer)) == 21
        counts = descent_counts(outer, (0,) * len(outer))
        assert counts.get(sum(1 << i for i in (5, 8, 10, 12)), 0) == witness_count
        profile = Counter()
        for mask, multiplicity in counts.items():
            profile[sum(i + 1 for i in range(14) if mask & (1 << i))] += multiplicity
        profiles.append(profile)
    assert profiles[0] == profiles[1]


if __name__ == '__main__':
    check_support()
    check_descent_numbers()
    check_major_index()
    print('ALL PASS')
