"""Paper sections `sec:introduction` (Introduction) and `sec:lifts`
(Erosion and the lifts of a ribbon class).

Compare exact integer Jacobi--Trudi polynomials assembled from cell
endpoints with independently enumerated ribbon coarsenings.  Check the
endpoint transition and the actual marked unions.
"""

from collections import Counter
from itertools import permutations


def ribbon_product(outer, inner):
    out = []
    for size in outer:
        block = list(inner)
        for _ in range(1, size):
            block[-1] += inner[0]
            block.extend(inner[1:])
        out.extend(block)
    return tuple(out)


def symbol(word, width):
    rows = tuple(a + width for a in word)
    starts = [0] * len(rows)
    for i in range(len(rows) - 2, -1, -1):
        starts[i] = starts[i + 1] + rows[i + 1] - width - 1
    ends = [start + row for start, row in zip(starts, rows)]
    assert all(ends[i + 1] - starts[i] == width + 1 for i in range(len(rows) - 1))
    raw = [[end - start - i + j for j, start in enumerate(starts)] for i, end in enumerate(ends)]
    ans = Counter()
    def add_terms(i, used, term, sign):
        if i == len(rows):
            ans[tuple(sorted(term))] += sign
            return
        for j, index in enumerate(raw[i]):
            if index < 0 or used >> j & 1:
                continue
            parity = (used >> (j + 1)).bit_count() & 1
            add_terms(i + 1, used | (1 << j), term + ((index,) if index else ()),
                      -sign if parity else sign)

    add_terms(0, 0, (), 1)
    return {monomial: coefficient for monomial, coefficient in ans.items() if coefficient}


def coarsenings(word):
    ans = Counter()
    for mask in range(1 << (len(word) - 1)):
        sums = [word[0]]
        for i, a in enumerate(word[1:]):
            if mask >> i & 1:
                sums.append(a)
            else:
                sums[-1] += a
        ans[tuple(sorted(sums))] += (-1) ** (len(word) - len(sums))
    return {monomial: coefficient for monomial, coefficient in ans.items() if coefficient}


def verify(inner, expected):
    a = ribbon_product((1, 2), inner)
    b = ribbon_product((2, 1), inner)
    words = {a, a[::-1], b, b[::-1]}
    assert len(words) == 4 and (a, b) == expected
    ribbon = coarsenings(a)
    all_words = set(permutations(a)) if len(a) <= 5 else words
    assert {w for w in all_words if coarsenings(w) == ribbon} == words
    assert all(symbol(w, 0) == ribbon for w in words)
    threshold = min(a[0], a[-1])
    assert threshold == 2
    for width in range(threshold + 3):
        whole = symbol(a, width)
        actual = {w for w in all_words if symbol(w, width) == whole}
        assert actual == (words if width < threshold else {a, a[::-1]}), (a, width, actual)
    if inner == (2, 3):
        # The raw h_14 occurs at most once here. The zero index is a scalar,
        # so the two remaining monomials are in only three positive letters.
        difference = Counter(symbol(a, 2))
        difference.subtract(symbol(b, 2))
        coefficient = {tuple(j for j in term if j != 14): c for term, c in difference.items()
                       if 14 in term and c}
        assert coefficient == {(2, 2, 7): -1, (2, 4, 5): 1}
    print(f'PASS {a} and {b}: surviving candidates 4, 4, 2, 2, 2 at widths 0 through 4')


def positive_words(size):
    for mask in range(1 << (size - 1)):
        cuts = [0, *(i for i in range(1, size) if mask >> (i - 1) & 1), size]
        yield tuple(b - a for a, b in zip(cuts, cuts[1:]))


def verify_small_fibers():
    samples = 0
    for size in range(2, 9):
        groups = {}
        for word in positive_words(size):
            if len(word) == 1:
                continue
            ribbon = coarsenings(word)
            assert symbol(word, 0) == ribbon
            groups.setdefault(tuple(sorted(ribbon.items())), set()).add(word)
        for group in groups.values():
            for word in group:
                threshold = min(word[0], word[-1])
                for width in range(threshold + 2):
                    whole = symbol(word, width)
                    surviving = {x for x in group if symbol(x, width) == whole}
                    assert surviving == (group if width < threshold else {word, word[::-1]})
                    samples += 1
    print(f'PASS {samples} nonrow source/width pairs, all erased sizes 2 through 8')


def bottom_up_cells(word, width):
    cells = set()
    offset = 0
    for i, part in enumerate(reversed(word)):
        cells.update((-i, j) for j in range(offset - i + 1, offset - i + part + width + 1))
        offset += part
    return cells


def verify_marks():
    for outer in ((1, 2), (2, 1)):
        for inner in ((2, 3), (3, 2), (2, 4, 5, 2), (2, 5, 4, 2), (3, 1, 2, 3)):
            for width in range(1, min(inner[0], inner[-1])):
                assert width < min(inner[0], inner[-1])
                size, height = sum(inner), len(inner)
                di, dj = 1 - height, size - height + 1
                base = bottom_up_cells(inner, width)
                low = {(0, j) for j in range(1, width + 1)}
                high = {(di, j + dj) for _, j in low}
                assert base & {(i + di, j + dj) for i, j in base} == high
                assert base & {(i - di, j - dj) for i, j in base} == low
                periodic = {(i + k * di, j + k * dj) for i, j in base for k in range(-2, 3)}
                assert all((i + s, j + s) not in periodic for i, j in low for s in (-1, 1))
                cuts = set()
                cut = 0
                for part in reversed(outer[1:]):
                    cut += part
                    cuts.add(cut)
                filled = set()
                for k in range(sum(outer)):
                    north = sum(cut <= k for cut in cuts)
                    filled.update((i + k * di - north, j + k * dj - north) for i, j in base)
                assert filled == bottom_up_cells(ribbon_product(outer, inner), width)
                assert len(filled) == sum(outer) * size + (sum(outer) * (height - 1) + len(outer)) * width
                assert len(filled) > max(len(base), sum(outer))
    print('PASS actual marked unions, empty hats on the end rows, and strict areas')


if __name__ == '__main__':
    verify((2, 3), ((2, 3, 2, 5, 3), (2, 5, 3, 2, 3)))
    verify((2, 4, 5, 2), ((2, 4, 5, 2, 2, 4, 5, 4, 4, 5, 2),
                         (2, 4, 5, 4, 4, 5, 2, 2, 4, 5, 2)))
    verify_small_fibers()
    verify_marks()
