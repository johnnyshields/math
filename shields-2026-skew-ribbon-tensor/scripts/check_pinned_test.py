r"""Paper section `sec:introduction` (Introduction).

Check `thm:pinned-test` against complete integer coarsening inventories.
Recover the orientation of `prop:profile` and the choices in `eq:choice`
from the words.  Check `cor:common-inner` by reconstructing both words
from `eq:cuts` in `sec:factors` (Common factors and canonical lists).
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd


def inventory(n, cuts, max_parts=None):
    """Each subset of the cuts gives exactly one ordered coarsening."""
    result = Counter()
    positions = sorted(cuts)
    limit = len(positions) + 1
    if max_parts is not None:
        limit = min(limit, max_parts)
    for size in range(limit):
        for stops in combinations(positions, size):
            gaps = (b - a for a, b in zip((0,) + stops, stops + (n,)))
            result[tuple(sorted(gaps))] += 1
    return result


def reverse(n, cuts):
    return frozenset(n - i for i in cuts)


def candidates(n):
    groups = defaultdict(list)
    for size in range(n):
        for stops in combinations(range(1, n), size):
            if stops > tuple(n - i for i in reversed(stops)):
                continue
            signature = frozenset(inventory(n, stops, 3).items())
            groups[signature].append(frozenset(stops))
    for group in groups.values():
        yield from combinations(group, 2)


def profile(n, F, G):
    assert F != G and F != reverse(n, G)
    assert inventory(n, F, 3) == inventory(n, G, 3)
    first = min(F ^ reverse(n, F))
    if (first in F) != (first in G):
        G = reverse(n, G)
    p = gcd(n, *(F ^ G))
    word = [0] + [int(i in F) - int(n - i in G) for i in range(1, p)]
    d = next(k for k in range(1, p + 1) if word[k:] + word[:k] == word)
    gamma = word[:d]
    assert p % d == 0 and d >= 3 and n // p >= 3
    columns = {i: tuple(j in F for j in range(i, n, d)) for i in range(1, d)}
    for i in range(1, n):
        if i % d:
            assert (i in F) == (i in G)
            assert int(i in F) - int(n - i in F) == gamma[i % d]
    varying = {i for i, col in columns.items() if len(set(col)) > 1}
    for i in varying:
        assert not gamma[i] and columns[i] == columns[d - i][::-1]
    return G, p, gamma, columns, varying


def choices(gamma, varying):
    """One list of admissible triples per orbit, including singleton orbits."""
    d = len(gamma)
    for i in sorted(varying):
        if i > d - i:
            continue
        triples = [(r - v, v, r) for r in sorted({i, d - i}) for v in range(1, r)
                   if gamma[v] and gamma[r - v] in (0, gamma[v])]
        assert triples
        yield triples


def family(d, m, u, v, r):
    return {tuple(sorted((u, v + d*j, d - r + d*k)))
            for j in range(m) for k in range(m - j)}


def contrast(cols, gamma, triple, t, j):
    u, _, r = triple
    return ((1+abs(gamma[u])) * (cols[r][j+t]-cols[r][j])
            - (cols[u][t]-cols[u][0]))


def stencil(cols, gamma, selected, m):
    """At most one position per displacement, before consulting any counts."""
    for t in range(1, m-1):
        for triple in selected:
            hit = next((j for j in range(m-t) if contrast(cols, gamma, triple, t, j)), None)
            if hit is not None:
                yield t, triple, hit
                break


def inner_weights(n, F, G):
    """Search all proper divisors, without imposing the predicted bounds."""
    for q in range(2, n):
        if n % q:
            continue
        E = {i for i in F if i < q}
        copies = {j + i for j in range(0, n, q) for i in E}
        if any({i for i in cuts if i % q} != copies for cuts in (F, G)):
            continue
        A, B = ({i // q for i in cuts if not i % q} for cuts in (F, G))
        if E == reverse(q, E) or any(C == reverse(n // q, C) for C in (A, B)):
            continue
        if inventory(n // q, A) == inventory(n // q, B):
            yield q


def check(n, F, G):
    G, p, gamma, columns, varying = profile(n, F, G)
    d = len(gamma)
    m = n // d
    left, right = inventory(n, F), inventory(n, G)
    differences = {parts for parts in left.keys() | right.keys() if left[parts] != right[parts]}
    off = {tuple(i for i in parts if i % d) for parts in differences}
    grid_equal = () not in off
    assert grid_equal == (inventory(m, {i//d for i in F if i % d == 0})
                          == inventory(m, {i//d for i in G if i % d == 0}))
    count = 0
    for selection in product(*choices(gamma, varying)):
        tests = list(stencil(columns, gamma, selection, m))
        assert len(tests) <= m-2 and len({t for t, _, _ in tests}) == len(tests)
        hits = set()
        # Check the universal choice, not just the lexicographically first test.
        for t in range(1, m-1):
            outcomes = []
            for u, v, r in selection:
                for j in range(m-t):
                    if contrast(columns, gamma, (u, v, r), t, j):
                        gaps = tuple(sorted((u, v+d*j, n-r-d*(j+t))))
                        outcomes.append(gaps in off)
            if outcomes and all(outcomes):
                hits.add(t)
        observed = any(tuple(sorted((u, v+d*j, n-r-d*(j+t)))) in off
                       for t, (u, v, r), j in tests)
        assert (grid_equal and not hits) == (left == right), (n, F, G, selection)
        assert (grid_equal and not observed) == (left == right)
        count += 1
    if not differences:
        L = next(k for k in range(1, m + 1)
                 if all(col[k:] + col[:k] == col for col in columns.values()))
        assert any(q % (d*L) == 0 and p % q == 0 and min(q, n // q) >= 3
                   for q in inner_weights(n, F, G))
    return count, not differences, grid_equal


def boundaries():
    # An active pair and an entire neutral-target family are redundant,
    # even though their counts are not zero.
    F, G = {1, 3, 4, 7}, {1, 4, 6, 7}
    _, _, gamma, _, varying = profile(9, F, G)
    assert len(gamma) == 3 and not varying and check(9, F, G) == (1, True, True)
    assert inventory(9, F)[1, 2, 3, 3] == inventory(9, G)[1, 2, 3, 3] == 2
    base = {1, 2, 5, 6, 9, 10}
    F, G = base | {4}, base | {8}
    _, _, gamma, _, varying = profile(12, F, G)
    assert gamma == [0, 1, 0, -1] and not list(choices(gamma, varying))
    assert inventory(12, F)[1, 1, 2, 4, 4] == inventory(12, G)[1, 1, 2, 4, 4] == 5
    # A nonconstant midpoint needs a pin even when both inputs are constant.
    base = {1, 5, 6, 9}
    F, G = base | {4}, base | {8}
    _, _, gamma, _, varying = profile(12, F, G)
    assert varying == {2} and list(choices(gamma, varying)) == [[(1, 1, 2)]]
    assert check(12, F, G) == (1, False, True)
    assert (inventory(12, F)[1, 1, 2, 4, 4], inventory(12, G)[1, 1, 2, 4, 4]) == (0, 1)
    # With constant columns and a failed grid comparison no pin can help.
    common = set(range(1, 36, 3))
    F, G = (common | {3*i for i in cuts}
            for cuts in ({1, 4, 5, 6, 9}, {3, 4, 6, 7, 11}))
    assert check(36, F, G) == (1, False, False)
    # The two-off-grid counts can fail even when the grid test passes.
    base = set(range(1, 36, 4)) | {18}
    F, G = base | {4, 12, 16, 28}, base | {8, 12, 20, 32}
    assert check(36, F, G) == (1, False, True)
    paired = (2, 4, 4, 8, 18)
    assert inventory(36, F)[paired] != inventory(36, G)[paired]
    # The upper divisor need not itself be an inner weight.
    base = set(range(1, 27, 3)) | {3, 24}
    F, G = base | {9}, base | {18}
    _, p, gamma, _, _ = profile(27, F, G)
    assert (len(gamma), p) == (3, 9) and inventory(27, F) == inventory(27, G)
    weights = set(inner_weights(27, F, G))
    assert 3 in weights and 9 not in weights
    # A nonconstant column forces an inner weight larger than the spacing.
    base = {i + j for i in (3, 6, 7, 11) for j in (0, 12, 24)}
    F, G = base | {12}, base | {24}
    _, p, gamma, _, varying = profile(36, F, G)
    assert p == 12 and gamma == [0, -1, 0, 1] and varying == {2}
    assert check(36, F, G) == (1, True, True)
    assert 4 not in set(inner_weights(36, F, G))


if __name__ == '__main__':
    pairs = equal = selections = 0
    for n in range(1, 16):
        for F, G in candidates(n):
            count, same, _ = check(n, F, G)
            pairs += 1
            equal += same
            selections += count
    assert (pairs, equal, selections) == (31, 17, 43)
    boundaries()
    print(f'PASS through weight 15: {pairs} pairs, {equal} equal, {selections} selections')
    print('PASS constant-column omissions, midpoint pin and inner weight bounds')
    print('ALL PASS')
