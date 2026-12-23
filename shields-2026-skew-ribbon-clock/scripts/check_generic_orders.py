"""Exact tests for sec:generic-orders (prop:generic-orders), eq:recurrence and eq:cuts.

Use coarsening inventories and the composition law for the equality gate.
Obtain the quotient and its Jacobian at all ones independently of the support
search, by solving the cut equations in the native coordinates.  At this point
X and its partials specialize without cancellation (eq:recurrence).  Individual
column orders bound the generic order gcd from above, support from below;
we do not identify a specialized matrix rank with a generic rank.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd


def inventory(n, cuts):
    counts = Counter()
    for size in range(len(cuts) + 1):
        for subset in combinations(sorted(cuts), size):
            counts[tuple(sorted(b - a for a, b in zip((0,) + subset, subset + (n,))))] += 1
    return tuple(sorted(counts.items()))


def reflected(n, cuts):
    return frozenset(n - j for j in cuts)


def support(n, f, g):
    # The reachable proper indices, followed by the U-side terminal equation.
    reach = set(f ^ g)
    for i in range(1, n):
        if i in reach:
            reach.update(i + j for j in range(1, n - i) if (j in f) != (i + j in g))
    if any(n - j in reach for j in f):
        reach.add(n)
    return reach


def boundary(n, f, g, v):
    # H = V_F/U_F, solve for U_G, then divide by U_F over the integers.
    h, u, ratio = ([1] + [0] * n for _ in range(3))
    for k in range(1, n + 1):
        h[k] = sum(v[j] * h[k-j] for j in f if j <= k)
        if k < n and k not in f:
            h[k] -= v[k]
        if k in g:
            u[k] = -sum(h[k-j] * u[j] for j in range(k))
        ratio[k] = u[k] + sum(v[j] * ratio[k-j] for j in f if j <= k)
    return ratio, sum(h[n-j] * u[j] for j in range(n+1))


def column_orders(n, f, g, reach):
    # In weight k there are at most 2^(k-1) ordered compositions, each
    # contributing at most k to a first derivative at ones.  The modulus
    # separates the constant and linear terms exactly, even at the terminal.
    base = (n+1) << n
    v = [1] * n
    r, _ = boundary(n, f, g, v)
    assert {k for k in range(1, n+1) if r[k]} == reach
    orders = set()
    for j in range(1, n):
        v[j] += base
        perturbed, _ = boundary(n, f, g, v)
        v[j] -= base
        for k in range(1, n+1):
            delta = perturbed[k] - r[k]
            assert delta % base == 0
            if (delta // base) % base:
                orders.add(k)
                break
    return orders


def inner_weights(n, f, g):
    # Construct every possible inner directly from the first block and
    # reconstruct both cut sets, independently of the quotient.
    for d in range(1, n+1):
        if n % d:
            continue
        interior = {i for i in f if i < d}
        repeated = {i+j for i in interior for j in range(0, n, d)}
        if all(repeated == {k for k in word if k % d} for word in (f, g)):
            yield d


def descending(n, switches, reach):
    d = gcd(n, *switches)
    chain = [d]
    while True:
        e = gcd(d, *(i for i in reach if i < n-d))
        if e == d:
            return chain
        d = e
        chain.append(d)


def truncated_grids(n, indices):
    return [e for e in range(1, n) if n % e == 0 and
            all(i % e == 0 for i in indices if i <= n-e)]


def check(n, f, g):
    assert f != g
    a = f ^ g
    assert a == reflected(n, a) and all(2*i != n for i in a)
    reach = support(n, f, g)
    assert reach == support(n, reflected(n, g), reflected(n, f))
    assert boundary(n, f, g, [1] * n)[1] == 0
    orders = column_orders(n, f, g, reach)
    assert a <= orders <= reach
    # A stronger check: every first departure from a divisor grid is
    # detected by a single column, without taking a linear combination.
    for d in range(1, n+2):
        assert min((k for k in reach if k % d), default=None) == min(
            (k for k in orders if k % d), default=None)
    weights = list(inner_weights(n, f, g))
    chain = descending(n, a, reach)
    d = gcd(*orders)
    assert d == gcd(*reach) == chain[-1] == max(weights), (n, f, g, orders, reach, weights, chain)
    assert descending(n, a, orders) == chain
    assert all(d % e == 0 for e in weights)
    divisors = [e for e in range(1, d+1) if d % e == 0]
    assert truncated_grids(n, orders) == truncated_grids(n, reach) == divisors
    for e in divisors:
        for i in reach:
            if i >= n-e:
                continue
            for j in range(1, n-i):
                if j % e:
                    assert (j in f) == (j+i in g)
    assert all(((k+i) % n in f) == (k in f) for i in reach for k in range(1, n) if k % d)
    return chain


def exhaustive():
    total = nonreversals = 0
    for n in range(1, 11):
        classes = defaultdict(list)
        for mask in range(1 << (n-1)):
            word = frozenset(i for i in range(1, n) if mask >> (i-1) & 1)
            classes[inventory(n, word)].append(word)
        for group in classes.values():
            for f, g in combinations(group, 2):
                total += 1
                nonreversals += reflected(n, f) != g
                check(n, f, g)
                check(n, g, f)
    assert nonreversals > 0
    print('Distinct equal-inventory pairs through span 10 (unordered, both directions checked):',
          total, 'not reversals:', nonreversals)


def composed(n, inner, outer, width):
    return frozenset({i+j for i in inner for j in range(0, n, width)} |
                     {i*width for i in outer})


def examples():
    # Separate least compatible, maximal common and switch weights.
    for width, inner, m, outer, expected in [
        (3, {1}, 3, {1}, (3, 3, 3)), (6, {1, 4}, 3, {1}, (3, 6, 6)),
        (3, {1}, 6, {2, 3}, (3, 3, 6)), (6, {1, 4}, 6, {2, 3}, (3, 6, 12)),
        (10, {1, 2, 6, 8}, 3, {1}, (10, 10, 10))]:
        n = width*m
        f = composed(n, inner, outer, width)
        g = composed(n, inner, reflected(m, outer), width)
        assert f != reflected(n, g) and inventory(n, f) == inventory(n, g)
        p = gcd(n, *(f ^ g))
        assert p > gcd(n, *(f ^ reflected(n, g)))
        levels = [int(i in f) - int(n-i in f) for i in range(p)]
        ell = next(t for t in range(1, p+1) if levels == levels[t:] + levels[:t])
        T = min(e for e in inner_weights(n, f, g) if e % ell == 0)
        chain = check(n, f, g)
        assert (T, chain[-1], p) == expected, (n, T, chain, p)
        print('Span', n, 'ell', ell, '(T, generic gcd, p)', expected, 'descending chain', chain)
        if n == 36:
            assert f ^ g == {12, 24}
            assert list(inner_weights(n, f, g)) == [1, 3, 6]
            assert 1 in f ^ reflected(n, g) and levels == [0, 1, -1] * 4
            assert (1 in f) != (3 in f)
            # At weight 18 only v_6^3 and v_6 v_12 can survive this restriction.
            # Subtract the former to extract the coefficient of the latter.
            v = [0] * n
            v[6] = 1
            pure = boundary(n, f, g, v)[0][18]
            v[12] = 1
            assert boundary(n, f, g, v)[0][18] - pure == 1
            assert 18 in column_orders(n, f, g, support(n, f, g))
            assert min(k for k in support(n, f, g) if k % p) == 18


def two_drops():
    # At span 18 the early support has gcd two.  A shared nonpalindromic
    # inner of weight three turns the pair into a non-reversal example.
    outer = {1, 4, 5, 6, 7, 11, 13, 14, 17}
    mate = reflected(18, outer)
    assert inventory(18, outer) == inventory(18, mate)
    assert check(18, outer, mate) == [6, 2, 1]
    f = composed(54, {1}, outer, 3)
    g = composed(54, {1}, mate, 3)
    assert f ^ g == {18, 36} and gcd(54, *(f ^ reflected(54, g))) == 1
    # Equal outer inventories and the same inner give equal inventories
    # by eq:substitution, without enumerating all subsets of 27 cuts.
    assert check(54, f, g) == [18, 6, 3]
    reach = support(54, f, g)
    assert min(i for i in reach if i % 18) == 30
    assert min(i for i in reach if i % 6) == 39
    print('Span 54: two strict drops 18 -> 6 -> 3; first rejections 30 and 39')


def suffixes():
    # Two nonpalindromic prime-weight factors followed by a fixed row.
    # All lists are canonical: neither of the weight-three factors is a row.
    def cuts(i, j):
        return composed(18, set(), composed(9, {j}, {i}, 3), 2)

    f = cuts(1, 1)
    for i, j, suffix in [(2, 1, 6), (1, 2, 2), (2, 2, 2)]:
        g = cuts(i, j)
        assert f != g and inventory(18, f) == inventory(18, g)
        assert check(18, f, g)[-1] == suffix
    assert cuts(1, 2) == reflected(18, cuts(2, 1))
    print('Span 18: canonical suffix weights 6, 2, 2 including both orientations')
    # The same products admit a split at weight two.  Normalization
    # merges the adjacent rows (or columns) back to a factor of weight four.
    for two, four in [(set(), set()), ({1}, {1, 2, 3})]:
        f, g = (composed(12, four, {i}, 4) for i in (1, 2))
        assert inventory(12, f) == inventory(12, g)
        for word, i in [(f, 1), (g, 2)]:
            assert word == composed(12, two, composed(6, two, {i}, 2), 2)
        assert check(12, f, g)[-1] == 4
    assert check(3, {1}, {2})[-1] == 1


def controls():
    # The two words even have equal reflected cut counts and a symmetric
    # switch set.  A change in the last block destroys reflection of support.
    n = 18
    f, g = {3, 6, 9, 15, 16}, {3, 9, 12, 15, 16}
    assert inventory(n, f) != inventory(n, g)
    assert all((j in f) + (n-j in f) == (j in g) + (n-j in g) for j in range(1, n))
    reach = support(n, f, g)
    opposite = support(n, reflected(n, g), reflected(n, f))
    assert f ^ g == {6, 12}
    assert reach - {n} == {6, 12, 16} and 8 in opposite and 8 not in reach
    assert gcd(*column_orders(n, f, g, reach)) == gcd(*reach) == 2
    assert list(inner_weights(n, f, g)) == [1]
    assert 6 in truncated_grids(n, reach)
    print('Unequal control: reflected cut counts agree, gcd 2, largest shared weight 1')

    # The divisors of the greatest shared weight need not themselves be weights.
    f = composed(18, {1, 4}, {1}, 6)
    g = composed(18, {1, 4}, {2}, 6)
    assert list(inner_weights(18, f, g)) == [1, 3, 6]
    assert 2 in truncated_grids(18, support(18, f, g))


if __name__ == '__main__':
    exhaustive()
    examples()
    two_drops()
    suffixes()
    controls()
    print('Generic order checks PASS')
