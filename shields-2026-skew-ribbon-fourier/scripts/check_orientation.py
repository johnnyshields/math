r"""Paper section `sec:frequencies` (Three-part coarsenings and a proper subgroup).

Check `eq:discrepancy` both by partition and in total, including repeated
lengths.  Search the cut words for the least-period witness of `prop:orientation`
independently of Fourier support, and check the obstruction in `ex:period`.
Compare attainable weights for short and full inventories, using `eq:cuts`
and `prop:substitution` from `sec:marked-gaps` (Marked gaps and Fourier
separation) for the construction.  All calculations use integers.
"""

from collections import defaultdict
from itertools import accumulate, combinations, permutations, product

from check_asymmetric_factors import inventory
from check_three_part_spectra import contrasts, folded_counts, mixed, triples


def pairs(word):
    return tuple(i+j for i, j in zip(word, reversed(word)))


def oriented(left, right):
    n = len(left) + 1
    for mate in (right, right[::-1]):
        a, b = contrasts(left, mate)
        for d in range(3, n//3 + 1):
            if n % d:
                continue
            profile = b[:d]
            if not any(profile) or any(t != -profile[-i] for i, t in enumerate(profile)):
                continue
            if any(profile[k:] + profile[:k] == profile for k in range(1, d)):
                continue
            if all(not a[i] and b[i] == profile[i % d] for i in range(n) if i % d):
                yield d, profile, mate


def mixed_weight(gaps, a, b):
    # The ordered pair selects the x and y terms from distinct occurrences.
    return sum(a[i]*b[j] for i, j in permutations(gaps, 2))


def discrepancy(first, second, a, b):
    total = 0
    for gaps in first.keys() | second.keys():
        x, y, z = gaps
        multiplicity = 6 if x == z else 2 if x == y or y == z else 1
        delta = first[gaps] - second[gaps]
        assert mixed_weight(gaps, a, b) == -multiplicity * delta
        total += multiplicity * delta**2
    return total


def check_grid(left, mate, d):
    # A complementary pair of off-grid residues contributes no discrepancy.
    first, second = triples(left), triples(mate)
    for gaps in first.keys() | second.keys():
        if any(t % d for t in gaps):
            assert first[gaps] == second[gaps]
    coarse_left, coarse_right = left[d-1::d], mate[d-1::d]
    assert pairs(coarse_left) == pairs(coarse_right)
    for word, counts in ((coarse_left, first), (coarse_right, second)):
        scaled = {tuple(d*t for t in gaps): k for gaps, k in triples(word).items()}
        assert scaled == {g: k for g, k in counts.items() if all(t % d == 0 for t in g)}
    assert mixed(left, mate) == mixed(coarse_left, coarse_right)


def check_scalar(first, second, a, b, loss):
    # Group the multipliers by the positive triple, before and after negation.
    n = len(a)
    by_sign = (defaultdict(int), defaultdict(int))
    defect = 0
    for i, ai in enumerate(a):
        if not ai:
            continue
        for j, bj in enumerate(b):
            if not bj:
                continue
            k = (i+j) % n
            assert k and not b[i] and not a[j]
            gaps = (i, j, n-k) if i+j < n else (n-i, n-j, k)
            part = tuple(sorted(gaps))
            by_sign[i+j > n][part] += ai*bj
            residual = ai*bj - ai*b[k] - bj*a[k]
            assert residual == mixed_weight(gaps, a, b)
            if not loss:
                assert residual == 0
            defect += ai*bj*residual
    for totals in by_sign:
        for part in first.keys() | second.keys() | totals.keys():
            assert totals.get(part, 0) == second[part] - first[part]
    assert defect == 2*loss


def verify(left, right, first, second):
    assert pairs(left) == pairs(right)
    a, b = contrasts(left, right)
    loss = -mixed(left, right)
    assert loss == discrepancy(first, second, a, b)
    assert (loss == 0) == (first == second)
    check_scalar(first, second, a, b, loss)
    # On the two disjoint ternary supports, each nonzero squared entry is one.
    # Compute the left minus the right of `eq:scalar` without grouping gaps.
    defect = sum(1 - a[i]*a[i-j] - b[j]*b[j-i]
                 for i in range(len(a)) if a[i]
                 for j in range(len(b)) if b[j])
    assert defect == 2*loss
    if not loss and left not in (right, right[::-1]):
        witnesses = list(oriented(left, right))
        assert witnesses, (left, right)
        for d, _, mate in witnesses:
            check_grid(left, mate, d)
        return True
    return False


def sweep():
    compared = nontrivial = 0
    for n in range(1, 13):
        has_short = has_full = False
        groups = defaultdict(list)
        for word in product((0, 1), repeat=n-1):
            groups[pairs(word)].append((word, triples(word)))
        for group in groups.values():
            for (left, first), (right, second) in combinations(group, 2):
                compared += 1
                if verify(left, right, first, second):
                    nontrivial += 1
                    has_short = True
                    # Full equality implies equality through three parts.
                    has_full = has_full or inventory(left) == inventory(right)
        attainable = any(n % d == 0 for d in range(3, n//3 + 1))
        assert has_short == has_full == attainable, (n, has_short, has_full)
    assert 0 < nontrivial < compared
    print(f'PASS: {compared} distinct two-part matches through weight 12; '
          f'{nontrivial} nontrivial three-part matches')


def check_weight_construction():
    for d, m in product(range(2, 9), repeat=2):
        # A block of m-1 copies of (1,d-1) with all meeting rows merged.
        inner = (1, d-1)
        block = (1,) + (d,) * (m-2) + (d-1,)
        words = []
        for parts, join in ((inner + block, d), (block + inner, (m-1)*d)):
            assert sum(parts) == d*m
            cuts = set(accumulate(parts[:-1]))
            assert cuts == {1 + j*d for j in range(m)} | {join}
            words.append(tuple(int(i in cuts) for i in range(1, d*m)))
        left, right = words
        assert (left == right) == (m == 2)
        assert (left == right[::-1]) == (d == 2)
        for word in words:
            assert word[0] and word[-1] == (d == 2)
        assert inventory(left) == inventory(right)
    print('PASS: short and full attainable weights through 12; '
          'outer reversals and boundary cases for 2 <= d,m <= 8')


def controls():
    x, y = [tuple(map(int, s)) for s in ('10011000100001010100010', '01010100010000110010001')]
    assert not verify(x, y, triples(x), triples(y))
    assert folded_counts(triples(x), 24) == folded_counts(triples(y), 24)
    assert mixed(x, y) == -18 and not list(oriented(x, y))
    print('PASS: weight 24, folded counts agree but loss is 18 and neither reading works')

    x, y = [tuple(int(i in (1, 2, 6, 11, 13, join)) for i in range(1, 15))
            for join in (5, 10)]
    assert verify(x, y, triples(x), triples(y))
    assert inventory(x) != inventory(y)
    assert list(oriented(x, y)) == [(5, (0, 1, 0, 0, -1), y)]
    a, b = contrasts(x, y)
    assert {i for i, value in enumerate(a) if value} == {5, 10}
    assert b == (0, 1, 0, 0, -1) * 3
    assert all(mixed_weight((i, j, 15-i-j), a, b) == 0
               for i in range(1, 14) for j in range(1, 15-i))
    assert x[0] != x[3] and x[1] != x[6]
    for mate in (y, y[::-1]):
        for q in (3, 5):
            assert any(x[j:j+q-1] != x[:q-1] or mate[j:j+q-1] != x[:q-1]
                       for j in range(0, 15, q))

    print('PASS: weight 15, agreement through three parts, period 5, no proper common inner')

    # The reverse implication can fail entirely inside the grid.
    x, y = [tuple(int(i % 3 == 1 or i in (6, join)) for i in range(1, 15))
            for join in (3, 12)]
    assert (3, (0, 1, -1), y) in set(oriented(x, y))
    assert not verify(x, y, triples(x), triples(y))
    assert mixed(x, y) == -4
    check_grid(x, y, 3)
    print('PASS: weight 15, period 3, all discrepancies on grid, loss 4')

    # A pair with the same empty three-part inventory but unequal two-part data.
    x, y = [tuple(int(i == cut) for i in range(1, 9)) for cut in (1, 2)]
    assert pairs(x) != pairs(y) and triples(x) == triples(y) and mixed(x, y) == 0
    assert not list(oriented(x, y))
    # With both contrasts zero no nonzero odd off-grid profile is possible.
    empty = (0,) * 8
    assert not list(oriented(empty, empty))


if __name__ == '__main__':
    sweep()
    check_weight_construction()
    controls()
    print('ALL PASS')
