r"""Paper section `sec:marked-gaps` (Marked gaps and Fourier separation).

Check `prop:spectral-support` using occurrences of parts in three-part
coarsenings and `eq:pairs`.  Compare integer correlation coefficients with
exact Fourier products in cyclotomic fields.  Test separately the path
information in `eq:homometry` and the mixed count in `lem:energy`.
"""

from collections import Counter, defaultdict
from itertools import accumulate, combinations, product

from sympy import Poly, cyclotomic_poly, symbols

from check_asymmetric_factors import inventory, spectrum


def triples(word):
    cuts = [i for i, bit in enumerate(word, 1) if bit]
    n = len(word) + 1
    return Counter(tuple(sorted((i, j-i, n-j))) for i, j in combinations(cuts, 2))


def folded_counts(parts, n):
    counts = Counter()
    for triple, multiplicity in parts.items():
        for gap in triple:
            counts[gap] += multiplicity
    return tuple(counts[t] + counts[n-t] for t in range(1, n))


def correlation(a, b):
    n = len(a)
    return tuple(sum(x * b[(i+t) % n] for i, x in enumerate(a))
                 for t in range(1, n))


def data(word):
    c = (0,) + word
    pairs = tuple(x+y for x, y in zip(word, reversed(word)))
    folded = folded_counts(triples(word), len(c))
    k = sum(word)
    assert folded == tuple((k-1)*p + r for p, r in zip(pairs, correlation(c, c)))
    return pairs, folded


def contrasts(left, right):
    a = (0,) + tuple(x-y for x, y in zip(left, right))
    b = (0,) + tuple(x-y for x, y in zip(left, reversed(right)))
    return a, b


def check_pair(left, right, first, second):
    a, b = contrasts(left, right)
    residual = tuple(x-y for x, y in zip(first, second))
    assert correlation(a, b) == residual and not any(x*y for x, y in zip(a, b))
    return not any(residual)


def check_characters(left, right):
    pairs, first = data(left)
    other, second = data(right)
    assert pairs == other
    agrees = check_pair(left, right, first, second)
    a, b = contrasts(left, right)
    A, B = spectrum(a), spectrum(b)
    # The normalization is omitted in spectrum; reflection gives the minus sign.
    C = spectrum([0] + [x-y for x, y in zip(first, second)])
    z = symbols('z')
    modulus = Poly(cyclotomic_poly(len(a), z), z)
    assert all((p*q + r).rem(modulus).is_zero for p, q, r in zip(A, B, C))
    assert agrees == all(p.is_zero or q.is_zero for p, q in zip(A, B))
    return agrees


def path_profile(word):
    heights = list(accumulate(word, initial=0))
    return [sorted(y-x for x, y in zip(heights, heights[t:]))
            for t in range(len(heights))]


def check_path_coefficients(word):
    # Multiply the two path polynomials directly, tracking both exponents.
    forward = tuple(accumulate(word, initial=0))
    backward = tuple(accumulate(reversed(word), initial=0))
    degree, k = len(word), sum(word)
    coefficients = Counter((i+j, x+y) for i, x in enumerate(forward)
                           for j, y in enumerate(backward) if i+j >= degree)
    expected = Counter((degree+s, k+height)
                       for s, row in enumerate(path_profile(word)) for height in row)
    assert coefficients == expected


def mixed(left, right):
    a, b = contrasts(left, right)
    def coefficient(word):
        return sum(m * sum(a[x]*b[y] for i, x in enumerate(gaps)
                           for j, y in enumerate(gaps) if i != j)
                   for gaps, m in triples(word).items())
    return coefficient(left) - coefficient(right)


def check_controls():
    # The equivalence permits either or both contrasts to vanish.
    for word in ((), (1,), (0, 0), (1, 0, 0), (1, 1, 1)):
        assert check_characters(word, word)
        assert check_characters(word, word[::-1])
    # At the midpoint folding doubles the multiplicity, even for repeated gaps.
    assert folded_counts(triples((1, 1, 0)), 4) == (2, 2, 2)
    assert folded_counts(triples((1, 1)), 3) == (3, 3)
    left, right = (1, 0, 0, 0), (0, 1, 0, 0)
    assert triples(left) == triples(right) and data(left)[0] != data(right)[0]
    a, b = contrasts(left, right)
    assert any(not p.is_zero and not q.is_zero for p, q in zip(spectrum(a), spectrum(b)))
    assert not check_characters((1, 1, 0, 0), (0, 1, 0, 1))
    # Three copies of an inner word with only its first bit set.
    def equal_products(q):
        x, y = [tuple(int(i % q == 1 or i == join) for i in range(1, 3*q))
                for join in (q, 2*q)]
        assert x not in (y, y[::-1]) and inventory(x) == inventory(y)
        assert check_characters(x, y) and mixed(x, y) == 0
        return x, y

    equal_products(3)
    x, y = [tuple(1-bit if i in (2, 13) else bit for i, bit in enumerate(w, 1))
            for w in equal_products(5)]
    assert check_characters(x, y) and mixed(x, y) == 0
    assert triples(x) == triples(y) and path_profile(x) != path_profile(y)
    assert inventory(x) != inventory(y)
    print('PASS: weight 15, equal through three parts but different path profiles')
    x, y = [tuple(map(int, s)) for s in ('10011000100001010100010', '01010100010000110010001')]
    assert check_characters(x, y) and path_profile(x) == path_profile(y)
    assert 2*mixed(x, y) == -36 and triples(x) != triples(y)
    print('PASS: weight 24, equal folded counts but twice the mixed difference is -36')


def sweep():
    words = pairs = separated = 0
    for n in range(1, 13):
        groups = defaultdict(list)
        for word in product((0, 1), repeat=n-1):
            check_path_coefficients(word)
            key, folded = data(word)
            groups[key].append((word, folded))
            words += 1
        for group in groups.values():
            for (x, first), (y, second) in combinations(group, 2):
                pairs += 1
                separated += check_pair(x, y, first, second)
    assert 0 < separated < pairs
    print(f'PASS: {words} words, {pairs} distinct pairs with matching two-part data, '
          f'{separated} with equal folded counts')


if __name__ == '__main__':
    sweep()
    check_controls()
    print('ALL PASS')
