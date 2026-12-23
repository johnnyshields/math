r"""Paper section `sec:introduction` (Introduction).

Check `thm:common-inner` by enumerating inventories and extracting factors
from the words themselves.  In `sec:frequencies` (Three-part coarsenings
and a proper subgroup), check the common neighbor of `lem:conductor` and
the cosets of `prop:orientation` on `ex:period` by exact polynomial
reduction at a primitive root, using SymPy.
"""

from collections import Counter, defaultdict
from itertools import combinations, pairwise, product
from math import gcd, prod

from sympy import Poly, cyclotomic_poly, factorint, symbols


def inventory(word):
    cuts = [i for i, bit in enumerate(word, 1) if bit]
    return Counter(
        tuple(sorted(y - x for x, y in pairwise((0, *kept, len(word) + 1))))
        for size in range(len(cuts) + 1)
        for kept in combinations(cuts, size)
    )


def witnesses(left, right):
    n = len(left) + 1
    for mate in (right, right[::-1]):
        for q in range(3, n // 3 + 1):
            if n % q:
                continue
            inner = left[:q - 1]
            if inner == inner[::-1]:
                continue
            if any(word[j:j + q - 1] != inner
                   for word in (left, mate) for j in range(0, n, q)):
                continue
            a, b = left[q - 1::q], mate[q - 1::q]
            assert a != b and inventory(a) == inventory(b)
            assert a != a[::-1] and b != b[::-1]
            yield q, mate


def check_pairs():
    count = 0
    for n in range(1, 11):
        groups = defaultdict(list)
        for word in product((0, 1), repeat=n - 1):
            groups[frozenset(inventory(word).items())].append(word)
        for group in groups.values():
            for left, right in combinations(group, 2):
                if left != right[::-1]:
                    assert list(witnesses(left, right)), (left, right)
                    count += 1
    assert count > 0
    return count


def spectrum(word):
    # The common imaginary scalar and normalization do not affect equality.
    n = len(word)
    z = symbols('z')
    modulus = Poly(cyclotomic_poly(n, z), z)
    return [Poly(sum(bit * z**((u*j) % n) for j, bit in enumerate(word) if bit), z)
            .rem(modulus) for u in range(n)]


def check_cosets(amplitudes, shifts):
    n = len(amplitudes)
    subgroup = {0}
    for v in shifts:
        subgroup = {(k + j*v) % n for k in subgroup for j in range(n)}
    assert len(subgroup) == 5
    outside = set(range(n)) - subgroup
    assert any(amplitudes[u].is_zero for u in outside)
    assert any(not amplitudes[u].is_zero for u in outside)
    for u in outside:
        assert all(amplitudes[u] == amplitudes[(u + k) % n] for k in subgroup)


def check_common_neighbor():
    # Scale the first primitive point to 1.  At the full prime powers y is 1;
    # at the others it matches a representative v of the chosen order.
    for m in range(3, 61):
        powers = [p**e for p, e in factorint(m).items()]
        for v in range(1, m):
            divisor = gcd(m, v)
            if divisor == 1:
                continue
            full = prod(t for t in powers if gcd(t, v) == 1)
            if full == 1:
                continue
            rest = m // full
            k = full * ((1 - v) * pow(full, -1, rest) % rest)
            y = (1 - k) % m
            assert gcd(m, y) == divisor
            assert gcd(m, k - y) == gcd(m, k + y) == 1
            for other in range(1, m, rest):
                if gcd(m, other) == 1:
                    assert gcd(m, other - k) == divisor


def check_example():
    inner = (1, 6, 7, 8, 11)
    left, right = [tuple(int(i % 15 in inner or i == join) for i in range(1, 45))
                   for join in (15, 30)]
    assert inventory(left) == inventory(right)
    assert left not in (right, right[::-1])
    assert (15, right) in set(witnesses(left, right))
    a = [0] + [x - y for x, y in zip(left, right)]
    b = [0] + [x - y for x, y in zip(left, reversed(right))]
    assert b == [0, 1, 0, 0, -1] * 9 and left[1] != left[6]
    A, B = spectrum(a), spectrum(b)
    shifts = {i for i, value in enumerate(B) if not value.is_zero}
    assert shifts == {9, 18, 27, 36}
    assert all(A[i].is_zero for i in shifts)
    check_cosets(A, shifts)


if __name__ == '__main__':
    count = check_pairs()
    check_common_neighbor()
    check_example()
    print(f'PASS: {count} nontrivial equal pairs through weight 10; weight 45 factors and cosets')
    print('ALL PASS')
