r"""Paper section `sec:introduction` (Introduction): `thm:inner`.

Paper section `sec:repetition` (Repetition away from a subgroup): `eq:profile`, `ex:spacing`.
Paper section `sec:quotient` (Sampling and the quotient graph): `prop:graph`, `eq:cutoff`.
Paper section `sec:factor` (The common inner factor and factor reversals):
`eq:primitive`, `cor:reversals`.

Group words by complete unsigned inventories.  Compare the support of a
SymPy polynomial quotient with the step-coordinate recurrence and recover
the inner factors in each reading independently by reconstructing the words.
"""

from collections import Counter, defaultdict
from itertools import combinations, product

from sympy import ZZ, igcd
from sympy.polys.rings import ring


def inventory(word):
    cuts = [i for i, bit in enumerate(word, 1) if bit == '1']
    counts = Counter()
    for size in range(len(cuts) + 1):
        for kept in combinations(cuts, size):
            ends = (0, *kept, len(word) + 1)
            counts[tuple(sorted(b - a for a, b in zip(ends, ends[1:])))] += 1
    return counts


def quotient_coefficients(x, y):
    n = len(x) + 1
    ring_h, *h = ring('h1:' + str(n), ZZ)

    def boundary(word):
        u = [ring_h.one]
        for i, bit in enumerate(word, 1):
            u.append(-sum(h[i-j-1] * u[j] for j in range(i)) if bit == '1' else ring_h.zero)
        return u

    ux, uy = boundary(x), boundary(y)
    ratio = [ring_h.one]
    for i in range(1, n):
        ratio.append(uy[i] - sum(ratio[j] * ux[i-j] for j in range(i)))
    return ratio


def quotient_support(x, y):
    return {i for i, coeff in enumerate(quotient_coefficients(x, y)) if i and coeff}


def step_support(x, y):
    # In the independent step coordinates of A proof of ribbon Schur
    # equivalence by mixed derivatives, the coefficient at i is a sum
    # of v_j times earlier coefficients for x_j != y_i.  All coefficients
    # are nonnegative, so a single contributing term certifies support.
    supported = [True]
    for i, bit in enumerate(y, 1):
        supported.append(any(supported[i-j] and x[j-1] != bit for j in range(1, i+1)))
    return {i for i in range(1, len(supported)) if supported[i]}


def sample(word, q):
    return word[q-1::q]


def compose(outer, inner):
    return inner + ''.join(bit + inner for bit in outer)


def common_weights(x, y):
    n = len(x) + 1
    # Rebuild both words from the same initial block, including every join.
    return {q for q in range(1, n + 1) if n % q == 0 and
            all(compose(sample(w, q), x[:q-1]) == w for w in (x, y))}


def check_graph(x, y):
    n = len(x) + 1
    support = quotient_support(x, y)
    assert support and support == step_support(x, y)
    g = igcd(n, *support)
    weights = common_weights(x, y)
    assert g in weights and all(g % q == 0 for q in weights)
    for e in range(1, n):
        if n % e == 0:
            assert (g % e == 0) == all(k % e == 0 for k in support if k <= n-e)
    a, b = sample(x, g), sample(y, g)
    assert a != b and inventory(a) == inventory(b)
    assert common_weights(a, b) == {1}
    if g > 1:
        assert igcd(n // g, *quotient_support(a, b)) == 1
    return g


def check_readings(x, y):
    # thm:inner: select the mate from the first asymmetric step.
    n = len(x) + 1
    i0 = next(i for i, bit in enumerate(x, 1) if bit != x[-i])
    assert y[i0-1] != y[-i0]
    mate = y if x[i0-1] == y[i0-1] else y[::-1]
    aligned = common_weights(x, mate)
    p = max(aligned)
    assert all(p % q == 0 for q in aligned)
    for w in (x[:p-1], sample(x, p), sample(mate, p)):
        assert w != w[::-1]

    # eq:profile: determine the period without using the inner weights.
    b = igcd(n, *(i for i, (a, c) in enumerate(zip(x, mate), 1) if a != c))
    profile = [0] + [int(x[i-1]) - int(mate[-i]) for i in range(1, b)]
    d = next(j for j in range(1, b+1) if b % j == 0 and profile[j:] == profile[:-j])
    assert profile[i0] == -profile[d-i0] != 0
    assert 2*i0 + 1 <= d <= p and p % d == 0 and 3*p <= n

    # For a given weight the first copy fixes the inner, so comparing
    # weights distinguishes the literal factors, including the unit.
    opposite = common_weights(x, mate[::-1])
    assert opposite == {q for q in aligned if x[:q-1] == x[:q-1][::-1]}
    assert all(i0 % q == 0 for q in opposite)
    return mate, i0, p, opposite


def check_products():
    # Reversing only a nonpalindromic outer gives an equal pair.  A
    # nonpalindromic inner prevents this from reversing the entire word.
    outers = [''.join(a) for n in range(3, 6) for a in product('01', repeat=n-1)
              if a != a[::-1]]
    cases = nonunit = 0
    for p in range(3, 10):
        for bits in product('01', repeat=p-1):
            if bits == bits[::-1]:
                continue
            inner = ''.join(bits)
            for outer in outers:
                x, h = compose(outer, inner), compose(outer[::-1], inner)
                assert x != h and x != h[::-1]
                mate, _, _, opposite = check_readings(x, h)
                assert mate == h
                cases += 1
                nonunit += len(opposite) > 1
    assert 0 < nonunit < cases
    print(f'PASS: {cases} ordered products, {nonunit} with a nonunit opposite inner')


def check_spacing():
    # ex:spacing: the reflected differences have period five, not the bits.
    inner = ''.join('1' if i in {1, 6, 7, 8, 11} else '0' for i in range(1, 15))
    x, y = (compose(outer, inner) for outer in ('10', '01'))
    assert [i for i, (a, b) in enumerate(zip(x, y), 1) if a != b] == [15, 30]
    profile = [0] + [int(a) - int(b) for a, b in zip(x, reversed(y))]
    assert profile == [0, 1, 0, 0, -1] * 9
    assert x[1] != x[6]

    a, b = sample(x, 5), sample(y, 5)
    assert (a, b) == ('00100000', '00000100')
    ratio = quotient_coefficients(a, b)
    h = ratio[0].ring.gens
    h3, h6 = h[2], h[5]
    assert ratio == [1, 0, 0, h3, 0, 0, h3**2 - h6, 0, 0]
    steps = {k for k in range(1, 8) if ratio[k]}
    for v in range(9):
        assert {u for u in range(9) if abs(u - v) in steps} == {(v + 3) % 9, (v + 6) % 9}
    p = 5 * check_graph(a, b)
    assert p == 15 and common_weights(x, y) == {1, p}
    mate, i0, weight, _ = check_readings(x, y)
    assert mate == y and i0 == 1 and weight == p and 3 * p == len(x) + 1
    # eq:cutoff applies to the original words, not just their samples.
    support = step_support(x, y)
    assert igcd(45, *support) == p
    assert {15, 30} <= support and all(i % 5 == 0 for i in support if i <= 45-5)


def main():
    pairs = aligned = 0
    for n in range(3, 10):
        classes = defaultdict(list)
        for bits in product('01', repeat=n-1):
            word = ''.join(bits)
            classes[frozenset(inventory(word).items())].append(word)
        for group in classes.values():
            for x, y in combinations(group, 2):
                g = check_graph(x, y)
                pairs += 1
                if x != y[::-1]:
                    mate, _, p, _ = check_readings(x, y)
                    assert p == (g if mate == y else check_graph(x, mate))
                    aligned += 1
    assert aligned and pairs > aligned
    check_spacing()
    check_products()

    # The first asymmetric step need not be the first step.  Both initial
    # readings must select the same mate.  Check the maps on h_1 and h_2.
    x, y = (compose(outer, '0100') for outer in ('10', '01'))
    assert x[0] == x[-1] and x[1] != x[-2] and y not in (x, x[::-1])
    assert inventory(x) == inventory(y)
    assert check_readings(x, y) == check_readings(x, y[::-1]) == (y, 2, 5, {1})
    assert check_graph(x, y) == 5  # Equality at both weight bounds.
    assert inventory(x + '0' + x) == inventory(y + '0' + y)

    # Same first asymmetry and greatest weight; divisibility alone does
    # not decide whether the other reading shares the weight-two inner.
    for inner, expected in [('01000', {1, 2}), ('01100', {1})]:
        x, y = (compose(outer, inner) for outer in ('10', '01'))
        assert inventory(x) == inventory(y)
        assert check_readings(x, y) == (y, 2, 6, expected)

    # A reversed pair with a palindromic inner: divisors of the greatest
    # weight need not be inner weights themselves.
    x = compose('10', '10001')
    assert x != x[::-1] and check_graph(x, x[::-1]) == 6
    assert 2 not in common_weights(x, x[::-1])
    print(f'PASS: {pairs} distinct equal pairs through weight 9, {aligned} not reversals')
    print('PASS: delayed asymmetry, equal near-powers and a non-inner divisor')


if __name__ == '__main__':
    main()
