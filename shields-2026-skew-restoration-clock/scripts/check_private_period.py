r"""Paper section `sec:private-period` (One-sided periods of a neutral strip).

Check the neutral projection of lem:period-sum on true closed domino words.
Compare the finite-depth test of prop:private-period with actual mask unions
and test the period on rows off the new grid used in sec:proper-subgroup.
The two computations use exact SymPy arithmetic and integer masks respectively.
A single specialization can refute a putative repetition, not prove one.
"""

from functools import reduce
from operator import or_

from sympy import Matrix, S, divisors, eye, factorial


def excess(word):
    return sum(bits.bit_count() - 1 for bits in word)


def close(period, restore, label, end):
    # Bits are Y and 1-X.  The initial period restores a missing seat;
    # the last head drops the one remaining seat at its true end.
    p = len(period)
    assert label in (1, 2) and not (period[restore] & label)
    assert period[end] in (1, 2)
    assert excess(period) == 0 and excess(period[:end+1]) == 0
    assert all(excess(period[:i]) >= 0 for i in range(1, p))
    word = list(period) * 2 + list(period[:end+1])
    word[restore] |= label
    word[-1] = 0
    assert word[0] == 3 and excess(word) == 0
    assert all(excess(word[:i]) > 0 for i in range(1, len(word)))
    assert sum(len({c & bit for c in word[i::p]}) > 1
               for i in range(p) for bit in (1, 2)) == 2
    return word


def projection(period, restore, label):
    # Two true periodic squares suffice for signed entries through depth p-1
    # on rows in the second period, by the actual cut at the next period.
    n = 2 * len(period)
    cols = [i for i, c in enumerate(period * 2) if c & 1]
    rows = [i for i, c in enumerate(period * 2) if not c & 2]

    def mul(coefficients):
        return Matrix(n, n, lambda i, j: coefficients[i-j] if i >= j else 0)

    h = mul([S.One / factorial(i) for i in range(n)])
    basis = eye(n)
    L = basis[:, cols] * h.extract(rows, cols).inv() * basis[rows, :]
    if label == 2:  # restore the output
        u = L[:, restore]
    else:  # restore the input
        u = basis[:, restore] - L * h[:, restore]
    assert u[0] != 0
    u = u / u[0]
    v = h * u
    assert (u if label == 1 else v)[restore] != 0
    assert all(not u[i] for i in range(n) if i not in cols and (i != restore or label != 1))
    assert all(not v[i] for i in rows if i != restore or label != 2)
    return mul(u).inv() * L * mul(v)


def _fold(word, d):
    return [reduce(or_, word[i::d]) for i in range(d)]


def check(period, restore, label, end, q, *, upper_only=None):
    p = len(period)
    actual = close(period, restore, label, end)
    P = projection(period, restore, label)
    candidates = [d for d in divisors(p) if d % q == 0]
    templates = set()
    for d in candidates:
        union = _fold(actual, d)
        if excess(union) == 1:
            templates.add(d)
            assert union == actual[:d]
    assert p in templates

    def agrees(d, depth, grid=q):
        def entry(i, reach):
            return P[p+i, p+i+reach] if i+reach < p else 0
        return all(entry(i, reach) == entry((i+d) % p, reach)
                   for i in range(p) if i % grid for reach in range(-depth, p))

    if upper_only is not None:
        assert agrees(upper_only, 0)
        assert not agrees(upper_only, 1)
        assert (P[4, 3], P[16, 15]) == (1, 0)
    for D in candidates:
        expected = {d for d in templates if D % d == 0}
        measured = {d for d in candidates if D % d == 0 and agrees(d, D-2)}
        assert bool(measured) == bool(expected), (period, restore, D)
        if expected:
            assert min(measured) == min(expected)
        assert agrees(D, D-1) == bool(expected)
        assert agrees(D, p-1) == bool(expected)
    for d in templates:
        assert agrees(d, p-1, grid=d), (period, restore, d)
    return min(templates)


if __name__ == '__main__':
    assert check((1, 2)*2, 0, 2, 0, 2) == 2
    # At a doubly vacant phase the restoration leaves the other label absent.
    vacant = (3, 0, 1)*2
    for label in (1, 2):
        assert close(vacant, 1, label, 2)[:3] == [3, label, 1]
        assert check(vacant, 1, label, 2, 3) == 3
    # The nonzero steps 6 and 12 at pitch 18 generate a proper subgroup
    # of the multiples of 3.  These are individual readings, not proposed
    # Schur-equal pairs realizing two nonempty contrasts.
    sector = (3, 1, 2, 0, 1, 2)
    changed = (3, 1, 2, 0, 2, 1)
    assert check((1, 2, 1)*6, 0, 2, 0, 3) == 3
    for restore, label in ((1, 2), (2, 1)):
        assert check(sector*3, restore, label, 4, 3) == 6
        assert check(sector*2 + changed, restore, label, 4, 3) == 18
    # The two private triples have different first private bits.  The late
    # change at a multiple of three leaves all private upper rows unchanged
    # but creates a second varying position modulo six.
    ribbon = (1, 1, 2, 1, 2, 2)*2 + (1, 1, 2, 2, 2, 2)
    # Bit 1 selects an input, bit 2 allows an output.
    restored = close(ribbon, 0, 2, 0)
    assert _fold(restored, 3) == [3, 3, 2]
    assert _fold(restored, 6) == [3, 1, 2, 3, 2, 2]
    assert check(ribbon, 0, 2, 0, 3, upper_only=6) == 18
    print('PASS: private periods 3, 6 and 18; both off-origin restorations; changed-sector controls')
    print('PASS: upper period six alone does not imply signed period six')
