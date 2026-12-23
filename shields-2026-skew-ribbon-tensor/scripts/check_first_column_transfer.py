r"""Paper section `app:first-column` (Recognition from the first columns).

Independent check of `lem:six-slots` without using the centered operator.
Test `eq:prefix-test` by integer convolution on the six monomials
1, x, y, x^2, xy, x^2 y modulo x^3 and y^2.  A slot carries a binary
mask value, not a freely chosen series coefficient.  Even when physical
indices coincide, allowing the slots independent bits only enlarges the test.
"""

from collections import Counter
from itertools import product

SLOTS = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (2, 1))
SPLITS = [
    tuple(
        (k, SLOTS.index((a - i, b - j)))
        for k, (i, j) in enumerate(SLOTS)
        if k and i <= a and j <= b
    )
    for a, b in SLOTS
]
ONE = (1, 0, 0, 0, 0, 0)
FULL = (1,) * 6
WEIGHTS = (0, 7, 353, 17, 89, 61)


def solve(mask, rhs):
    result = []
    for bit, value, splits in zip(mask, rhs, SPLITS):
        result.append(bit * (value + sum(WEIGHTS[i] * result[j] for i, j in splits)))
    return tuple(result)


def divide(num, den):
    assert den[0] == 1
    result = []
    for value, splits in zip(num, SPLITS):
        result.append(value - sum(den[i] * result[j] for i, j in splits))
    return tuple(result)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def normalized(U, A, B, direct):
    first = solve(A, U)
    if direct:
        value = solve(B, add(solve(FULL, U), first))
    else:
        value = add(solve(FULL, first), solve(B, first))
    return divide(value, U)


def samples():
    # Index one is the smallest switch.  Slots 2, 4, 5 are spaced by it.
    for pairs in product(tuple(product(range(2), repeat=2)), repeat=4):
        p, q = zip((1, 1), (0, 1), *pairs)
        yield p, q, p, q, None
        for pos in (2, 4, 5):
            if p[pos] != q[pos]:
                continue
            # A reflected-source disagreement is flanked by opposite switches.
            if pos == 2 and (p[4], q[4]) != (0, 1):
                continue
            if pos == 4 and ((p[2], q[2]) != (1, 0) or (p[5], q[5]) != (0, 1)):
                continue
            if pos == 5 and (p[4], q[4]) != (1, 0):
                continue
            if pos == 2 and q[5] - p[5] != q[3] - p[3]:
                continue
            if pos == 5 and q[2] - p[2] != p[3] - q[3]:
                continue
            w, z = list(p), list(q)
            w[pos] = z[pos] = 1 - p[pos]
            yield p, q, tuple(w), tuple(z), pos


def potential(A, B, p, w, i):
    a, b, x, y = A[0], B[0], B[i], A[i]
    return (
        (1 + b) * (x - b)
        - a * (y - a)
        + p[i] * (x * (1 + y) - b * (1 + a))
        - w[i] * (y * (1 + x) - a * (1 + b))
    )


def check():
    totals = Counter()
    for p, q, w, z, pos in samples():
        U, V, W, Z = [solve(mask, ONE) for mask in (p, q, w, z)]
        if divide(V, U) != divide(Z, W):
            continue
        for a, b in product(range(2), repeat=2):
            # The coefficient linear in a switched generator fixes B-A.
            choices = [[(a, b)]] + [
                [(x, y) for x, y in product(range(2), repeat=2) if p[i] == q[i] or y - x == b - a]
                for i in range(1, 6)
            ]
            for states in product(*choices):
                A, B = zip(*states)
                if sub(normalized(V, A, B, True), normalized(U, A, B, True)) != sub(
                    normalized(Z, A, B, False), normalized(W, A, B, False)
                ):
                    continue
                totals['accepted'] += 1
                if B[1] != b:
                    totals['jump'] += 1
                    assert (B[3], A[3], p[3], q[3]) == (1 - b, b, b, b)
                    continue
                if pos == 4:
                    assert B[2] == B[4] == B[5]
                if a == b:
                    if pos == 2:
                        assert B[4] == B[5]
                        assert (
                            potential(A, B, p, w, 5) != 1 - 2 * b
                            or potential(A, B, p, w, 4) == 1 - 2 * b
                        )
                    if pos is None:
                        # The last edge of this triple cannot go from a
                        # deviation to the base, or from the base to level one.
                        strength = [(1 - 2 * b) * potential(A, B, p, w, k) for k in (4, 5)]
                        assert B[4] == b or B[5] != b
                        if b == 1:
                            assert B[4] == B[5]
                        assert strength[1] != 1 or strength[0] == 1
    assert totals == Counter(accepted=2916, jump=65)
    print('PASS independent six-slot check:', dict(totals))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('The six-slot check requires assertions enabled.')
    check()
    print('ALL PASS')
