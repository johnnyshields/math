r"""Paper section `app:first-column` (Recognition from the first columns).

Check `eq:step-ratio` and `lem:shortening` in two truncated integer rings.

The coarse markers selecting the monomial square to zero separately.  The remaining
step coordinates are specialized to explicit integers.  These examples test
coefficient extraction for all masks of period dividing three, including
nonvanishing columns and both orderings of the arrows.
"""

from itertools import product


class Ring:
    def __init__(self, n, marker_count):
        self.n = n
        self.full = (1,) * n
        self.size = 1 << marker_count
        self.splits = [[(j, i ^ j) for j in range(i + 1) if j & i == j] for i in range(self.size)]
        self.one = [[int(not (i or j)) for j in range(n)] for i in range(self.size)]

    def add(self, x, y, sign=1):
        return [[a + sign * b for a, b in zip(c, d)] for c, d in zip(x, y)]

    def mul(self, x, y):
        return [
            [
                sum(x[a][i] * y[b][k - i] for a, b in ways for i in range(k + 1))
                for k in range(self.n)
            ]
            for ways in self.splits
        ]

    def solve(self, mask, y, rhs):
        # Compute D_mask(rhs) with D_mask=(I-mask*M_y)^(-1)*mask.
        out = [[0] * self.n for _ in self.splits]
        for j, ways in enumerate(self.splits):
            for k, c in enumerate(mask):
                if c:
                    out[j][k] = rhs[j][k] + sum(
                        y[a][i] * out[b][k - i] for a, b in ways for i in range(1, k + 1)
                    )
        return out

    def div(self, x, den):
        assert den[0][0] == 1 and all(not z[0] for z in den[1:])
        return self.solve(self.full, self.add(self.one, den, -1), x)

    def columns(self, p, q, w, z, v):
        u = self.add(self.one, [[a * b for a, b in zip(p, row)] for row in v], -1)
        hu = self.add(self.one, [[(1 - a) * b for a, b in zip(p, row)] for row in v], -1)
        y = self.add(self.one, self.div(hu, u), -1)
        assert self.solve(p, y, self.one) == u
        prefixes = [u] + [self.solve(mask, y, self.one) for mask in (q, w, z)]
        ratio = self.div(prefixes[1], u)
        assert self.div(prefixes[3], prefixes[2]) == ratio

        def column(a, b, flip=False):
            def normalized(x, direct):
                d = self.solve(a, y, x)
                if direct:
                    raw = self.solve(b, y, self.add(self.solve(self.full, y, x), d))
                else:
                    raw = self.add(self.solve(self.full, y, d), self.solve(b, y, d))
                return self.div(raw, x)

            U, V, W, Z = prefixes[2:] + prefixes[:2] if flip else prefixes
            diff = self.add(normalized(V, True), normalized(U, True), -1)
            return self.add(diff, self.add(normalized(Z, False), normalized(W, False), -1), -1)

        return ratio, column


def case(name, h, p, q, markers):
    n = len(p)
    w, z = (1,) + q[:0:-1], (1,) + p[:0:-1]
    s = sum(markers)
    M = n - s
    assert n % h == s % h == 0 and M > 0
    assert all(p[j] == q[j] == w[j] == z[j] for j in range(1, n) if j % h)
    r = Ring(n, len(markers))
    v = [[0] * n for _ in r.splits]
    v[0] = [(i + 1) * (-1) ** (i // 2) if i % h else 0 for i in range(n)]
    for i, j in enumerate(markers):
        v[1 << i][j] = 1
    R, column = r.columns(p, q, w, z, v)
    for i, row in enumerate(R[:-1]):
        weight = sum(j for t, j in enumerate(markers) if (1 << t) & i)
        assert all(not x for j, x in enumerate(row) if j != weight)
    c = R[-1][s]
    assert c and not any(R[-1][:s])
    newq = (1,) + q[s + 1 :]
    newp = (1,) + tuple(p[i] if i % h else newq[i] for i in range(1, M))
    switches = [j for j in range(1, M) if newp[j] != newq[j]]
    assert switches and all(newq[i] == newp[M - i] for i in range(1, M) if i % h)
    short = Ring(M, 0)
    Y, smaller = short.columns(newp, newq, newp, newq, [v[0][:M]])
    assert R[-1][s:] == [c * x for x in Y[0]]
    tested = nonzero = 0
    for A, B in product(product((0, 1), repeat=h), repeat=2):
        lhs = short.mul(Y, smaller(A * (M // h), B * (M // h)))[0]
        expected = [0] * s + [c * x for x in lhs]
        for flip in (False, True):
            actual = column(A * (n // h), B * (n // h), flip)
            assert not any(map(any, actual[:-1]))
            assert actual[-1] == expected
            tested += 1
            nonzero += bool(any(expected))
    assert (tested, nonzero) == (128, 120)
    print(
        name,
        'M',
        M,
        'new switches',
        switches,
        'tau',
        [j for j in range(1, n) if p[j] != w[j]],
        'coefficient',
        c,
        'tested',
        tested,
        'nonzero',
        nonzero,
    )
    if len(markers) > 1:
        assert p[s] == q[s] and any(newp[i] != newp[M - i] for i in range(h, M, h))
        # Replacing the common h-grid bits by zero need not recover Y.
        altp = tuple(x if not i or i % h else 0 for i, x in enumerate(newp))
        altq = tuple(x if not i or i % h else 0 for i, x in enumerate(newq))
        wrong, _ = short.columns(altp, altq, altp, altq, [v[0][:M]])
        assert wrong != Y


def bits(n, cuts):
    return (1,) + tuple(int(i in cuts) for i in range(1, n))


if __name__ == '__main__':
    # Three copies of an inner of weight nine, its reversal in the mate, same outer.
    p = bits(27, {9} | {9 * k + i for i in (1, 6, 8) for k in range(3)})
    q = bits(27, {9} | {9 * k + i for i in (1, 3, 8) for k in range(3)})
    case('two reflected-source discrepancies', 3, p, q, (3,))
    # Reversal pair; switches 6,12; grid-only coefficient v_3*v_6 at row 9.
    p = bits(18, {3, 12, 15} | {i for i in range(18) if i % 6 in (1, 5)})
    case('nonswitch witness', 3, p, (1,) + p[:0:-1], (3, 6))
    print('ALL PASS')
