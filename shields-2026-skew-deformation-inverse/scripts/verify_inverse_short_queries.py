r"""Paper section `app:finite` (Exact short-query calculations).

Exact weighted strip recurrences for `lem:finite-width`,
`lem:finite-precision`, and the named pair of `prop:nine-ratios`.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb

F = Fraction
RATIOS = ((1, 0), (2, 1), (2, 0))
NAMED = ((2, 3, 1, 2, 1), (2, 1, 2, 3, 1))


def ribbons(n):
    for cuts in range(1 << (n - 1)):
        endpoints = (0, *(i for i in range(1, n) if cuts & (1 << (i - 1))), n)
        counts = tuple(b - a for a, b in zip(endpoints, endpoints[1:]))
        if counts <= counts[::-1]:
            yield counts


def lengths(counts):
    inner = [0] * len(counts)
    for i in range(len(inner) - 2, -1, -1):
        inner[i] = inner[i + 1] + counts[i + 1] - 1
    return tuple(inner), tuple(a + b for a, b in zip(inner, counts))


def mul(a, b):
    return tuple(sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(len(a)))


def div(a, b):
    result = []
    for k, x in enumerate(a):
        result.append(F(x - sum(b[k - i] * q for i, q in enumerate(result)), b[0]))
    return tuple(result)


class Strips:
    def __init__(self, counts):
        self.n = sum(counts)
        self.inner, self.outer = lengths(counts)
        self.steps = cache(self._steps)
        self.cells = cache(self._cells)
        self.weights = cache(self._weights)

    def _steps(self, state, count):
        result = []
        for columns in combinations([i for i, h in enumerate(state) if h < self.outer[i]], count):
            target = tuple(h + (i in columns) for i, h in enumerate(state))
            if all(x >= y for x, y in zip(target, target[1:])):
                result.append((columns, target))
        return result

    def _cells(self, state, column):
        return tuple((sum(h > i for h in state[column + 1:]), state[column] - i - 1)
                     for i in range(state[column]))

    def _weights(self, state, target, columns, mode):
        if mode in ('value', 'hall'):
            exponents = tuple(state[i - 1] - state[i] for i in columns if i and i - 1 not in columns)
            if mode == 'value':
                # A common multiplier per new cell keeps every path integral.
                w = 3 ** (self.n * (len(columns) - len(exponents)))
                for e in exponents:
                    w *= (3 ** e - 1) * 3 ** (self.n - e)
                return w
            w = (1, 0, 0, 0)
            for e in exponents:
                w = mul(w, tuple(int(i == 0) - int(i == e) for i in range(4)))
            return w
        if mode == 'transverse':
            counts = [0] * self.n
            for i in columns:
                for direction, p in ((1, target), (-1, state)):
                    for arm, leg in self.cells(p, i):
                        counts[arm + leg] += direction
            return tuple(counts)
        assert mode == 'jack'
        w = (1, 0, 0, 0)
        for i in columns:
            old = (1, 0, 0, 0)
            new = (1, 0, 0, 0)
            for p, where in ((state, 0), (target, 1)):
                c = (1, 0, 0, 0)
                for arm, leg in self.cells(p, i):
                    h = arm + leg + 1
                    c = mul(c, div((h, arm, 0, 0), (h, arm + 1, 0, 0)))
                if where == 0:
                    old = c
                else:
                    new = c
            w = mul(w, div(new, old))
        return w

    def coefficients(self, contents, mode):
        if mode == 'value':
            table = {self.inner: 1}
        elif mode == 'transverse':
            table = {self.inner: (1, *(0,) * self.n)}
        else:
            table = {self.inner: (1, 0, 0, 0)}
        if mode == 'value':
            for count in contents:
                next_table = Counter()
                for state, scalar in table.items():
                    for columns, target in self.steps(state, count):
                        next_table[target] += scalar * self.weights(state, target, columns, mode)
                table = next_table
            return table.get(self.outer, 0)
        dimension = len(table[self.inner])
        zero = (0,) * dimension
        for count in contents:
            next_table = defaultdict(lambda: zero)
            for state, v in table.items():
                for columns, target in self.steps(state, count):
                    w = self.weights(state, target, columns, mode)
                    if mode == 'transverse':
                        out = (v[0], *(x + v[0] * z for x, z in zip(v[1:], w)))
                    else:
                        out = mul(v, w)
                    next_table[target] = tuple(a + b for a, b in zip(next_table[target], out))
            table = next_table
        return table.get(self.outer, zero)


def contents(n):
    return tuple((2,) * k + (1,) * (n - 2*k) for k in range(3))


def domain(rows, i, j):
    return rows[j][0] and (i, j) != (2, 0) or (i, j) == (2, 0) and rows[i][0]


def max_orders(rows, expected, distinct=None):
    for test, (i, j) in enumerate(RATIOS):
        groups = defaultdict(list)
        for readings in rows.values():
            if domain(readings, i, j):
                groups[F(readings[i][0], readings[j][0])].append((readings[i], readings[j]))
        if distinct:
            assert (sum(map(len, groups.values())), len(groups)) == distinct[test]
        largest = 0
        for group in groups.values():
            for (a, b), (c, d) in combinations(group, 2):
                cross = tuple(x - y for x, y in zip(mul(a, d), mul(c, b)))
                order = next((i for i, x in enumerate(cross) if x), None)
                assert order is not None, (a, b, c, d)
                largest = max(largest, order)
        assert largest == expected[test]


def normalized(a, b):
    x, y = a[0], b[0]
    return F(x, y), tuple(F(y * i - x * j, y ** 2) for i, j in zip(a[1:], b[1:]))


def jack_scalar(jet):
    return jet[0], -sum(x / i for i, x in enumerate(jet[1], 1))


def nontrivial(groups):
    return {frozenset(g) for g in groups.values() if len(g) > 1}


def secant(a, b, c):
    n = a + b + c
    u, v = comb(n, a), comb(n, c)
    mass = u * comb(b+c, b)
    return F(mass*(a*b+b*c+c*a)-u*a*(n-a)-v*c*(n-c), mass-u-v+1)


def check_secants():
    cases = ((2,1),(2,2),(2,3),(2,4),(3,2),(4,2))
    increments = [secant(a+1,b,a+1)-secant(a,b,a+2) for a,b in cases]
    assert increments == [F(x) for x in ('336/355','137984/145027','219528/237541',
                                        '646020/716941','814140/838417','91894968/93619829')]
    tails = []
    for a,b in ((5,2),(3,3),(2,5)):
        c = a + 2
        u,v = comb(a+b,b),comb(c+b,b)
        tails.append((F(a*b,u)+F(c*b,v))/(1-F(1,u)-F(1,v)))
    assert tails == [F(218,233),F(67,87),F(80,119)]
    rows = [ [F(z) for z in r.split()] for r in (
        '180/13 840/61',
        '1260/71 546/31',
        '672/31 10080/449',
        '10080/379 28728/1051 42336/1513')]
    for n, row, max_ratio in zip(range(6,10), rows, (F(6,13),F(30,71),F(180,449),F(588,1513))):
        assert row == [secant((n-b)//2,b,(n-b+1)//2) for b in range(1,n//3+1)]
        assert max(row) == n*(n-1)*max_ratio and max_ratio < F(1,2)
        bound = n + F((n-1)**2,4) + 1
        assert F(n**3,4*(n-1)) < bound < max(row)
    print('PASS: local secant increments, tail bounds and four exact maxima')


def check_width():
    for n, count in ((4, 6), (5, 10), (9, 136)):
        ratios = {}
        for c in ribbons(n):
            s = Strips(c)
            u, v, w = (s.coefficients(p, 'value') for p in contents(n))
            assert u > 0 and (v > 0) == (len(c) > 1)
            ratios[c] = F(v, u), F(w, v) if v else None
        assert len(ratios) == count
        assert all(len({x[i] for x in ratios.values()}) == count for i in (0, 1))
        if n == 5:
            assert ratios[(1, 2, 2)][0] == F(1269, 2086)
            assert ratios[(1, 1, 3)][0] == F(81, 128)
    print('PASS: weighted width comparisons and both exact specialized ratios')


def check_precision():
    for n, count, expected in ((7, 36, (1, 1, 0)), (9, 136, (3, 2, 2))):
        hall = {}
        base = {}
        for c in ribbons(n):
            s = Strips(c)
            hall[c] = tuple(s.coefficients(p, 'hall') for p in contents(n))
            if n == 9:
                u, v, w = (s.coefficients(p, 'transverse') for p in contents(n))
                base[c] = s, u, normalized(v, u), normalized(w, u)
        assert len(hall) == count
        max_orders(hall, expected, ((36, 33), (35, 29), (34, 34)) if n == 7 else None)
    trans, jack = defaultdict(list), defaultdict(list)
    trans522, jack522 = defaultdict(list), defaultdict(list)
    for c, (s, unit, v, _) in base.items():
        trans[v].append(c)
        jack[jack_scalar(v)].append(c)
        witness = normalized(s.coefficients((5, 2, 2), 'transverse'), unit)
        trans522[v, witness].append(c)
        jack522[jack_scalar(v), jack_scalar(witness)].append(c)
    canonical_pair = {frozenset(min(c, c[::-1]) for c in NAMED)}
    assert nontrivial(trans) == nontrivial(jack) == canonical_pair
    assert not nontrivial(trans522) and not nontrivial(jack522)
    named=tuple(min(c, c[::-1]) for c in NAMED)
    for col, factors in ((2,(-917,198,140,168,84,0,204,0,123)),
                         (3,(-875,156,140,168,84,0,204,0,123))):
        assert base[named[0]][col] == base[named[1]][col]
        constant, vector = base[named[0]][col]
        assert constant == (F(1, 2) if col == 2 else F(871, 3526))
        assert tuple(x * 7052 for x in vector) == factors
    def read_522(c):
        s, unit, _, _ = base[c]
        return normalized(s.coefficients((5, 2, 2), 'transverse'), unit)
    f, g = map(read_522, named)
    assert tuple((x - y) * 3526 for x, y in zip(f[1], g[1])) == (0,-1,0,1,1,0,-1,0,0)
    assert jack_scalar(f)[1] - jack_scalar(g)[1] == F(27, 493640)
    out = []
    for c in NAMED:
        s = Strips(c)
        a, b, d = (s.coefficients(p, 'jack') for p in contents(9))
        out.append((div(b, a), div(d, b), div(d, a)))
    for f, g, want in zip(*out, (F(-2355399, 30460056200), F(348219, 6092011240), F(348219, 12184022480))):
        order = 3 if want < 0 else 2
        assert f[:order] == g[:order] and f[order] - g[order] == want
    print('PASS: Hall orders at seven and nine, joint first-jet pivots, and exact named-pair Jack orders')


def partitions(n, at_most):
    if n == 0:
        yield ()
        return
    for head in range(min(n, at_most), 0, -1):
        for tail in partitions(n - head, head):
            yield (head, *tail)


@cache
def elementary_coefficient(factors, content):
    if not content:
        return int(not any(factors))
    total = 0
    for occupied in combinations([i for i, room in enumerate(factors) if room], content[0]):
        rest = tuple(room - (i in occupied) for i, room in enumerate(factors))
        total += elementary_coefficient(rest, content[1:])
    return total


def check_named_factorization():
    f, g = (Strips(c) for c in NAMED)
    assert (f.inner, f.outer, g.inner, g.outer) == (
        (3, 1, 1, 0, 0), (5, 4, 2, 2, 1), (3, 3, 2, 0, 0), (5, 4, 4, 3, 1))
    for s in (f, g):
        for lam in (s.inner, s.outer):
            assert tuple(sum(h >= i for h in lam) for i in range(1, 6)) == lam
    a = (0, 0, 1, 0, 0, -1, 0, 0, 0)
    b = (0, 1, 0, -1, -1, 0, 1, 0, 0)
    # Touched-column hook ratios give the raw Q convention.
    terms = (((1, 1, 1, 2, 4), 1), ((1, 1, 1, 3, 3), -1),
             ((1, 1, 3, 4), 1), ((1, 2, 2, 4), -2), ((2, 2, 2, 3), 1))
    six = {(5, 3, 1): (1, 0), (5, 2, 2): (2, -1), (5, 2, 1, 1): (5, -1),
           (4, 4, 1): (2, 1), (4, 3, 2): (6, 0), (4, 3, 1, 1): (14, 2)}
    for p in partitions(9, 9):
        first = f.coefficients(p, 'transverse')
        second = g.coefficients(p, 'transverse')
        sigma = first[0]
        assert sigma == second[0]
        c = sum(mult * elementary_coefficient(factors, p) for factors, mult in terms)
        assert tuple(x - y for x, y in zip(first[1:], second[1:])) == tuple(
            rate_a * sigma + rate_b * c for rate_a, rate_b in zip(a, b))
        if p in six:
            assert (sigma, c) == six[p]
    print('PASS: named shapes, six readings and full monomial factorization')


if __name__ == '__main__':
    check_secants()
    check_width()
    check_precision()
    check_named_factorization()
    print('ALL PASS')
