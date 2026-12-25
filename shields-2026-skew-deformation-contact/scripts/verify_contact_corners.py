r"""Paper section `sec:corners` (Two ways of joining corners).

Check the Hall--Littlewood witness of `prop:hall-corners`, local column
products, alphabet evaluations and exact gcds in `eq:hall-gcd`.
"""

from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, product
from math import factorial, prod

from sympy import ZZ
from sympy.polys.rings import ring

R, t = ring('t', ZZ)
a, b = 1 - t, 1 - t**2
WORDS = ((2, 3, 1, 2, 1), (2, 1, 2, 3, 1))
TRIPLES = tuple(combinations(range(4), 3))


def partitions(n, cap):
    if n == 0:
        yield ()
        return
    for k in range(min(n, cap), 0, -1):
        for rest in partitions(n - k, k):
            yield (k, *rest)


def boundaries(word):
    lower = [0 for _ in word]
    for j in range(len(word) - 2, -1, -1):
        lower[j] = lower[j + 1] + word[j + 1] - 1
    return tuple(x + y for x, y in zip(lower, word)), tuple(lower)


def transpose(shape):
    return tuple(tuple(sum(h >= j for h in column) for j in range(1, len(shape[0]) + 1))
                 for column in shape)


def turn(shape):
    outer, inner = shape
    h = max(outer)
    return tuple(h - a for a in reversed(inner)), tuple(h - a for a in reversed(outer))


@cache
def strips(outer, inner, k):
    result = []
    for cols in combinations([j for j, (x, y) in enumerate(zip(inner, outer)) if x < y], k):
        nxt = tuple(x + (j in cols) for j, x in enumerate(inner))
        if all(x >= y for x, y in zip(nxt, nxt[1:])):
            result.append((cols, nxt))
    return result


@cache
def weight(mode, state, cols, nxt):
    if mode == 'P':
        return prod((1 - t**(state[j - 1] - state[j]) for j in cols
                     if j and j - 1 not in cols), start=R.one)
    extended = nxt + (0,)
    return prod((1 - t**(extended[j] - extended[j + 1]) for j in cols
                 if j + 1 not in cols), start=R.one)


@cache
def coefficient(mode, outer, state, content):
    if not content:
        return R.one if outer == state else R.zero
    return sum((weight(mode, state, cols, nxt) * coefficient(mode, outer, nxt, content[1:])
                for cols, nxt in strips(outer, state, content[0])), R.zero)


def vector(mode, shape):
    outer, inner = shape
    return {c: coefficient(mode, outer, inner, c) for c in partitions(9, 9)}


def ones(values, k):
    return sum((v * (factorial(k) // factorial(k - len(c))
                     // prod(factorial(x) for x in Counter(c).values()))
                for c, v in values.items() if len(c) <= k), R.zero)


def columns(word):
    stable = defaultdict(lambda: R.zero)
    eval4 = defaultdict(lambda: R.zero)
    for chain in product(*(tuple(combinations(range(4), k)) for k in word)):
        w = R.one
        for left, right in zip(chain, chain[1:]):
            for x in set(right) - set(left):
                w *= 1 - t**(sum(y < x for y in left) + sum(y > x for y in right))
        triple = next(c for c in chain if len(c) == 3)
        eval4[triple] += w
        if Counter(y for c in chain for y in c) == Counter({0: 4, 1: 2, 2: 2, 3: 1}):
            stable[triple] += w
    return [stable[J].exquo(a * b) for J in TRIPLES], [eval4[J] for J in TRIPLES]


def jet(z):
    return tuple(z.get((j,), 0) for j in range(3))


def main():
    shapes = [boundaries(w) for w in WORDS]
    assert shapes == [((5, 4, 2, 2, 1), (3, 1, 1, 0, 0)),
                      ((5, 4, 4, 3, 1), (3, 3, 2, 0, 0))]
    assert all(transpose(x) == x for x in shapes)
    (fs, fv), (gs, gv) = map(columns, WORDS)
    assert fs == [12-11*t-t**2+t**3, 6-2*t-6*t**2+2*t**3+t**4,
                  6-4*t-t**2-3*t**3+3*t**4, 0]
    assert [x-y for x, y in zip(fs, gs)] == [b*b-1, 1-b*b, t**2, 0]
    assert list(map(jet, fv)) == [(390,-765,-9),(390,-635,-425),(390,-690,-232),(270,-426,-126)]
    assert list(map(jet, gv)) == [(384,-800,68),(384,-640,-400),(384,-656,-284),(288,-420,-216)]
    for mode, power, scalar in [('P', 2, a), ('Q', 4, 1+t)]:
        v, w = (vector(mode, x) for x in shapes)
        lead = (t-1)**power * (t+1)
        assert v[5,3,1] == w[5,3,1] == lead
        assert v[4,2,2,1] == lead * (4*t**4 - 8*t**2 - 17*t + 24)
        assert w[4,2,2,1] == lead * (4*t**4 - 9*t**2 - 17*t + 24)
        assert all(all((v[c]-w[c]).get((i,), 0) == 0 for i in (0, 1)) for c in v)
        assert reduce(lambda x,y: x.gcd(y), (v[c]-w[c] for c in v)) == t**2 * lead
        assert reduce(lambda x,y: x.gcd(y), (v[c]*w[d]-w[c]*v[d] for c,d in combinations(v,2))) == t**2 * lead**2
        assert all(all(z.evaluate(t, r) == 0 for z in rep.values()) for rep in (v,w) for r in (-1,1))
        for shape, rep in zip(shapes, (v,w)):
            assert vector(mode, turn(shape)) == {c: scalar*z for c,z in rep.items()}
        if mode == 'P':
            assert ones(v,3) == ones(w,3) == 63-81*t-54*t**2+90*t**3-9*t**4-9*t**5
            assert jet(ones(v,4)) == (1440,-2516,-792) and jet(ones(w,4)) == (1440,-2516,-832)
    print('PASS: local column products, turn and first-jet identities, Hall gcds and alphabet values')
    print('ALL PASS')


if __name__ == '__main__':
    main()
