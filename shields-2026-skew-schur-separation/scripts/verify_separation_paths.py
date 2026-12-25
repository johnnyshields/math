"""Exact matching checks for An exact contact formula and its limits, and
Hardness of individual alphabet sufficiency (`app:threshold-hardness`).

The polynomials are formal in the edge weights, not sampled evaluations.
"""
from itertools import combinations, product

from sympy import Matrix, Poly, expand, symbols

x, y, z, t = symbols('x y z t')


def path(weights):
    """Signed sum over all matchings of a path, by its first edge."""
    empty, last = 1, 1
    for weight in reversed(weights):
        empty, last = last, expand(last - weight * empty)
    return last


def word_path(word):
    return path(tuple((x, y, z)[int(c)] for c in word))


def check_seven_columns():
    common = 1 - 3*x - 3*y + 2*x*x + 6*x*y + 2*y*y - 2*x*x*y - 2*x*y*y
    words = (('001011', 2), ('011001', 2), ('001101', 1), ('010011', 3))
    triples = tuple(I for I in combinations(range(6), 3)
                    if all(b > a+1 for a, b in zip(I, I[1:])))
    assert tuple(tuple(i+1 for i in I) for I in triples) == ((1, 3, 5), (1, 3, 6), (1, 4, 6), (2, 4, 6))
    for word, expected in words:
        assert sum(sum(word[i] == '0' for i in I) == 2 for I in triples) == expected
        assert (expand(word_path(word) - common) == 0) == (expected == 2)
    assert expand(z*(path((x, x, y)) - path((x, y))) + z*x*(1-y)) == 0


def mirror_data(poly, vertices):
    """Recover color multiplicities in the ordered mirror pairs."""
    diagonals = {x: t, y: t, z: t}
    pair_count = vertices//2
    basis = [path((t,)*max(0, i-1))*path((t,)*(vertices-i-3))
             for i in range(pair_count)]
    basis = [Poly(p, t) for p in basis]
    responses = [Poly(-poly.diff(c).subs(diagonals), t) for c in (x, y, z)]
    powers = range(pair_count)
    matrix = Matrix([[b.nth(k) for b in basis] for k in powers])
    return matrix.inv() * Matrix([[r.nth(k) for r in responses] for k in powers])


def all_mirror_words(poly, vertices):
    mirror = mirror_data(poly, vertices)
    if any(c < 0 for c in mirror):
        return set()
    halves = []
    for row in mirror.tolist():
        assert all(n.is_Integer for n in row)
        pair = tuple(str(i) for i, n in enumerate(row) for _ in range(int(n)))
        assert len(pair) == 2
        halves.append((pair,) if pair == pair[::-1] else (pair, pair[::-1]))
    result = set()
    for pairs in product(*halves):
        word = ''.join(a for a, _ in pairs) + ''.join(b for _, b in reversed(pairs))
        if expand(word_path(word) - poly) == 0:
            result.add(min(word, word[::-1]))
    return result


def check_orientation_paths():
    l, m, g = 1-x-y, 1-x-z, 1-x
    f = 1-x-y-z
    u = 1-2*x-y-z+x*y+x*z
    a, b, d = u-x*z, u-x*y, u+y*z
    examples = (
        (7, u*l, '012001'), (7, u*m, '021002'),
        (11, a*d*l, '1002012001'), (11, a*d*m, None),
        (11, a*f*g*l, None), (11, a*f*g*m, '0210020120'),
        (11, b*d*l, None), (11, b*d*m, '2001021002'),
        (11, b*f*g*l, '0120010210'), (11, b*f*g*m, None),
    )
    for vertices, poly, word in examples:
        assert all_mirror_words(poly, vertices) == (set() if word is None else {min(word, word[::-1])})
    q = [1, 1] + [path((t,)*(n-1)) for n in range(2, 12)]
    assert expand(q[7] - (1-4*t+2*t*t)*(1-2*t)) == 0
    assert expand(q[11] - (1-4*t+t*t)*(1-2*t)*(1-t)*(1-3*t)) == 0
    bi = [q[i-1]*q[10-i] for i in range(1, 6)]
    assert expand((1-2*t)*(bi[0]+bi[1]-bi[2]-bi[3]+bi[4]) - q[11]) == 0


def check_flag():
    p, l = 1-x-z, 1-x-y
    s = 1-x-y-2*z+x*z+y*z
    for poly, word in ((s*p, '022102'), (s*l, '012201')):
        assert all_mirror_words(poly, 7) == {min(word, word[::-1])}
    assert expand(path((x, x*z, z)) - p) == 0


def check_exceptions():
    def runs(lengths):
        return path(tuple(weight for i, n in enumerate(lengths)
                          for weight in ((t*t,) if i else ())+(t,)*(n-1)))
    assert expand(runs((2,2)) - (1-2*t)) == 0
    for lengths, degree, top in (((2,5,2),4,-4), ((4,3,4),5,12)):
        p = Poly(runs(lengths), t)
        assert p.degree() == degree and p.LC() == top


if __name__ == '__main__':
    check_seven_columns()
    check_orientation_paths()
    check_flag()
    check_exceptions()
    print('ALL PASS')
