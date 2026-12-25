"""Exact witness checks in Regular coincidences and Jack turn multipliers."""
from itertools import combinations
from math import prod

from sympy import Poly, QQ, cancel, symbols

from verify_contact_corners import coefficient, partitions, t, transpose


def check_exceptional_hall():
    for outer, inner in (((2, 2), (0, 0)), ((2, 2, 1), (1, 0, 0))):
        shape = transpose((outer, inner))
        for content in partitions(4, 4):
            assert coefficient('P', *shape, content).evaluate(t, 1) == int(content == (2, 2))
            assert coefficient('Q', *shape, content).evaluate(t, 1) == 0
    expected = {(3, 1): 4, (2, 2): 8, (2, 1, 1): 16, (1, 1, 1, 1): 32}
    for outer, inner, schur22 in (((3, 1, 0), (0, 0, 0), 1), ((3, 2, 0), (1, 0, 0), 2)):
        shape = transpose((outer, inner))
        for content in partitions(4, 4):
            assert coefficient('Q', *shape, content).evaluate(t, -1) == expected.get(content, 0)
        assert coefficient('Q', *shape, (2, 2)).evaluate(t, 0) == schur22


def check_lag_witness():
    first = (0, 1, 4, 10, 12, 17)
    second = (0, 1, 8, 11, 13, 17)
    def profile(positions):
        return {2*(positions[j]-positions[i]): j-i
                for i, j in combinations(range(len(positions)), 2)}
    p, q = map(profile, (first, second))
    assert set(p) == set(q) == set(range(2, 28, 2)) | {32, 34}
    assert (p[8], q[8]) == (2, 1)


def check_ribbon_crossings():
    a, m = symbols('a m')
    def slope(cuts, area):
        return sum(QQ(1, area-c) - QQ(1, c) for c in cuts)
    def norm(d, n):
        return prod(1+(a-1)/((j*a+d)*((j+1)*a+d)) for j in range(n))
    rows = (4, 1, 7, 3)
    cuts = tuple(sum(rows[:d]) for d in range(1, 4))
    assert slope(cuts, sum(rows)) == QQ(-1, 110)
    multiplier = cancel(prod(norm(d, sum(rows[:d])-d) / norm(d, sum(rows[-d:])-d)
                             for d in range(1, len(rows))))
    numerator, denominator = multiplier.as_numer_denom()
    assert numerator.subs(a, 0) == 0 and numerator.diff(a).subs(a, 0) != 0
    assert denominator.subs(a, 0) != 0 and multiplier.diff(a).subs(a, 1) == QQ(-1, 110)
    polynomial = Poly(cancel((multiplier-1)/(a-1)).as_numer_denom()[0], a)
    printed = Poly.from_list([470400, 729544, 350730, 16435, -33153, -9131, -729], a)
    assert polynomial.monic() == printed.monic(), polynomial
    assert polynomial.count_roots(0, 1) == 1
    assert slope((14, 16, 21, 48), 56) == 0
    starts = (8*m, 35*m-1, 40*m-2, 42*m-3)
    ends = (14*m, 16*m-1, 21*m-2, 48*m-3)
    pole = 1-35*m
    assert pole+starts[1] == 0
    assert tuple((j*pole+d).expand() for j, d in enumerate(ends)) == (14*m, -19*m, -49*m, -57*m)
    assert tuple(((j+1)*pole+d-1).expand() for j, d in enumerate(starts)) == (-27*m, -35*m, -65*m, -98*m)


if __name__ == '__main__':
    check_exceptional_hall()
    check_lag_witness()
    check_ribbon_crossings()
    print('ALL PASS')
