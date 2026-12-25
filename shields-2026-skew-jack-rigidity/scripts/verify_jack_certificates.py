"""Exact checks for Short lists and a prime interval for the half-angle test,
and Interactions at fixed component positions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def half_angles(eps):
    m = len(eps) + 1
    for r in range(3):
        total = sum(eps[:r])
        yield (Fraction(total, 2*r+1) - Fraction(total, 2*r+1-2*m)
               - sum(Fraction(e, 2*r+1-2*j) for j,e in enumerate(eps,1)))


def check_short_lists():
    for eps, integer in (((1,-1), 12), ((1,0,-1), 21)):
        t0,t1,_ = half_angles(eps)
        m = len(eps)+1
        assert m*m + 4*m/(2*(t0-t1)) == integer and isqrt(integer)**2 != integer
    for m,k in ((5,1), (7,1), (8,1), (6,2), (9,2)):
        prime = 2*m-2*k-1
        for tail in product((-1,0,1), repeat=(m-3)//2):
            head = (1,*tail)
            eps = head + ((0,) if m%2 == 0 else ()) + tuple(-e for e in reversed(head))
            assert len(eps) == m-1
            a = eps[1]
            scaled = [(prime*z).numerator*pow((prime*z).denominator,-1,prime) % prime
                      for z in half_angles(eps)]
            pred = (-1,1,0) if k==1 else (-a,-1,1+a)
            assert scaled == [x%prime for x in pred]
            assert (scaled[2]-scaled[1]+a*(scaled[0]-scaled[1])) % prime


def check_prime_intervals():
    intervals = []
    for p in (17,23,31,47,79,139):
        assert all(p%d for d in range(2,isqrt(p)+1))
        intervals.append(((p+3)//2, p-5))
    assert intervals == [(10,12), (13,18), (17,26), (25,42), (41,74), (71,134)]
    assert set(range(10,135)) == {m for lo,hi in intervals for m in range(lo,hi+1)}
    # The binomial upper-bound inequality already fails at n=128.
    assert 257**3 * 256**28 < 2**251 < 2**256


def differences(values):
    return Counter(b-a for a,b in combinations(values,2))


def check_placements():
    first, second = map(differences, ((0,4,8),(0,3,11)))
    assert first != second
    def singleton_jet(distances):
        return sum(n*Fraction(2,d*d-1) for d,n in distances.items())
    assert singleton_jet(first) == singleton_jet(second)
    a = (0,1,4,10,12,17)
    b = (0,1,8,11,13,17)
    want = Counter(range(1,14)) + Counter((16,17))
    assert differences(a) == differences(b) == want
    assert b != a and b != tuple(17-i for i in reversed(a))


if __name__ == '__main__':
    check_short_lists()
    check_prime_intervals()
    check_placements()
    print('ALL PASS')
