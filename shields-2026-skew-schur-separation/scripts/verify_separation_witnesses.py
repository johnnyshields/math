"""Proof for a turned weak interval (`app:weak-interval-turn`) and
Numerical tests fixed before the pair (`sec:alphabets`).

Build the determinants directly, independently of the border expansion.
"""
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, prod


def det_terms(word):
    starts = [i for i,d in enumerate(word) if d & 2]
    ends = [i for i,d in enumerate(word) if not d & 1]
    n = len(starts)
    assert len(ends) == n

    @cache
    def part(mask):
        if mask == 0:
            return {(): 1}
        x = ends[n-mask.bit_count()]
        result = Counter()
        for i, y in enumerate(starts):
            bit = 1 << i
            if not mask & bit or x < y:
                continue
            sign = -1 if (mask & (bit-1)).bit_count() % 2 else 1
            for labels, coefficient in part(mask ^ bit).items():
                index = tuple(sorted((x-y, *labels))) if x > y else labels
                result[index] += sign * coefficient
        return {k:v for k,v in result.items() if v}

    return Counter(part((1<<n)-1))


def turn(w):
    return tuple((3,1,2,0)[d] for d in reversed(w))


def translate_labels(w):
    return tuple((0,2,1,3)[d] for d in w)


def difference(f,g):
    result = det_terms(f)
    result.subtract(det_terms(g))
    return {labels: c for labels,c in result.items() if c}


def check_first_layer():
    p,q,m = (tuple(map(int,s)) for s in ('3113100','3312010','301130121'))
    f = p[:-1] + m + turn(q)[1:]
    g = p[:-1] + turn(m) + turn(q)[1:]
    terms = difference(f,g)
    def cost(labels):
        return sum(i*i for i in labels)
    assert min(map(cost,terms)) == 145
    assert {k:v for k,v in terms.items() if cost(k) == 145} == {
        (1,1,3,3,5,6,8):1, (2,3,3,5,7,7):1,
        (1,3,5,5,6,7):-1, (1,2,3,3,3,7,8):-1,
    }
    dual = difference(translate_labels(f),translate_labels(g))
    witness = (1,)*3+(2,)*9+(3,)*2
    assert dual[witness] == -1 and cost(witness) == min(map(cost,dual))
    conjugate = tuple(sum(j>=i for j in witness) for i in range(1,4))
    assert conjugate == (14,11,2) and conjugate[0]+conjugate[1] == 25


def check_all_ones():
    shapes = (((9,3,3,3,2),(2,2,1,0,0)), ((9,3,3,2,2),(2,1,1,0,0)))
    def h(j,a):
        return 1 if a==0 else comb(j+a-1,a) if j>0 and a>0 else 0
    perms = [(p,(-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:]))
             for p in permutations(range(5))]
    for outer,inner in shapes:
        for j in range(16):
            matrix = [[h(j,r-c-i+k) for k,c in enumerate(inner)] for i,r in enumerate(outer)]
            count = sum(sign*prod(matrix[i][k] for i,k in enumerate(p)) for p,sign in perms)
            numerator = j**3*(17*j**3+18*j**2-107*j-168)*prod(j-i for i in range(1,4))*prod(j+i for i in range(1,7))
            assert count*26956800 == numerator


if __name__ == '__main__':
    check_first_layer()
    check_all_ones()
    print('ALL PASS')
