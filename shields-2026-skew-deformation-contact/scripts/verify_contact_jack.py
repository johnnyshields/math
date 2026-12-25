r"""Paper sections `sec:corners` and `app:nine`.

Check `prop:jack-corner-ratio` and the classification data for
`thm:jack-corners` using exact Jack strip weights and ribbon geometry.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from sympy import Poly, QQ, Rational, cancel, oo
from sympy.polys.fields import field

from verify_contact_corners import boundaries, strips, transpose, turn

K, a = field('a', QQ)


def jack_hook(col, j, i):
    leg = col[j] - i - 1
    arm = sum(h > i for h in col[j + 1:])
    return (arm*a + leg + 1) / ((arm+1)*a + leg)


@cache
def jack_weight(old, cols, new):
    w = K.one
    for i in {old[j] for j in cols}:
        for j, h in enumerate(old):
            if j not in cols and h > i:
                w *= jack_hook(old, j, i) / jack_hook(new, j, i)
    return w


@cache
def coefficient(outer, state, content):
    if not content:
        return K.one if outer == state else K.zero
    return sum((jack_weight(state, cols, nxt) * coefficient(outer, nxt, content[1:])
                for cols, nxt in strips(outer, state, content[0])), K.zero)


def g(z):
    return (z + 1 - a) * (z + a) / (z * (z + 1))


def formula(word):
    j, k = (i for i, h in enumerate(word) if h == 2)
    z = a * (k - j) + sum(h - 1 for h in word[j + 1:k])
    return 2 - 2*a*(a - 1)/(z*(z + 2)), (g(z), g(z + 1))


def check_postponed_words(words):
    for word in words:
        outer, inner = boundaries(word)
        top = tuple(x + 1 for x in inner)
        (j, k) = (i for i, h in enumerate(word) if h == 2)
        d = word.index(3)
        ids = (d, j, k)
        def path(cols):
            step = tuple(h + (i in cols) for i, h in enumerate(top))
            last = tuple(i for i, (u, v) in enumerate(zip(step, outer)) if u != v)
            return jack_weight(top, cols, step) * jack_weight(step, last, outer)
        lead = path(ids)
        pred, terms = formula(word)
        assert tuple(path((d, i))/lead for i in (k, j)) == terms
        assert coefficient(outer, inner, (5,2,2)) / coefficient(outer, inner, (5,3,1)) == pred
        j, k = (i for i, h in enumerate(word) if h == 1)
        z = a*(k-j) + sum(h - 1 for h in word[j+1:k]) - 1
        terms441 = g(z+1) if k == j+1 else g(z) + g(z+1)
        assert coefficient(outer, inner, (4,4,1)) / coefficient(outer, inner, (5,3,1)) == terms441, word


def column_word(shape):
    return tuple(x-y for x,y in zip(*shape))


def coarsening_terms(word):
    cuts = tuple(sum(word[:i]) for i in range(1, len(word)))
    counts = Counter()
    for n in range(len(cuts)+1):
        for selected in combinations(cuts, n):
            positions = (0, *selected, sum(word))
            monomial = tuple(sorted(b-a for a,b in zip(positions, positions[1:])))
            counts[monomial] += (-1)**(len(cuts)-n)
    return +counts, -counts


def row_id(word):
    return ''.join(map(str, word))


def named_pair():
    w1, w2 = (2,3,1,2,1), (2,1,2,3,1)
    diff = formula(w1)[0] - formula(w2)[0]
    assert diff == (a-1)*(a+2)*(5*a+4)/(2*(a+1)*(3*a+2)*(3*a+4))
    x = a.as_expr()
    assert diff.as_expr().diff(x).subs(x, 1) == QQ(27, 140)


def check_classes(words):
    values = {'A': 6/(a+2), 'B': (3*a*a+13*a+8)/(2*(a+1)*(a+2)),
              'C': (3*a+5)/(2*(a+1)), 'D': 2*(8*a*a+19*a+8)/((3*a+2)*(3*a+4))}
    type_of = {v:k for k,v in values.items()}
    expected = {
        '32211':('32211','AA',(1,1)),
        '32121':('23211','BC',(1,2)),
        '31221':('22311','AA',(1,2)),
        '23211':('32121','CB',(2,1)),
        '23121':('23121','DD',(2,2)),
        '22311':('31221','AA',(2,1)),
        '22131':('21321','DA',(2,2)),
        '21321':('22131','AD',(2,2)),
        '21231':('21231','CC',(2,2)),
    }
    found = {}
    curves = {}
    x = a.as_expr()
    for word in words:
        shape = boundaries(word)
        dual = transpose(shape)
        trans = column_word(dual)
        if sorted(trans) != sorted(word):
            continue
        rep = max(word, word[::-1])
        trep = max(trans, trans[::-1])
        types = type_of[formula(trans)[0]] + type_of[formula(word)[0]]
        lead = coefficient(*dual, (5,3,1))
        eta = coefficient(*dual, (4,4,1)) / lead
        dual_eta = coefficient(*shape, (4,4,1)) / coefficient(*shape, (5,3,1))
        found[row_id(rep)] = (row_id(trep), types, tuple(z.as_expr().subs(x, 1) for z in (eta, dual_eta)))
        curves[row_id(rep)] = eta
        other = coefficient(*turn(dual), (5,3,1))
        difference = (other/lead - 1).numer.as_expr()
        p = Poly(difference, x)
        assert not p.is_zero and p.eval(1) == 0 and p.diff().eval(1) != 0, word
        while p.eval(0) == 0:
            p = p.exquo(Poly(x, x))
        assert p.count_roots(0, oo) == 1, (word, p)
    assert found == expected, {r: (found.get(r), expected.get(r)) for r in found.keys() | expected.keys() if found.get(r) != expected.get(r)}
    schur = {row: coarsening_terms(tuple(map(int, row))) for row in found}
    for left, right in (('32121','31221'), ('23211','22311')):
        assert sorted(schur[row][1][(1,1,3,4)] for row in (left, right)) == [0, 1]
    assert [schur[r][1][(3,6)] for r in ('23121','22131','21321','21231')] == [1, 0, 2, 1]
    assert schur['23121'] == schur['21231']
    resonant = {Rational(0), *(Rational(-v, u) for u in range(1,9) for v in range(1,10-u))}
    both_A = set()
    for i, j in combinations(found, 2):
        l, r = found[i], found[j]
        first, second = (values[x] - values[y] for x, y in zip(l[1], r[1]))
        tests = [first.as_expr(), second.as_expr().subs(x, 1 / x)]
        if not first and not second:
            assert l[1] == r[1] == 'AA'
            both_A.add(frozenset((i, j)))
            tests = [(curves[i]-curves[j]).as_expr(), (curves[l[0]]-curves[r[0]]).as_expr().subs(x, 1/x)]
        polynomials = [Poly(cancel(y).as_numer_denom()[0], x) for y in tests]
        hyp = polynomials[0].gcd(polynomials[1])
        assert not hyp.is_zero, (i,j)
        assert set(hyp.all_roots()) <= resonant | {Rational(1)}, (i,j,hyp)
    assert len(both_A) == 3
    diff = curves['32211'] - curves['22311']
    assert diff == -8*a*(2*a+1)/((3*a+1)*(3*a+3))
    assert curves['32211'] == curves['31221']
    assert [curves[r].as_expr().subs(x, 1) for r in ('32211', '23121', '21231')] == [1, 2, 2]


if __name__ == '__main__':
    words = sorted(set(permutations((3,2,2,1,1))))
    assert len(words) == 30
    check_postponed_words(words)
    named_pair()
    check_classes(words)
    print('PASS: 60 strip quotients, exact named difference, 441 and 522 signatures, and turn factors')
    print('ALL PASS')
