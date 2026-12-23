r"""Paper section `sec:intro` (Introduction).

Check thm:pitch, thm:fiber and thm:prime on ribbon classes, lem:register on
horizontal empty-overlap domino charts in sec:domino, and the generating
case of eq:generate in sec:shifts.  Use integer coarsening counts for Schur
classes and exact SymPy inverses for the neutral projections at t = 0.
Test the word condition of cor:two-slot-criterion in sec:fiber on every
ribbon in these classes having a mate outside its rotation orbit.
"""

from collections import Counter, defaultdict
from itertools import combinations, pairwise, product

from sympy import Matrix, S, divisors, factorial, factorint, eye, isprime


def subsets(indices):
    for size in range(len(indices) + 1):
        yield from combinations(indices, size)


def schur(span, cuts):
    # Signed coefficients in the complete homogeneous basis.
    coefficients = Counter()
    for retained in subsets(cuts):
        parts = tuple(sorted(b - a for a, b in pairwise((0, *retained, span))))
        coefficients[parts] += (-1) ** (len(cuts) - len(retained))
    return frozenset(coefficients.items())


def pitches(span, cuts):
    # At interior seats both words equal the cut bit.  The caps differ.
    result = set()
    for p in range(2, span // 2 + 1):
        varying = 0
        for caps in ((1, 0), (0, 1)):
            word = [caps[0], *(int(i in cuts) for i in range(1, span)), caps[1]]
            varying += sum(len(set(word[r::p])) > 1 for r in range(p))
        if varying == 2:
            result.add(p)
    return result


def check_fiber(span, p, family):
    """An empty overlap places inner cuts in every block and outer cuts at joins."""
    source = family[0]
    inner = tuple(i for i in source if i < p)
    outer = tuple(i // p for i in source if i % p == 0)
    size = span // p
    outer_function = schur(size, outer)
    inners = {inner, tuple(p-i for i in reversed(inner))}
    expected = {
        tuple(i for i in range(1, span)
              if (i % p in block if i % p else i // p in joins))
        for joins in subsets(range(1, size)) if schur(size, joins) == outer_function
        for block in inners
    }
    assert expected == set(family), (span, p, source)


def check_classes():
    nonrotation = False
    for span in range(4, 11):
        classes = defaultdict(list)
        for cuts in subsets(range(1, span)):
            classes[schur(span, cuts)].append(cuts)
        for family in classes.values():
            spectrum = pitches(span, family[0])
            assert all(pitches(span, cuts) == spectrum for cuts in family)
            empty = sorted(p for p in spectrum if span % p == 0)
            for p in empty:
                if p == empty[0] or isprime(p):
                    check_fiber(span, p, family)
            for cuts in family:
                turn = tuple(span-i for i in reversed(cuts))
                if any(mate not in (cuts, turn) for mate in family):
                    nonrotation = True
                    assert spectrum, (span, cuts, family)
    assert nonrotation
    # An empty-mark pitch-three presentation outside the minimum hypothesis.
    assert 3 in pitches(12, ()) and 2 in pitches(12, ())
    assert schur(12, ()) == frozenset({((12,), 1)})


def neutral(p, inner, north):
    # At exp(z), the actual initial cut determines the signal.  The neutral
    # square additionally selects phase zero precisely at a north join.
    def mul(series):
        return Matrix(p, p, lambda i, j: series[i-j] if i >= j else 0)

    heat = mul([S.One / factorial(i) for i in range(p)])
    unit = eye(p)

    def inverse(seats):
        if not seats:
            return Matrix.zeros(p)
        insert = unit[:, list(seats)]
        return insert * (insert.T * heat * insert).inv() * insert.T

    u = unit[:, 0] - inverse(inner) * heat[:, 0]
    v = heat * u
    projection = mul(u).inv() * inverse(((0,) if north else ()) + inner) * mul(v)
    return projection.upper_triangular()


def check_dominoes():
    for p in range(2, 7):
        families = defaultdict(list)
        for inner, north in product(subsets(range(1, p)), (False, True)):
            cuts = (*inner, *((p,) if north else ()), *(p+i for i in inner))
            families[schur(2*p, cuts)].append((inner, north))
        for family in families.values():
            for (left, a), (right, b) in combinations(family, 2):
                reverse = tuple(p-i for i in reversed(right))
                upper = neutral(p, left, a)
                # eq:transform is invertible on each zero-padded diagonal.
                empty = upper == neutral(p, right, b) or upper == neutral(p, reverse, b)
                assert empty == (left in (right, reverse))
    assert neutral(4, (1,), False) != neutral(4, (2,), False)
    assert neutral(4, (1,), False) != neutral(4, (1,), True)


def check_lifts():
    for p in range(4, 65):
        if p != 8 and sum(factorint(p).values()) != 2:
            continue
        # Two east-joined copies of (p-1,1).  No smaller empty pitch can
        # improve their score, and any positive width is already worse.
        spectrum = pitches(2*p, (1, p+1))
        assert p in spectrum and not any(d < p and 2*p % d == 0 for d in spectrum)
        for q in divisors(p):
            if 2 < q < p:
                assert isprime(p // q)
                for x in range(q, p, q):
                    assert {j*x % p for j in range(p // q)} == set(range(0, p, q))
    # A source minimum beyond the prime, semiprime and pitch-eight cases.
    # Turn only the inner of the three-block ribbon with a cut at the first join.
    source = (1, 12, 13, 25)
    mate = (11, 12, 23, 35)
    assert min(pitches(36, source), key=lambda p: (36 % p, p)) == 12
    assert mate not in (source, tuple(36-i for i in reversed(source)))
    assert schur(36, source) == schur(36, mate)
    # Divisibility alone does not suffice at pitch twelve.  This is a group
    # calculation, not a claim that a particular diagram realizes the shift.
    assert {j*6 % 12 for j in range(4)} < set(range(0, 12, 3))


if __name__ == '__main__':
    check_classes()
    check_dominoes()
    check_lifts()
    print('PASS: ribbon pitch sets, nonminimal prime chart, domino registration, lift cycles')
