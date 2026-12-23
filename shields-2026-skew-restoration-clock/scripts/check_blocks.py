r"""Paper section `sec:clock` (The two readings of the Jacobi--Trudi determinant).

Use exact SymPy matrices to check the northeast rank and bounded crossing
tests of lem:paired, including the uses in lem:cell-blocks and lem:private-return.
In `sec:windows` (Whole components and the two end windows), compare eq:borders
and the differentiated prefixes with direct solves for lem:windows,
lem:cell-blocks, lem:calibration and lem:free-action.
Check the Cramer step in lem:order-two on weak squares in `sec:shifts`.
"""

from itertools import combinations, combinations_with_replacement

from sympy import Matrix, S, Symbol, eye, factorial, symbols, zeros


def square(h, rows, cols):
    return Matrix(len(rows), len(cols),
                  lambda i, j: h[rows[i]-cols[j]] if rows[i] >= cols[j] else 0)


def check_blocks():
    size = 4
    seats = range(size)
    h = [S.One, *symbols('h1:4')]
    gauge = square([S.One / factorial(i) for i in seats], seats, seats)
    inverse_gauge = gauge.inv()
    exponential = dict(zip(h[1:], gauge[1:, 0]))
    blocks = []
    for rank in range(size+1):
        for rows in combinations(seats, rank):
            for cols in combinations(seats, rank):
                if any(i < j for i, j in zip(rows, cols)):
                    continue
                bare = zeros(size)
                if rank:
                    bare = eye(size)[:, list(cols)] * square(h, rows, cols).inv() * eye(size)[list(rows), :]
                normalized = inverse_gauge * bare * gauge
                numeric = normalized.subs(exponential)
                for i in seats:
                    ne = numeric[:i+1, i:]
                    assert ne.rank() - ne[:-1, :].rank() == int(i in cols)
                    assert ne.rank() - ne[:, 1:].rank() == int(i in rows)
                # Returns of the weak height delimit components independently
                # of inverse entries.  Only positive components cross a cut.
                balance = 0
                spans = []
                for i in seats:
                    if not balance:
                        start = i
                    balance += int(i in cols) - int(i in rows)
                    if not balance and start < i:
                        spans.append((start, i))
                blocks.append((spans, normalized))
    # The crossing argument needs the free highest letter.  The two domino
    # corners cancel at the exponential specialization, but not identically.
    dominoes = 1/h[2] + 1/(h[2]-h[1]**2)
    assert dominoes.subs(exponential) == 0
    witnessed = set()
    leading = {}
    for (first, a), (second, b) in combinations_with_replacement(blocks, 2):
        for cut in range(1, size):
            crossing = [(l, r) for l, r in first + second if l < cut <= r]
            for bound in (2, 3, size+1):
                short = [(l, r) for l, r in crossing if r-l < bound]
                if not short:
                    continue
                l, r = max(short, key=lambda interval: interval[1] - interval[0])
                if any(i <= l and r <= j and j-i >= bound for i, j in crossing):
                    continue  # The covering-component exclusion must be paid separately.
                corner = a[l, r] + b[l, r]
                letter = h[r-l]
                key = (corner, letter)
                if key not in leading:
                    numerator, denominator = (corner * letter).cancel().as_numer_denom()
                    num, den = numerator.as_poly(letter), denominator.as_poly(letter)
                    assert num.degree() == den.degree()
                    leading[key] = (num.LC() / den.LC()).cancel()
                count = crossing.count((l, r))
                assert leading[key] == count
                witnessed.add((bound, count))
    assert witnessed == {(d, n) for d in (2, 3, size+1) for n in (1, 2)}


def monic(h, rows, cols):
    return (-1)**(len(rows)-1) * square(h, rows, cols).det() / square(h, rows[:-1], cols[1:]).det()


def signal(h, rows, cols, depth):
    result = [S.One] + [S.Zero] * depth
    if rows:
        solve = -square(h, rows, cols).inv() * Matrix([h[i] for i in rows])
        for i, value in zip(cols, solve):
            if i <= depth:
                result[i] = value
    return result


def check_single_border():
    # A nontrivial eliminated inner at one occurrence: cancel the pole
    # before reducing.  Two occurrences alone do not test the sign.
    h = [S.One, *symbols('h1:6')]
    f = monic(h, [3, 4], [1, 2])
    parent = monic(h, [3, 4, 5], [0, 1, 2])
    left = monic(h, [3, 4], [0, 2])
    right = monic(h, [3, 5], [1, 2])
    root = {h[3]: h[3] - f}
    product = (left * right).subs(root).cancel()
    assert product != 0
    assert ((f * parent).cancel().subs(root) + product).cancel() == 0


def check_odd_column():
    # Positive coordinates.  Test the local implication, not existence of
    # a two-color pair.  The input need only have the required support and
    # u[1] = 0; no condition on its other selected coefficients is used.
    seats = range(1, 7)
    h = [S.One / factorial(i) for i in range(7)]
    heat = square(h, seats, seats)
    basis = eye(6)
    for cols, rows in [((1,), (1,)), ((1, 3), (3, 4)),
                       ((1,), (3,)), ((2, 3, 4), (4, 5, 6))]:
        i = next(k for k in cols if k % 2)
        y = next(k for k in rows if k >= i and
                 sum(c <= k for c in cols) == sum(r <= k for r in rows))
        j = y if y % 2 else y-1
        selected = square(h, rows, cols)
        L = (basis[:, [k-1 for k in cols]] * selected.inv()
             * basis[[k-1 for k in rows], :])
        u = [S.One] + [int(k in cols and k > 1) for k in seats]
        U = square(u, seats, seats)
        A = U.inv() * L * heat * U
        if j in cols:
            assert A[j-1, j-1] == 1
        else:
            replaced = tuple(j if k == i else k for k in cols)
            assert all(c <= r for c, r in zip(sorted(replaced), rows))
            ratio = square(h, rows, replaced).det() / selected.det()
            assert A[i-1, j-1] == ratio != 0


def check_border(span, gap, larger=False):
    # Two identical selected ribbons, with true caps and an internal link.
    # A nonselected row of larger span can precede the first selected block.
    starts = [gap, 2*gap]
    ends = [a+span for a in starts]
    top = 3*gap + span
    h = [S.One / factorial(i) for i in range(top+1)]
    inside = list(range(2, span, 3))
    h[span] -= monic(h, inside+[span], [0]+inside)
    assert monic(h, inside+[span], [0]+inside) == 0
    before = [(6, 1)] if larger else [(2, 2)]
    after = [(top-2, top-2)]
    proper = before + [(a+j, a+j) for a in starts for j in inside] + after
    rows = sorted([i for i, _ in proper] + ends + [top])
    cols = sorted([i for _, i in proper] + starts + [0])
    eliminated = square(h, sorted(i for i, _ in proper), sorted(i for _, i in proper))
    reduced = square(h, rows, cols).det() / eliminated.det()
    assert reduced != 0
    product = S.One
    nonconstant = False
    for a, b in zip([0]+starts, ends+[top]):
        k = b-a
        rr = [i-a for i in rows if a < i < b and i not in ends]
        cc = [i-a for i in cols if a < i < b and i not in starts]
        product *= monic(h, rr+[k], [0]+cc)
        left = [(i, j) for i, j in zip(rr, cc) if i < gap]
        right = [(k-j, k-i) for i, j in zip(rr, cc) if k-j < gap][::-1]
        u = signal(h, [i for i, _ in left], [j for _, j in left], span)
        v = signal(h, [i for i, _ in right], [j for _, j in right], span)
        x = Symbol('x')
        for j in range(span+1):
            assert k-j > span
            perturbed = h.copy()
            perturbed[k-j] += x
            gradient = monic(perturbed, rr+[k], [0]+cc).diff(x).subs(x, 0)
            assert gradient == sum(u[i]*v[j-i] for i in range(j+1))
            nonconstant |= j > 0 and gradient != 0
    assert reduced == product  # eq:borders has sign + for two selected copies.
    assert nonconstant


if __name__ == '__main__':
    check_blocks()
    check_single_border()
    check_odd_column()
    check_border(4, 6)
    check_border(7, 9)
    check_border(4, 9, larger=True)
    print('PASS: northeast ranks, bounded crossings, repeated-prime borders and prefix derivatives')
