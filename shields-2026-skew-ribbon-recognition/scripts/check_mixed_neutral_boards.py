"""Which Jacobi--Trudi boards vanish at the neutral top letter (ph:zero-matrix)?

Paper section `app:cofaces`, label ph:zero-matrix.  The neutral fine chart replaces the top
letter h_N of the coherent point by h_N* = h_N - det JT(X_J,Y_J)/kappa_J (the value making
s_J = 0, equivalently R_1 = 0).  `lambda_point_mixed_base` assumes every board with
zeta <= xi has nonzero determinant (hdetK); this script enumerates all strictly decreasing
boards of size <= MAXK over the letters 0..N at a random rational point and reports which
vanish at h_N*, on the two flag configurations of check_mixed_baseline_det.py.
"""

import itertools
import random
from fractions import Fraction

import sympy as sp

MAXK = 4


def run(t, rng):
    letters = sp.symbols('h0:12')
    r, v, s = 5, 3, 2
    N = r + v
    mark_rows, mark_cols = [3, 2], [1, 0]
    X = sorted(mark_rows + [r + x for x in mark_rows], reverse=True)
    Y = sorted(mark_cols + [s] + [r + y for y in mark_cols if y != t], reverse=True)

    def h(i):
        return letters[i] if i >= 0 else sp.S.Zero

    def mat(rows, cols):
        return sp.Matrix([[h(x - y) for y in cols] for x in rows])

    source = mat(X, Y)
    kappa = source.cofactor(0, Y.index(0))
    star = letters[N] - source.det() / kappa
    point = {letters[i]: sp.Rational(rng.randint(2, 40), rng.randint(1, 9)) for i in range(N)}
    for i in range(N + 1, 12):
        point[letters[i]] = sp.Rational(rng.randint(2, 40), rng.randint(1, 9))
    point[letters[N]] = sp.nsimplify(star.subs(point))
    assert point[letters[N]] != letters[N]
    vanishing, total = [], 0
    rng_vals = range(0, N + 1)
    for k in range(1, MAXK + 1):
        for xi in itertools.combinations(sorted(rng_vals, reverse=True), k):
            for ze in itertools.combinations(sorted(rng_vals, reverse=True), k):
                if not all(ze[i] <= xi[i] for i in range(k)):
                    continue
                total += 1
                d = mat(list(xi), list(ze)).subs(point).det()
                if d == 0:
                    vanishing.append((xi, ze))
    gen = mat(X, Y).subs({**point, letters[N]: letters[N]})
    assert sp.expand(source.det().subs(point | {letters[N]: point[letters[N]]})) == 0
    print(f't={t}: X_J={X} Y_J={Y} N={N}; boards tested {total}; vanishing at h_N*: '
          f'{len(vanishing)}')
    for b in vanishing:
        print('   xi=%s zeta=%s' % b)
    return vanishing, (tuple(X), tuple(Y))




def consumed_and_second():
    """The boards `fixed_solution_gen` feeds `hdetK` (rows X_J u (r+B_-), columns
    {r+s} u (Y_J \\ n) u (r+C_-), for n = t and n = 0), and the second vanishing board."""
    letters = sp.symbols('h0:12')
    r, v, s = 5, 3, 2
    N = r + v

    def h(i):
        return letters[i] if i >= 0 else sp.S.Zero

    def mat(rows, cols):
        return sp.Matrix([[h(x - y) for y in cols] for x in rows])

    rng = random.Random(5)
    for t, second in ((0, ((8, 7, 6, 2), (6, 5, 1, 0))), (1, ((8, 7, 6, 3), (6, 5, 1, 0)))):
        X = [8, 7, 3, 2]
        Y = sorted([1, 0, 2] + [r + y for y in (1, 0) if y != t], reverse=True)
        det1 = sp.expand(mat(X, Y).det())
        a, b = sp.Poly(det1, letters[N]).all_coeffs()
        assert sp.Poly(det1, letters[N]).degree() == 1
        star = -b / a
        # the second board is a consequence of the first: it vanishes identically at h_N*
        det2 = sp.Poly(sp.expand(mat(*map(list, second)).det()), letters[N])
        val = sp.cancel(sum(c * star ** (det2.degree() - i)
                            for i, c in enumerate(det2.all_coeffs())))
        print(f't={t}: second board degree in h_N = {det2.degree()}, '
              f'vanishes identically at h_N*: {val == 0}')
        for n in {t, 0}:
            cols = sorted({r + s} | (set(Y) - {n}), reverse=True)
            d = sp.expand(mat(X, cols).det())
            pt = {letters[i]: sp.Rational(rng.randint(2, 40), rng.randint(1, 9))
                  for i in range(12) if i != N}
            pt[letters[N]] = star.subs(pt)
            print(f'   consumed board n={n}: xi={X} zeta={cols}; '
                  f'value at h_N* = {d.subs(pt)}')
            assert d.subs(pt) != 0


if __name__ == '__main__':
    rng = random.Random(3)
    for t in (0, 1):
        run(t, rng)
    consumed_and_second()
