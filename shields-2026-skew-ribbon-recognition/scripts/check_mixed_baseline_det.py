"""The mixed square baseline and its determinant (ph:mixed-baseline-det).

Paper sections `sec:comparison` (Finite comparisons on actual composition charts) and
`app:cofaces` (Cofaces, two-copy identities, and native residues); labels ph:mixed-flags,
ph:source-chart, ph:mixed-baseline-det, ph:finite-block, ph:mixed-finite, and ph:zero-matrix.

For every connected finer J with at most CELLS cells, every legal case (d) mark mu of J, and every
connected coarse diagram V of span M <= MAXSPAN, build the actual source E = V o_mu J by the
gluing composition and check:

* the finer lists split as X_J = X_W u B_- u (r + X_W) and
  Y_J = (Y_W u {s}) u C_- u (r + (Y_W \\ {t})), with X_W, Y_W u {s} in [0, v] and B_-, C_- in
  (v, r), where (s, t) are the middle phases and 0 <= t < s <= v;
* the rows of E are the native list: the union of jr + X_W (0 <= j <= M) and jr + B_-
  (0 <= j < M);
* the square baseline -- the fixed columns of E (those off the variable slots jr + s, jr + t,
  0 <= j <= M) together with every jr + s -- is the union of jr + ((Y_W \\ {t}) u {s})
  (0 <= j <= M) and jr + C_- (0 <= j < M);
* its Jacobi--Trudi determinant is +- Ahat^(M+1) C_priv^M at random integer letters, with
  Ahat = det JT(X_W, (Y_W \\ {t}) u {s}) and C_priv = det JT(B_-, C_-).

The baseline sweep checks the hypotheses and conclusion of `mixed_baseline_det`.
A separate symbolic mixed-chart calculation retains the coherent unit, checks outside
independence (not global constancy) of the order-zero contact row, and verifies the
first numerator and denominator clock-substitution corrections against the actual
returned denominator shift.  It also checks that the low alphabet and constant pivots
are unchanged.  The full finite-comparison hypotheses and their numerator-vanishing
consequence are not instantiated.
The neutral mixed-column bridge is checked separately on two exact flag configurations:
the assembled left row has only the returned-column residual, its normalization
identifies the fresh top letter, and setting that residual to zero recovers the
complete left coframe at low and high targets.  The unrestricted correction is retained.
"""

import os
import random
import sys
from fractions import Fraction

import sympy as sp

sys.path.insert(0, os.path.dirname(__file__))

from _gluing_common import compose, intersection_mark, legal  # noqa: E402
from check_two_copy_flags import betas, diagrams, phases  # noqa: E402

CELLS = 7
MAXSPAN = 4


def det(mat):
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    d = Fraction(1)
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k] != 0), None)
        if p is None:
            return Fraction(0)
        if p != k:
            a[k], a[p] = a[p], a[k]
            d = -d
        d *= a[k][k]
        for i in range(k + 1, n):
            f = a[i][k] / a[k][k]
            for j in range(k, n):
                a[i][j] -= f * a[k][j]
    return d


def jt(X, Y, h):
    return [[h(x - y) for y in Y] for x in X]


def check_mixed_order_zero():
    """Exact neutral/actual first-order comparison on one mixed flag configuration."""
    z = sp.Symbol('z')
    nu, p, g, clock, ret, outside_p, outside_g = sp.symbols(
        'nu p g clock ret outside_p outside_g')
    period, width, contact = 7, 3, 2
    rows, cols = [3, 2, 5], [2, 1, 4]
    assert contact in cols and period > width >= contact > 0
    assert all((b <= width) == (c <= width) for b, c in zip(rows, cols))
    P = {0: nu, 1: p, 4: outside_p}
    G = {0: sp.S.One, 1: g, contact: -clock, 4: outside_g}
    full_G = dict(G)
    full_G[period + contact] = -ret

    def quotient(denominator):
        result = []
        for n in range(period + max(rows) + 1):
            result.append(sp.expand(P.get(n, 0) - sum(
                value * result[n - j] for j, value in denominator.items()
                if 0 < j <= n)))
        return result

    neutral, actual = quotient(G), quotient(full_G)
    assert actual[:period] == neutral[:period]
    assert sp.expand(actual[period + contact] - neutral[period + contact]) == nu * ret

    def block(letters, order):
        return sp.Matrix([[letters[order * period + b - c]
                           if order * period + b - c >= 0 else 0 for c in cols]
                          for b in rows])

    D0, D1 = block(neutral, 0), block(neutral, 1)
    assert block(actual, 0) == D0
    inverse = D0.inv().applyfunc(sp.cancel)
    ell0 = inverse[cols.index(contact), :]
    assert ell0[2] == 0
    for coordinate in (outside_p, outside_g):
        assert all(sp.cancel(sp.diff(entry, coordinate)) == 0 for entry in ell0)
    clock_derivative = ell0.diff(clock)
    assert any(sp.cancel(entry) != 0 for entry in clock_derivative)
    euler0 = ell0.diff(nu) * nu + ell0.diff(p) * p + ell0.diff(outside_p) * outside_p
    assert all(sp.cancel(entry) == 0 for entry in euler0 + ell0)

    # Compute the first coefficient through the actual alphabet, not a frozen clock.
    neutral_first = -ell0 * D1 * inverse
    actual_first = -ell0 * block(actual, 1) * inverse
    correction = ret * clock_derivative
    assert all(sp.cancel(entry) == 0
               for entry in actual_first - neutral_first - correction)
    assert any(sp.cancel(entry) != 0 for entry in correction)
    assert any(sp.cancel(entry) != 0 for entry in actual_first - neutral_first)
    # Independently extract the same correction by shifting the normalized clock.
    for entry, expected in zip(ell0, correction):
        coefficient = sp.diff(entry.subs(clock, clock + ret * z), z).subs(z, 0)
        assert sp.cancel(coefficient - expected) == 0

    # A genuine outside denominator slot can retain an order-zero correction off the gate.
    outside_input, shift = 4, 1
    target = outside_input - shift
    assert outside_input in cols and width < outside_input < period + width

    def residual_column(letters, order):
        return sp.Matrix([letters[order * period + b - target]
                          if order * period + b - target >= 0 else 0 for b in rows])

    low_column = residual_column(neutral, 0)
    g_zero = -(ell0 * low_column)[0]
    g_neutral_first = -(neutral_first * low_column +
                        ell0 * residual_column(neutral, 1))[0]
    g_actual_first = -(actual_first * low_column +
                       ell0 * residual_column(actual, 1))[0]
    g_correction = ret * sp.diff(g_zero, clock)
    assert sp.cancel(g_actual_first - g_neutral_first - g_correction) == 0
    assert sp.cancel(g_correction) != 0
    for coordinate in (outside_p, outside_g):
        assert sp.cancel(sp.diff(g_zero, coordinate)) == 0
    print('mixed order zero: low pivots preserved; outside-independent contact row; '
          'numerator and denominator clock corrections retained; coherent degree -1')


def check_neutral_column_bridge():
    """Exact neutral coframe identity of ph:zero-matrix, including t > 0."""
    letters = sp.symbols('h0:12')

    def h(index):
        return letters[index] if index >= 0 else sp.S.Zero

    def matrix(rows, cols):
        return sp.Matrix([[h(x - y) for y in cols] for x in rows])

    def zero(expression):
        assert sp.cancel(expression) == 0

    targets = 0
    for t in (0, 1):
        r, v, s = 5, 3, 2
        mark_rows, mark_cols = [3, 2], [1, 0]
        rows = mark_rows
        cols = sorted([y for y in mark_cols if y != t] + [s], reverse=True)
        X = sorted(rows + [r + x for x in mark_rows], reverse=True)
        Y = sorted(mark_cols + [s] + [r + y for y in mark_cols if y != t], reverse=True)
        N = r + v
        assert all(X[i] > Y[i] for i in range(len(X)))
        assert all(X[i + 1] >= Y[i] for i in range(len(X) - 1))
        inverse = matrix(rows, cols).inv()
        ell0 = inverse.row(cols.index(s))
        ell1 = -ell0 * matrix([r + b for b in rows], cols) * inverse
        eta = ell0[rows.index(v)]
        left = sp.Matrix([[ell1[rows.index(x)] if x in rows
                           else ell0[rows.index(x - r)] for x in X]])
        positive = [y for y in Y if y != 0]
        proper_rows = [x for x in X if x != N]
        proper_inverse = matrix(proper_rows, positive).inv()
        coframe = sp.Matrix([[1] + list(-matrix([N], positive) * proper_inverse)])
        source = matrix(X, Y)
        kappa = source.cofactor(0, Y.index(0))
        whole = source.det()
        assert sp.expand(kappa) != 0
        zero((coframe * matrix(X, [0]))[0] - whole / kappa)
        returned = (left * matrix(X, [t]))[0]
        for y in Y:
            zero((left * matrix(X, [y]))[0] - (returned if y == t else 0))
        if t:
            correction_row = sp.Matrix([[0] + list(proper_inverse.row(positive.index(t)))])
            assert all(correction_row[X.index(x)] == 0 for x in X if x > v)
            gt = -(correction_row * matrix(X, [0]))[0]
        else:
            correction_row = sp.zeros(1, len(X))
            gt = sp.S.One
        zero(returned * gt - eta * whole / kappa)
        zero(sp.diff(returned, letters[N]) - eta / gt)
        assert sp.cancel(eta / gt) != 0
        for entry in left - eta * coframe - returned * correction_row:
            zero(entry)
        neutral_top = sp.cancel(letters[N] - whole / kappa)
        zero(returned.subs(letters[N], neutral_top))
        for d in range(1, r):
            column = matrix(X, [d])
            Q = (coframe * column)[0]
            Z = (correction_row * column)[0]
            response = (left * column)[0]
            zero(response - eta * Q - returned * Z)
            zero(sp.diff(Q, letters[N]))
            zero(response.subs(letters[N], neutral_top) - eta * Q)
            if d > v:
                assert Z == 0
            if d == v and t:
                assert sp.cancel(Z) != 0
                assert sp.cancel(response - eta * Q) != 0
            targets += 1
    print(f'neutral mixed-column bridge: {targets} exact target identities, t = 0 and t > 0')


def main():
    check_mixed_order_zero()
    check_neutral_column_bridge()
    rng = random.Random(1)
    coarse = [V for V in diagrams(MAXSPAN + 2)
              if max(j - i for i, j in V) - min(j - i for i, j in V) + 1 <= MAXSPAN]
    coarse = [V for V in coarse] + [frozenset({(0, 0)})]
    checked = 0
    for J in diagrams(CELLS):
        for cell in J:
            try:
                mu = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mu.case != 'd' or not legal(mu):
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            assert 0 <= t < s <= v, (sorted(J), s, t)
            XJ, YJ = betas(J)
            XW = [x for x in XJ if x <= v]
            Bm = [x for x in XJ if v < x < r]
            low = [y for y in YJ if y <= v]
            Cm = [y for y in YJ if v < y < r]
            assert s in low and t in low
            YW = [y for y in low if y != s]
            assert sorted(XJ) == sorted(XW + Bm + [r + x for x in XW])
            assert sorted(YJ) == sorted(low + Cm + [r + y for y in YW if y != t])
            Yhat = sorted([y for y in YW if y != t] + [s], reverse=True)
            assert len(XW) == len(Yhat) and len(Bm) == len(Cm)
            for V in coarse:
                M = max(j - i for i, j in V) - min(j - i for i, j in V) + 1
                E = compose(V, mu)
                XE, YE = betas(E)
                rows = sorted([j * r + x for j in range(M + 1) for x in XW]
                              + [j * r + b for j in range(M) for b in Bm], reverse=True)
                assert XE == rows, (sorted(J), sorted(V))
                slots = {j * r + s for j in range(M + 1)} | {j * r + t for j in range(M + 1)}
                base = sorted([y for y in YE if y not in slots]
                              + [j * r + s for j in range(M + 1)], reverse=True)
                pred = sorted([j * r + y for j in range(M + 1) for y in Yhat]
                              + [j * r + c for j in range(M) for c in Cm], reverse=True)
                assert base == pred, (sorted(J), sorted(V), base, pred)
                for _ in range(2):
                    vals = {k: rng.randint(-5, 5) for k in range(1, max(XE) + 2)}

                    def h(m):
                        return 0 if m < 0 else (1 if m == 0 else vals[m])

                    d = det(jt(XE, base, h))
                    a = det(jt(XW, Yhat, h))
                    c = det(jt(Bm, Cm, h))
                    assert d == a ** (M + 1) * c ** M, \
                        (sorted(J), sorted(V), d, a, c)
                checked += 1
    print(f'mixed (finer, coarse) pairs checked: {checked}')
    assert checked > 0
    print('ALL PASS')


if __name__ == '__main__':
    main()
