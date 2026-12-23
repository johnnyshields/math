"""The head of the children of the active two-copy equation on Z = Row_2 o_mu J, case (d).

Paper section `sec:children`, ph:two-copy-equation, ph:mixed-native, ph:private-two.

For every legal case (d) mark of a connected J with at most CELLS cells, every 0 < w < r with
w != v (delta = v - w), and every pair (j, k) in the private range v < j, k, j - delta, k - delta < r
with j, k columns of J and j + k = r + s + t + delta, both orientations (b = j - delta, column r + k)
and (b = k - delta, column r + j) are tested.  With N = 2r + v, a = N - b and the column c = r + k
of Z, a head H is *admissible* when

* v < H < N, c <= H, a <= H, and L = N - H <= b;
* X_S = X_Z cap (0, H], Y_S = (Y_Z cap [0, H]) minus {c} and
  X_T = (X_Z cap [L, N]) - L, Y_T = ((Y_Z cap [L, N)) cup {b}) - L are the two closed words of
  connected profiles (all heights positive before the end, zero at the end);
* s_S = s_T, tested by exact Jacobi-Trudi determinants at random rational letters.

Asserted: h_Z(2r-1) = 1, every admissible connected head has H < 2r,
and a translate of Z is contained in V o_mu J for every tested noncolumn
outer, using a lowest horizontal domino.  Exact finite inverse/convolution
checks cover the wrapped native gate, its mark-only intercept (including
beta = 0), and the absence of an additional carry.
"""

import os
import random
import sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, os.path.dirname(__file__))

from _gluing_common import compose, intersection_mark, legal, normalize, ribbon_ranks, shift  # noqa: E402
from check_gamma_gt import solve  # noqa: E402
from check_two_copy_flags import betas, diagrams, phases  # noqa: E402

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
V_CELLS = 5
ROW2 = frozenset({(0, 0), (0, 1)})


def det(A):
    n = len(A)
    if n == 0:
        return Fraction(1)
    M = [row[:] for row in A]
    d = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return d


def closed(X, Y):
    """The closed words of a profile with beta sets X, Y: heights positive before N, zero at N."""
    X, Y = set(X), set(Y)
    if not X or not Y or 0 not in Y or 0 in X:
        return False
    N = max(X)
    if max(Y) >= N:
        return False
    h = 0
    for i in range(N + 1):
        h += (i in Y) - (i in X)
        if (i < N and h <= 0) or (i == N and h != 0):
            return False
    return True


def schur_value(X, Y, hh):
    xi = sorted(X, reverse=True)[1:]
    ze = sorted(Y, reverse=True)[:-1]
    if len(xi) != len(ze):
        return None
    return det([[hh(a - b) for b in ze] for a in xi])


def admissible_heads(r, v, XZ, YZ, b, c, hs):
    N = 2 * r + v
    a = N - b
    out = []
    for H in range(v + 1, N):
        L = N - H
        if c > H or a > H or L > b or H not in XZ:
            continue
        XS = {x for x in XZ if 0 < x <= H}
        YS = {y for y in YZ if 0 <= y <= H} - {c}
        XT = {x - L for x in XZ if L <= x <= N}
        YT = {y - L for y in YZ if L <= y < N} | {b - L}
        if not (closed(XS, YS) and closed(XT, YT)):
            continue
        if all(schur_value(XS, YS, hh) == schur_value(XT, YT, hh) for hh in hs):
            out.append(H)
    return out


def letters(rnd, size):
    h = {m: Fraction(rnd.randint(1, 30), rnd.randint(1, 7)) for m in range(1, size)}
    h[0] = Fraction(1)
    return lambda m, h=h: h[m] if m >= 0 else Fraction(0)


def check_wrapped_gate(mutation=None):
    """Finite inverse/convolution checks of the native wrapped column.

    Negative raw letters vanish; this, rather than phase congruence alone,
    determines the carry.  The triangular constant block has a mark-only
    first row and a zero private part in its distinguished inverse row.
    """
    witnessed_intercept = False
    for r in range(3, 8):
        for beta in range(r):
            d = r + beta
            hs = {n: sp.Rational(n * n + 3, n + 2) for n in range(5 * r)}
            hs[0] = sp.Integer(1)
            def h(n):
                return hs[n] if n >= 0 else sp.Integer(0)
            rows = (1, r - 1)
            # A concrete mixed constant-block pattern, with its private row
            # below the mark block; higher coefficients move the inverse.
            D = [sp.Matrix([[2, 0], [3, 5]])]
            D += [sp.Matrix([[h(n*r+1), h(n*r-1)],
                             [h(n*r+r-1), h(n*r)]]) for n in range(1, 4)]
            inv = [D[0].inv()]
            for n in range(1, 4):
                inv.append(-inv[0] * sum((D[k] * inv[n-k]
                                         for k in range(1, n+1)), sp.zeros(2)))
            for n in range(4):
                assert sum((D[k] * inv[n-k] for k in range(n+1)),
                           sp.zeros(2)) == (sp.eye(2) if n == 0 else sp.zeros(2))
            ell = [A[0, :] for A in inv]
            assert ell[0][1] == 0
            native = [sp.Matrix([h(n*r+b-beta) for b in rows]) for n in range(4)]
            wrapped = [sp.Matrix([h(n*r+b-d) for b in rows]) for n in range(4)]
            for b in range(1, r):
                for n in range(4):
                    assert h(n*r+b-d) == (h((n-1)*r+b-beta) if n else 0)
            theta = [sum((ell[k] * native[n-k])[0] for k in range(n+1))
                     for n in range(4)]
            response = [-sum((ell[k] * wrapped[n-k])[0] for k in range(n+1))
                        for n in range(4)]
            assert response[0] == 0
            for n in range(1, 4):
                index = n - 1 - int(mutation == 'carry-plus-one')
                assert response[n] == (-theta[index] if index >= 0 else 0)
            # F_{1,G_g} is -Theta_beta(0), not a forced zero intercept.
            assert response[1] == -ell[0][0] * h(rows[0]-beta)
            witnessed_intercept |= beta == 0 and response[1] != 0
            for M in range(3, 7):
                g = 1
                Q = M*r - d + g
                carry = int(mutation == 'carry-plus-one')
                assert Q + beta == (M-1)*r + g + carry
    assert witnessed_intercept


def check_gate_mutations():
    try:
        check_wrapped_gate('carry-plus-one')
    except AssertionError:
        return
    raise AssertionError('undetected extra wrapped carry')


def check_native_constant(mk, X, Y, s, t):
    """Construct the actual square mixed block at order zero."""
    r, v = mk.period, mk.width
    rows = [b for b in X if b < r]
    columns = [c for c in Y if c < r and c != t]
    assert len(rows) == len(columns) and len(set(columns)) == len(columns)
    h = lambda n: sp.Rational(n*n + 3, n + 2) if n > 0 else sp.Integer(n == 0)
    D0 = sp.Matrix([[h(b-c) for c in columns] for b in rows])
    ell0 = D0.inv()[columns.index(s), :]
    assert all(ell0[i] == 0 for i, b in enumerate(rows) if b > v)
    mark_rows = [b for b in rows if b <= v]
    mark_columns = [c for c in columns if c <= v]
    mark = sp.Matrix([[h(b-c) for c in mark_columns] for b in mark_rows])
    mark_ell = mark.inv()[mark_columns.index(s), :]
    for beta in range(r):
        actual = (ell0 * sp.Matrix([h(b-beta) for b in rows]))[0]
        neutral = (mark_ell * sp.Matrix([h(b-beta) for b in mark_rows]))[0]
        assert actual == neutral, (r, v, beta)


def check_area():
    vs = [V for V in diagrams(V_CELLS)
          if max(j - i for i, j in V) - min(j - i for i, j in V) + 1 >= 3
          and any((i, j + 1) in V for i, j in V)]
    tested = 0
    seen = set()
    for J in diagrams(CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'd' or not legal(mk):
                continue
            key = (tuple(sorted(J)), tuple(sorted(mk.displacement)) if hasattr(mk.displacement, '__iter__') else mk.displacement)
            if key in seen:
                continue
            seen.add(key)
            Z = compose(ROW2, mk)
            z = len(Z)
            for V in vs:
                # Choose the lowest row containing a horizontal domino.
                # Its leftmost domino lies in the outer southeast ribbon.
                V = normalize(V)
                row = max(i for i, j in V if (i, j + 1) in V)
                col = min(j for i, j in V if i == row and (i, j + 1) in V)
                ranks = ribbon_ranks(V, 'd')
                assert ranks[row, col] == ranks[row, col + 1]
                E = compose(V, mk)
                anchor = next(iter(Z))
                assert any(shift(Z, (p[0]-anchor[0], p[1]-anchor[1])) <= E
                           for p in E), ('missing horizontal two-copy inclusion', J, V)
                e = len(E)
                assert z < e, ('|Z| >= |E|', sorted(J), sorted(V), z, e)
                tested += 1
    return tested


def main():
    check_wrapped_gate()
    check_gate_mutations()
    rnd = random.Random(5)
    seen = set()
    tally = {'cases': 0, 'with head': 0, 'no head': 0}
    heads = {}
    for J in diagrams(CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'd' or not legal(mk) or mk.width == 0:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(J)
            key = (r, v, tuple(X), tuple(Y))
            if key in seen:
                continue
            seen.add(key)
            check_native_constant(mk, X, Y, s, t)
            Z = compose(ROW2, mk)
            XZ, YZ = betas(Z)
            XZ, YZ = set(XZ), set(YZ)
            assert max(XZ) == 2 * r + v
            height = sum(y <= 2*r-1 for y in YZ) - sum(x <= 2*r-1 for x in XZ)
            assert height == 1, ('two-copy height', J, r, v, height)
            hs = [letters(rnd, 3 * r + v + 3) for _ in range(2)]
            for w in range(1, r):
                if w == v:
                    continue
                delta = v - w
                for j in range(v + 1, r):
                    k = r + s + t + delta - j
                    if k < j or j not in Y or k not in Y:
                        continue
                    if not (v < k < r and v < j - delta < r and v < k - delta < r):
                        continue
                    for b, col in ((j - delta, k), (k - delta, j)):
                        c = r + col
                        if c not in YZ:
                            continue
                        tally['cases'] += 1
                        hd = admissible_heads(r, v, XZ, YZ, b, c, hs)
                        if hd:
                            tally['with head'] += 1
                            for H in hd:
                                heads[H - r] = heads.get(H - r, 0) + 1
                                assert H < 2 * r, ('head not below 2r', sorted(J), r, v, s, t, w,
                                                   j, k, b, H)
                        else:
                            tally['no head'] += 1
    print(tally)
    print('admissible h = H - r histogram:', dict(sorted(heads.items())))
    print('marks with Z, V compared:', check_area())
    print('ALL PASS')


if __name__ == '__main__':
    main()
