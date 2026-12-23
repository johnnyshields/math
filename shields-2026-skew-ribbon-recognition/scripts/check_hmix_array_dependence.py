r"""Does the difference array of a half-turn pair depend on the top letter `H_M`?

Paper section `sec:comparison`, label ph:matrix-powers.

For a connected skew diagram `D` and its half-turn `D*`, the full Jacobi-Trudi matrices are
`(h_{X_i - Y_j})` over the beta sets of `betas`, of equal size and equal top `M = X_0`.  With
generic letters `h_0, ..., h_M` the determinant is the Schur function, not zero, so the
adjugates are not outer products.  This script evaluates the difference of the two adjugates at
the flags `(j, k)` for two values of `h_M` and records which entries move.

Asserted: some interior entry does depend on `h_M` (so the generic-letter array is not `adjDiff`), and the top-row and last-column entries (`k = 0` boundary row, `j = M` boundary column), the
ones the coframe bridge uses, never depend on `h_M`.  Reported: the count of interior entries that
do, which decides whether the difference array at generic letters can be `adjDiff`.
"""
import random
import sys
from fractions import Fraction as Fr

import sympy as sp

from _gluing_common import content
from check_two_copy_flags import betas, diagrams

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
rng = random.Random(5)


def rotate(D):
    return frozenset((-i, -j) for i, j in D)


def adj_entries(D, letters):
    X, Y = betas(D)
    n = len(X)
    A = sp.Matrix(n, n, lambda i, j: letters(X[i] - Y[j]))
    adj = A.adjugate()
    return X, Y, {(X[r], Y[c]): adj[c, r] for r in range(n) for c in range(n)}


def main():
    boundary_dep = interior_dep = interior = boundary = pairs = 0
    for D in diagrams(CELLS):
        Dr = rotate(D)
        X, Y = betas(D)
        Xr, Yr = betas(Dr)
        if X[0] != Xr[0] or len(X) != len(Xr):
            continue
        if sorted(X) == sorted(Xr) and sorted(Y) == sorted(Yr):
            continue
        M = X[0]
        base = {k: sp.Rational(rng.randint(1, 9), rng.randint(1, 5)) for k in range(0, M + 1)}
        arrs = []
        for hm in (sp.Rational(3, 7), sp.Rational(11, 5)):
            lt = dict(base)
            lt[M] = hm
            letters = lambda k, lt=lt: lt[k] if 0 <= k <= M else 0
            _, _, a1 = adj_entries(D, letters)
            _, _, a2 = adj_entries(Dr, letters)
            arrs.append((a1, a2))
        pairs += 1
        flags = {(j, k) for (j, k) in arrs[0][0]} | {(j, k) for (j, k) in arrs[0][1]}
        for (j, k) in flags:
            d = [a1.get((j, k), 0) - a2.get((j, k), 0) for a1, a2 in arrs]
            moves = d[0] != d[1]
            if j == M or k == 0:
                boundary += 1
                boundary_dep += moves
            else:
                interior += 1
                interior_dep += moves
    print('pairs', pairs, 'boundary entries', boundary, 'moving', boundary_dep,
          'interior entries', interior, 'moving', interior_dep)
    assert pairs > 0
    assert boundary_dep == 0, 'a boundary entry of the difference array depends on h_M'
    assert interior_dep > 0, 'no interior entry depends on h_M: the check no longer shows dependence'
    print('ALL PASS')


if __name__ == '__main__':
    main()
