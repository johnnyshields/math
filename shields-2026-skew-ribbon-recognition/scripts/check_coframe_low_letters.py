r"""LETTER DEPENDENCE OF THE RIGHT COFRAME (ph:transpose, ph:first-response).

For a connected ribbon with flags `(X, Y)` and `R = rotate J` (flags `(N - Y, N - X)`), the right
coframe coordinate `G_y = -(T^{-1} b)_j` at the column `y = N - x` of `R` is a rational function of
the generic letters `h_1, h_2, ...` (`T` the proper block of `R`, `b = (h_{xi_i})`).  The script
computes it symbolically for every profile with at most 7 cells and period at most 5 and asserts
that for `y <= v` (that is `x = N - y >= r`) `G_y` involves only the letters `h_n` with `n <= v`.  It
also reports how often a letter above `y` occurs (it does, for `y > v`, so the bound is not `n <= y`
in general).  Mutation: `python3 check_coframe_low_letters.py 7 5 1` asserts `n <= v - 1` and fails.
"""
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 6
SLACK = int(sys.argv[3]) if len(sys.argv) > 3 else 0
hs = sp.symbols('h0:24')


def H(n):
    return sp.Integer(0) if n < 0 else (sp.Integer(1) if n == 0 else hs[n])


def main():
    seen = {}
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            X, Y = betas(D)
            N = X[0]
            key = (tuple(X), tuple(Y))
            if key in seen:
                continue
            xi = sorted([N - y for y in Y], reverse=True)
            ze = sorted([N - x for x in X], reverse=True)
            rows, cols = xi[1:], ze[:-1]
            n = len(rows)
            if n == 0:
                seen[key] = (mk.width, [])
                continue
            T = sp.Matrix(n, n, lambda i, j: H(rows[i] - cols[j]))
            if T.det() == 0:
                continue
            b = sp.Matrix(n, 1, lambda i, _: H(rows[i]))
            G = -(T.inv() * b)
            out = []
            for j in range(n):
                fs = [int(str(f)[1:]) for f in sp.simplify(G[j]).free_symbols]
                out.append((cols[j], max(fs) if fs else 0))
            seen[key] = (mk.width, out)
    tot = bad = lowtot = lowbad = above = 0
    for v, out in seen.values():
        for y, mx in out:
            tot += 1
            above += mx > y
            if y <= v:
                lowtot += 1
                lowbad += mx > v - SLACK
    print(f'profiles {len(seen)}, coframe coordinates {tot}; letters above y occur in {above}')
    print(f'coordinates with y <= v: {lowtot}, depending on a letter above v: {lowbad}')
    assert lowtot > 0 and lowbad == 0

if __name__ == '__main__':
    main()
