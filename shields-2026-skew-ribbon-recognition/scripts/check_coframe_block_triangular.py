r"""BLOCK STRUCTURE of the proper block of the rotation (ph:transpose, ph:first-response).

For an ordinary finer with flags `(X, Y)`, `v` the width and `R = rotate J` (rows `N - Y`, columns
`N - X`), the proper block `T = (h_{xi - zeta})` has rows `xi in (N - Y) minus N` and columns
`zeta in (N - X) minus 0`.  With the low rows `xi <= v` and low columns `zeta <= v`, the entries
(low row, high column) have a negative index, hence vanish structurally.  The script asserts, over
every ordinary profile (at most 9 cells, period at most 6), that
  * the (low row, high column) block is structurally zero,
  * the numbers of low rows and low columns agree,
  * `det(h_{xi - zeta})` over the low rows and low columns is a nonzero polynomial in generic letters.
So `T = [[T_low, 0], [*, T_high]]` and the low coordinates of `T^{-1} b` are `T_low^{-1} b_low`,
which involve only the letters `h_n` with `n <= v`.  Mutation: the argument `mutate` counts rows
`xi <= v - 1` against columns `zeta <= v` and fails.
"""
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 9
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 6
MUT = len(sys.argv) > 3 and sys.argv[3] == 'mutate'
hs = sp.symbols('h0:30')


def H(n):
    return sp.Integer(0) if n < 0 else (sp.Integer(1) if n == 0 else hs[n])


def main():
    seen = set()
    tot = zero = eq = nz = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            X, Y = betas(D)
            N, v = X[0], mk.width
            if (tuple(X), tuple(Y)) in seen:
                continue
            seen.add((tuple(X), tuple(Y)))
            xi = sorted([N - y for y in Y], reverse=True)
            ze = sorted([N - x for x in X], reverse=True)
            rows, cols = xi[1:], ze[:-1]
            lr = [x for x in rows if x <= v - (1 if MUT else 0)]
            lc = [c for c in cols if c <= v]
            hc = [c for c in cols if c > v]
            tot += 1
            zero += all(x - c < 0 for x in lr for c in hc)
            eq += len(lr) == len(lc)
            if len(lr) == len(lc):
                nz += (not lr) or sp.Matrix(len(lr), len(lc), lambda i, j: H(lr[i] - lc[j])).det() != 0
    print(f'profiles {tot}: block zero {zero}, equal counts {eq}, det T_low nonzero {nz}')
    assert tot > 0 and zero == tot and eq == tot and nz == tot


if __name__ == '__main__':
    main()
