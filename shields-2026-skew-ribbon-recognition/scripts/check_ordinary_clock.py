r"""The returned coordinate R_1 of the coherent ordinary point (ph:ordinary-zero, ph:source-chart).

For a legal ordinary finer J (period r, width v, phases s, t), the structured point of
`lambda_point_ord_spec` has denominator G = X^t + sum_y g_y X^y, with g the solution of
h_{x-t} + sum_y g_y h_{x-y} = 0 at the fixed rows (X_J union (r + B_-)) minus {r + s} against the
unknown columns (Y_J minus {t}) union (r + C_-), over symbolic letters h_1, h_2, ..., h_0 = theta.
R_1 = [z^{r+s}] (G H).  The script reports the highest letter occurring in R_1, its degree in the
letter h_{r+s}, and whether the coefficient of h_{r+s} lies in the letters h_0..h_v.
"""
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7


def main():
    seen = tot = bad_top = bad_coef = 0
    for J in diagrams(J_CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > 5:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(J)
            N = X[0]
            h = sp.symbols('h0:%d' % (2 * r + 2))
            H = lambda m: sp.Integer(0) if m < 0 else h[m]
            privX = [x for x in X if v < x < r]
            privY = [y for y in Y if v < y < r]
            rows = sorted(({x for x in X} | {r + b for b in privX}) - {r + s}, reverse=True)
            cols = sorted(({y for y in Y} - {t}) | {r + c for c in privY}, reverse=True)
            if len(rows) != len(cols):
                continue
            g = sp.symbols('g0:%d' % len(cols))
            eqs = [H(x - t) + sum(g[j] * H(x - cols[j]) for j in range(len(cols))) for x in rows]
            sol = sp.solve(eqs, list(g), dict=True)
            if not sol:
                continue
            sol = sol[0]
            gv = {cols[j]: sp.together(sol[g[j]]) for j in range(len(cols))}
            Gp = {y: gv.get(y, 0) for y in range(0, r + s + 1)}
            Gp[t] = Gp.get(t, 0) + 1
            R1 = sp.together(sum(Gp[i] * H(r + s - i) for i in range(0, r + s + 1)))
            used = sorted(int(str(x)[1:]) for x in R1.free_symbols)
            tot += 1
            top = max(used) if used else 0
            c0 = sp.together(sp.diff(R1, h[r + s])) if h[r + s] in R1.free_symbols else 0
            hi = [u for u in used if u > r + s]
            inF = all(int(str(x)[1:]) <= v for x in sp.together(c0).free_symbols) if c0 != 0 else None
            if hi:
                bad_top += 1
                print('letters above r+s in R1:', hi, 'r,v,s,t', (r, v, s, t), 'X', X, 'Y', Y)
            if inF is False:
                bad_coef += 1
                print('coefficient of h_(r+s) not in F: r,v,s,t', (r, v, s, t), 'X', X, 'Y', Y, 'c0', c0)
    print(f'ordinary finers tested: {tot}; R_1 involves a letter above r+s: {bad_top}; coefficient of h_(r+s) outside letters <= v: {bad_coef}')
    assert tot > 0 and bad_coef == 0, 'the h_(r+s) coefficient of R_1 involves a letter above v'


if __name__ == '__main__':
    main()
