r"""Cramer form of R_1 for the structured ordinary point (ph:ordinary-zero, ph:source-chart).

Rows R' = X_J union (r + B_-) (including r + s), columns C = (Y_J minus t) union (r + C_-).
R_1 = [z^{r+s}](G H) solves the square system with the columns C and the extra column e_{r+s}, so
R_1 = +-D/E with D = det JT(R', C union {t}) and E = det JT(R' minus {r+s}, C).  The script checks
exactly: E uses only letters below r (E is block triangular at r); D = kappa h_N + d with kappa
nonzero, and D uses no letter above N; and R_1 = +-D/E for one of the two signs.
"""
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7


def main():
    tot = bad = 0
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
            rows_all = sorted({x for x in X} | {r + b for b in privX}, reverse=True)
            rowsA = [x for x in rows_all if x != r + s]
            colsA = sorted(({y for y in Y} - {t}) | {r + c for c in privY}, reverse=True)
            colsB = sorted(set(colsA) | {t}, reverse=True)
            if len(rowsA) != len(colsA):
                continue
            g = sp.symbols('g0:%d' % len(colsA))
            eqs = [H(x - t) + sum(g[j] * H(x - colsA[j]) for j in range(len(colsA))) for x in rowsA]
            sol = sp.solve(eqs, list(g), dict=True)
            if not sol:
                continue
            sol = sol[0]
            Gp = {y: (sol[g[colsA.index(y)]] if y in colsA else 0) for y in range(0, r + s + 1)}
            Gp[t] = Gp.get(t, 0) + 1
            R1 = sp.together(sum(Gp[i] * H(r + s - i) for i in range(0, r + s + 1)))
            D = sp.Matrix([[H(x - y) for y in colsB] for x in rows_all]).det()
            E = sp.Matrix([[H(x - y) for y in colsA] for x in rowsA]).det()
            tot += 1
            letters = lambda e: [int(str(x)[1:]) for x in e.free_symbols]
            okE = all(u < r for u in letters(E))
            okD = all(u <= N for u in letters(D))
            kap = sp.diff(D, h[N])
            okk = kap != 0 and h[N] not in kap.free_symbols
            okR = sp.simplify(R1 - D / E) == 0 or sp.simplify(R1 + D / E) == 0
            if not (okE and okD and okk and okR):
                bad += 1
                print('FAIL', (r, v, s, t), X, Y, okE, okD, okk, okR)
    print(f'finers: {tot}; failures: {bad}')
    assert tot > 0 and bad == 0


if __name__ == '__main__':
    main()
