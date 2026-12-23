r"""R_1 against the Schur function s_J (ph:ordinary-zero, ph:source-chart).

For a legal ordinary finer J (r, v, s, t) with the structured coherent point of
`lambda_point_ord_spec`, R_1 = [z^{r+s}](G H).  s_J = det JT(X_J, Y_J) is linear in h_N with
coefficient the signed corner minor kappa_J.  The script reports, over the exact symbolic solution,
a = (dR_1/dh_N) / kappa_J (the ratio of the h_N-coefficients), whether a involves letters above v,
and whether R_1 - a s_J is free of h_N.
"""
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7


def main():
    tot = free = aF = 0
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
            Gp = {y: (sol[g[cols.index(y)]] if y in cols else 0) for y in range(0, r + s + 1)}
            Gp[t] = Gp.get(t, 0) + 1
            R1 = sp.together(sum(Gp[i] * H(r + s - i) for i in range(0, r + s + 1)))
            sJ = sp.Matrix([[H(x - y) for y in Y] for x in X]).det()
            kappa = sp.diff(sJ, h[N])
            dR = sp.diff(R1, h[N])
            a = sp.simplify(dR / kappa)
            diff = sp.simplify(R1 - a * sJ)
            tot += 1
            letters = lambda e: sorted(int(str(x)[1:]) for x in e.free_symbols)
            ok_free = h[N] not in diff.free_symbols
            ok_F = all(u <= v for u in letters(a))
            free += ok_free
            aF += ok_F
            print((r, v, s, t), 'X', X, 'Y', Y, 'a =', sp.factor(a), '| R1 - a sJ free of h_N:', ok_free)
    print(f'finers: {tot}; R_1 - a s_J free of h_N: {free}; a in letters <= v: {aF}')
    assert tot > 0 and free == tot and aF == tot


if __name__ == '__main__':
    main()
