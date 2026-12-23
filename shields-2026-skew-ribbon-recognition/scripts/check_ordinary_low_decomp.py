r"""The coface decomposition of the ordinary low-column response (ph:ordinary-zero, ph:zero-matrix).

At the coherent point of `lambda_point_ord_spec`, `[u^1] Theta_d = h_{r+s-d} - sum_b L0_b h_{r+b-d}
- sum_b L1_b h_{b-d}` equals `-sum_x lam_x h_{x-d}` for the extended row lam: lam_{r+s} = -1,
lam_{r+b} = L0_b, lam_b = L1_b.  The script checks exactly, on small ordinary finers and for every
d in (0, N) with d not a column of J: (a) lam is supported on the rows of J (private rows r + b and
rows b in a private band carry zero); (b) lam kills the columns y != t of J except the contact
residual; (c) `sum lam_x h_{x-d} = lam_N Q_{N-d} + (sum lam_x h_{x-t}) Z_{t,d}` with the coherent
coface `Q` (rotated profile) and `Z` (proper matrix of J), as in `CofaceDecomp`; and (d)
`sum lam_x h_{x-t}` against R_1.
"""
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 6


def main():
    tot = fail_supp = fail_ker = fail_dec = 0
    r1rel = {}
    for J in diagrams(J_CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > 4:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(J)
            N = X[0]
            n = len(X) - 1
            h = sp.symbols('h0:%d' % (2 * r + 2))
            H = lambda m: sp.Integer(0) if m < 0 else h[m]
            XW = sorted(x - r for x in X if x >= r)
            Bm = sorted(x for x in X if v < x < r)
            YW = sorted(y for y in Y if y <= v)
            Cm = sorted(y for y in Y if v < y < r)
            B0 = sorted((set(XW) - {s}) | set(Bm))
            C0 = sorted((set(YW) - {t}) | set(Cm))
            if len(B0) != len(C0) or len(B0) == 0:
                continue
            D0 = sp.Matrix([[H(b - c) for c in C0] for b in B0])
            D1 = sp.Matrix([[H(r + b - c) for c in C0] for b in B0])
            D0i = D0.inv()
            L0 = sp.Matrix([[H(s - c) for c in C0]]) * D0i
            L1 = (sp.Matrix([[H(r + s - c) for c in C0]]) - L0 * D1) * D0i
            lam = {r + s: sp.Integer(-1)}
            for k, b in enumerate(B0):
                lam[r + b] = sp.simplify(L0[k])
                lam[b] = sp.simplify(L1[k])
            rows = set(X)
            supp_ok = all(sp.simplify(val) == 0 or x in rows for x, val in lam.items())
            ker_ok = True
            for y in Y:
                if y == t:
                    continue
                if sp.simplify(sum(val * H(x - y) for x, val in lam.items())) != 0:
                    ker_ok = False
            # coherent coface Q of the rotated profile, Z of the proper matrix of J
            prow = [X[i] for i in range(1, n + 1)]
            pcol = [Y[j] for j in range(n)]
            T = sp.Matrix([[H(a - b) for b in pcol] for a in prow])
            Ti = T.inv()
            rrow = [N - Y[n - 1 - i] for i in range(n)]
            rcol = [N - X[n - j] for j in range(n)]
            Tr = sp.Matrix([[H(a - b) for b in rcol] for a in rrow])
            Tri = Tr.inv()
            zeror = sp.Matrix([H(a) for a in rrow])

            def Q(A):
                return H(A) - (sp.Matrix([[H(A - b) for b in rcol]]) * Tri * zeror)[0]

            def Z(d):
                if t not in pcol:
                    return sp.Integer(0)
                k = pcol.index(t)
                return sum(Ti[k, i] * H(prow[i] - d) for i in range(n))

            privX_ = Bm
            privY_ = Cm
            rows_all = sorted({x for x in X} | {r + b for b in privX_}, reverse=True)
            rowsA = [x for x in rows_all if x != r + s]
            colsA = sorted(({y for y in Y} - {t}) | {r + c for c in privY_}, reverse=True)
            gs = sp.symbols('g0:%d' % len(colsA))
            eqs = [H(x - t) + sum(gs[j] * H(x - colsA[j]) for j in range(len(colsA))) for x in rowsA]
            sol = sp.solve(eqs, list(gs), dict=True)[0]
            Gp = {y: (sol[gs[colsA.index(y)]] if y in colsA else 0) for y in range(0, r + s + 1)}
            Gp[t] = Gp.get(t, 0) + 1
            R1 = sp.together(sum(Gp[i] * H(r + s - i) for i in range(0, r + s + 1)))
            tot += 1
            rt = sp.simplify(sum(val * H(x - t) for x, val in lam.items()))
            rel = 'R1' if sp.simplify(rt - R1) == 0 else ('-R1' if sp.simplify(rt + R1) == 0 else 'other')
            r1rel[rel] = r1rel.get(rel, 0) + 1
            fail_supp += not supp_ok
            fail_ker += not ker_ok
            res_t = sp.simplify(sum(val * H(x - t) for x, val in lam.items()))
            for d in range(1, N):
                if d in Y:
                    continue
                lhs = sum(val * H(x - d) for x, val in lam.items())
                rhs = lam.get(N, 0) * Q(N - d) + res_t * Z(d)
                if sp.simplify(lhs - rhs) != 0:
                    fail_dec += 1
                    print('DECOMP FAIL', (r, v, s, t), X, Y, 'd', d)
    print('sum lam h_{x-t} against R_1:', r1rel)
    print(f'finers: {tot}; support failures: {fail_supp}; kernel failures: {fail_ker}; decomposition failures: {fail_dec}')
    assert tot > 0 and fail_supp == 0 and fail_ker == 0 and fail_dec == 0
    assert set(r1rel) == {'-R1'}, r1rel


if __name__ == '__main__':
    main()
