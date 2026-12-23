r"""The complete first responses at the outside rows (ph:endpoint-splice, ph:P-borders).

For an ordinary finer J of period r, width v with contacts (s, t) = (v, 0), N = r + v, and an upper
width w with delta = v - w in (0, v), put K = N + delta.  With random integer letters h_n, let
L = H_{s-C0}(u) D(u)^{-1} on the native rows B0 and columns C0, Lambda_b the extended row record
(Lambda_s = -1, Lambda_b = L_b at a native row, Lambda_{b+r} = u Lambda_b, 0 elsewhere), and
Theta_d = H_{s-d} - L H_{B0-d}.  The left coframe cf is the vector on X_J with cf_N = 1 and
sum_x cf_x h_{x-y} = 0 for y in Y_J, y != 0, and C_J(z) = sum_x cf_x z^{N-x}.

The script checks, for every outside numerator row i (v < i < N, i missing from X_J):
    [u^1] Lambda_{i-delta} = - cf_{i-delta}        (that is, -(C_J)_{K-i}),
and reports, for every outside denominator column j in Y_J with v < j < N, whether
    [u^1] Theta_{j-delta} = [z^{K-j}] (H C_J)        (the starred numerator P^{*'}_{K-j}).
Both are asserted.  Optional argument: the cell bound
(default 6).
"""
import random
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 6
random.seed(11)


def main():
    nP = okP = nG = okG = 0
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
            if s != v or t != 0 or v < 2:
                continue
            X, Y = betas(J)
            N = X[0]
            hv = {m: sp.Integer(random.randint(2, 40)) for m in range(1, 4 * r + 2 * N + 6)}

            def H(m):
                return sp.Integer(0) if m < 0 else (sp.Integer(1) if m == 0 else hv[m])

            B0 = sorted(x for x in X if 0 < x < r)
            C0 = sorted(y for y in Y if 0 <= y < r and y != t)
            if len(B0) != len(C0) or len(B0) == 0:
                continue
            D0 = sp.Matrix([[H(b - c) for c in C0] for b in B0])
            D1 = sp.Matrix([[H(r + b - c) for c in C0] for b in B0])
            if D0.det() == 0:
                continue
            D0i = D0.inv()
            L0 = sp.Matrix([[H(s - c) for c in C0]]) * D0i
            L1 = (sp.Matrix([[H(r + s - c) for c in C0]]) - L0 * D1) * D0i
            Xr = [x for x in X if x != N]
            Yr = [y for y in Y if y != 0]
            cfs = sp.symbols('c0:%d' % len(Xr))
            eqs = [H(N - y) + sum(cfs[i] * H(Xr[i] - y) for i in range(len(Xr))) for y in Yr]
            sol = sp.solve(eqs, list(cfs), dict=True)
            if not sol:
                continue
            sol = sol[0]
            cf = {N: sp.Integer(1)}
            for i, x in enumerate(Xr):
                cf[x] = sol[cfs[i]]

            def lam1(b):
                """[u^1] Lambda_b."""
                if b < 0:
                    return sp.Integer(0)
                q, m = divmod(b, r)
                base0 = (-1 if m == s else (L0[B0.index(m)] if m in B0 else 0))
                base1 = (0 if m == s else (L1[B0.index(m)] if m in B0 else 0))
                if q == 0:
                    return sp.Integer(base1)
                if q == 1:
                    return sp.Integer(base0)
                return sp.Integer(0)

            def theta1(d):
                """[u^1] Theta_d = h_{r+s-d} - sum L0_b h_{r+b-d} - sum L1_b h_{b-d}."""
                tot = H(r + s - d)
                for k, b in enumerate(B0):
                    tot -= L0[k] * H(r + b - d) + L1[k] * H(b - d)
                return sp.simplify(tot)

            for delta in range(1, v):
                K = N + delta
                for i in range(v + 1, N):
                    if i in X:
                        continue
                    nP += 1
                    okP += sp.simplify(lam1(i - delta) + cf.get(i - delta, 0)) == 0
                for j in range(v + 1, N):
                    if j not in Y:
                        continue
                    nG += 1
                    # coefficient of z^{K-j} in H * C_J
                    a = K - j
                    coef = sum(cf[x] * H(a - (N - x)) for x in cf)
                    okG += sp.simplify(theta1(j - delta) - coef) == 0
    print(f'outside numerator rows: {nP}, [u^1]Lambda_(i-delta) = -cf_(i-delta): {okP}')
    print(f'outside denominator columns: {nG}, [u^1]Theta_(j-delta) = [z^(K-j)] H C_J: {okG}')
    assert nP > 0 and okP == nP, 'the numerator-row form must hold on every row'
    assert nG > 0 and okG == nG, 'the denominator-column form must hold on every column'


if __name__ == '__main__':
    main()
