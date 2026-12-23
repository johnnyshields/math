r"""The order-one native row record of an ordinary endpoint landing (ph:endpoint-splice, ph:P-borders).

For an ordinary finer J of period r, width v with contacts (s, t) = (v, 0), put L(u) = H_{s-C0}(u)
D(u)^{-1} the left record on the native rows B0 = X_J cap (0, r) and columns C0 = (Y_J cap [0, r))
minus {0}, over random integer letters h_n.  The left coframe cf of J is the vector on X_J with
cf_N = 1 and sum_x cf_x h_{x-y} = 0 for y in Y_J, y != 0.  The script computes [u^0] L_b and
[u^1] L_b at every native row b <= v and asserts the exact form of each against cf:

  [u^0] L_b = - cf_{r+b}          (the order-zero cofactor form),
  [u^1] L_b = - cf_b              (the order-one form tested here).

Reported: the number of rows tested and the number where each form holds.  The assertion is that
the order-zero form always holds; the order-one form is reported, with the other combinations
tried when it fails.  Optional argument: the cell bound (default 6).
"""
import random
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 6
random.seed(7)


def main():
    tot = ok0 = ok1 = 0
    other = {}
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
            if s != v or t != 0:
                continue
            X, Y = betas(J)
            N = X[0]
            hv = {m: sp.Integer(random.randint(2, 40)) for m in range(1, 3 * r + N + 3)}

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
            # left coframe cf_x on X, cf_N = 1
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
            for k, b in enumerate(B0):
                if b > v:
                    continue
                tot += 1
                f0 = sp.simplify(L0[k] + cf.get(r + b, 0)) == 0
                f1 = sp.simplify(L1[k] + cf.get(b, 0)) == 0
                ok0 += f0
                ok1 += f1
                if not f1:
                    key = []
                    for x in sorted(cf):
                        for sg in (1, -1):
                            if sp.simplify(L1[k] - sg * cf[x]) == 0:
                                key.append((sg, x - b))
                    other[tuple(key)] = other.get(tuple(key), 0) + 1
    print(f'native mark rows tested: {tot}; order-zero form holds: {ok0}; order-one form -cf_b holds: {ok1}')
    print('other matches (sign, x - b) for the rows where -cf_b fails:', other)
    assert tot > 0 and ok0 == tot, 'the order-zero form -cf_{r+b} must hold on every row'


if __name__ == '__main__':
    main()
