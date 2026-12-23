"""The order-one row sum of a mixed finer kills the columns of J, not those of Z.

Paper section `sec:comparison`, ph:first-response, ph:CF0, ph:two-copy-equation.

For every legal case (d) mark of a connected J with at most CELLS cells and phase t > 0, at exact
random rational letters h (h_0 = 1): B0 = X_J cap (0, r), C0 = ((Y_J cap [0, r)) minus t) cup {s},
D(u) = (H_{B0_b - C0_c}(u)) with H_d(u) = sum_n h_{nr+d} u^n, and ell(u) = e_sigma^T D(u)^{-1} =
ell0 + ell1 u + ....  The order-one weights sit at the rows B0 (value ell1) and r + B0 (value ell0),
which are rows of Z = Row_2 o_mu J but not of J, and
`S1(y) = sum_b ell1_b h_{B0_b - y} + ell0_b h_{r + B0_b - y}`.

Asserted on every mark:

* S1(y) = 0 for every column y != t of J;
* S1(y) != 0 for some column y <= r + v of Z (so the Toeplitz kernel property of the order-one
  weights holds on J's columns and fails on Z's);
* no top weight c makes `sum_b ell0_b h_{B0_b - y} + c h_{N - y}` vanish on the columns y != t of J,
  so the one-period row alone is not the left coframe of J.

Status of the J-level `MixedCF0` (delta > 0): not derivable from these facts alone.  The proof of
`ph:CF0` runs through the full own-atlas exclusion of nonconstant clock powers
(`ph:matrix-powers`) and the unshifted defect identity of `ph:intercept-exclusion`, which rest on
the cutoff and stationary family.  The kernel property of the order-one weights on the columns of
`J`, checked here, is an input to that argument and not a replacement for it.
"""

import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(__file__))

from _gluing_common import compose, intersection_mark, legal  # noqa: E402
from check_gamma_gt import solve  # noqa: E402
from check_two_copy_flags import betas, diagrams, phases  # noqa: E402

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 9
ROW2 = frozenset({(0, 0), (0, 1)})


def main():
    rnd = random.Random(3)
    tested = 0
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
            N = X[0]
            if t == 0:
                continue
            B0 = sorted(x for x in X if 0 < x < r)
            C0 = sorted(set(y for y in Y if 0 <= y < r and y != t) | {s})
            if len(B0) != len(C0):
                continue
            h = {i: Fr(rnd.randint(1, 20), rnd.randint(1, 5)) for i in range(1, 6 * r + 3)}
            h[0] = Fr(1)

            def hh(k, h=h):
                return h[k] if k >= 0 else Fr(0)
            K = len(B0)
            sig = C0.index(s)
            D0 = [[hh(b - c) for c in C0] for b in B0]
            D1 = [[hh(r + b - c) for c in C0] for b in B0]
            cols = [solve(D0, [Fr(int(i == j)) for i in range(K)]) for j in range(K)]
            if any(c is None for c in cols):
                continue
            D0i = [[cols[j][i] for j in range(K)] for i in range(K)]
            ell0 = D0i[sig]
            t1 = [sum(ell0[b] * D1[b][c] for b in range(K)) for c in range(K)]
            ell1 = [-sum(t1[c] * D0i[c][j] for c in range(K)) for j in range(K)]

            def S1(y):
                return sum(ell1[b] * hh(B0[b] - y) + ell0[b] * hh(r + B0[b] - y) for b in range(K))

            def S0(y):
                return sum(ell0[b] * hh(B0[b] - y) for b in range(K))
            jcols = [y for y in Y if y != t]
            assert all(S1(y) == 0 for y in jcols), ('S1 does not kill the columns of J', sorted(J))
            _, YZ = betas(compose(ROW2, mk))
            assert any(S1(y) != 0 for y in YZ if y != t and y <= r + v), ('S1 kills Z', sorted(J))
            ys = [y for y in jcols if hh(N - y) != 0]
            c = -S0(ys[0]) / hh(N - ys[0])
            assert not all(S0(y) + c * hh(N - y) == 0 for y in jcols), ('top weight exists', sorted(J))
            tested += 1
    assert tested > 0
    print('marks tested:', tested)
    print('ALL PASS')


if __name__ == '__main__':
    main()
