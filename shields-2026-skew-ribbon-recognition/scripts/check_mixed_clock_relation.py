r"""The clock relation of the wave-free mixed chart.

Paper section `sec:comparison`, labels ph:source-chart, ph:zero-matrix.

For a mixed case (d) finer J (period r, width v, phases t < s) the rows x of X_J below N = r + v
give a square system in the denominator coefficients g_y, y in Y_J minus t, with the returned
coefficient R_1 = -[z^{r+s}]G' as a parameter:
    sum_y g_y h_{x-y} + h_{x-t} - R_1 h_{x-r-s} = 0,
so g = a + R_1 b with a, b rational in h_0, ..., h_{N-1}.  Row N is then linear in R_1 and h_N.
The asserts record that b_y = 0 for every column y < r (so g_0 does not involve R_1), and that
kappa = h_{v-s} - sum_y b_y h_{N-y} is nonzero, so R_1 = (g_0 h_N + rho) / kappa.
"""
import random
import sys

import sympy as sp

import check_mixed_column_response as m


def main():
    seen = 0
    for r, v in [(5, 2), (5, 3), (6, 3)]:
        for s, t, XW, YW, Bm, Cm in m.instances(r, v):
            out = m.build(r, v, s, t, XW, YW, Bm, Cm, 1)
            if out is None:
                continue
            _, XJ, YJ = out
            height = lambda k: sum(1 for y in YJ if y <= k) - sum(1 for x in XJ if x <= k)
            if height(v) != 1 or height(r - 1) != 1:
                continue
            N = r + v
            rnd = random.Random(7)
            hv = {k: sp.Rational(rnd.randint(1, 9), rnd.randint(1, 5)) for k in range(2 * r + 2)}
            h = lambda k: hv[k] if k >= 0 else 0
            rows = [x for x in sorted(XJ) if x < N]
            cols = sorted(set(YJ) - {t})
            assert N in XJ and len(rows) == len(cols)
            A = sp.Matrix(len(rows), len(cols), lambda i, j: h(rows[i] - cols[j]))
            if A.det() == 0:
                continue
            Ai = A.inv()
            a = Ai * sp.Matrix([-h(x - t) for x in rows])
            b = Ai * sp.Matrix([h(x - r - s) for x in rows])
            for y, by in zip(cols, b):
                if y < r:
                    assert by == 0, (r, v, s, t, y)
            kappa = h(v - s) - sum(by * h(N - y) for y, by in zip(cols, b))
            assert kappa != 0, (r, v, s, t, XW, YW, Bm, Cm)
            seen += 1
    assert seen > 0
    print("b_y = 0 below r and kappa != 0 at %d finers" % seen)


if __name__ == "__main__":
    main()
    print("PASS")
