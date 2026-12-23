r"""The letters of the antitranspose are the reflected inverse series (ph:transpose).

At the transported point of check_opposite_duality_entries.py (`dual_point`: the coordinates of
`J^dag` are the images of those of `J` under the generator rule of `phiGen`,
`G^dag'_a = (-1)^{a-s} P'_a / R_0`, `P^dag'_a = (-1)^{a-s} G'_a / R_0`, `G^dag'_s = 1`,
`R_0^dag = (-1)^{t-s} G'_t / R_0`), let `h` be the letters of `J` (`H = P'/G'`) and `h^dag` those of
`J^dag`.  Asserted on every ordinary mark through J_CELLS cells and period at most MAX_R, for
the coefficients up to the span N:

    H(-z) * H^dag(z) = 1 + O(z^{N+1}),      i.e.  sum_{i+j=m} (-1)^i h_i h^dag_j = [m = 0],

so `H^dag = 1 / H(-z)` through the span: the dual alphabet is the reflected inverse of the
alphabet of `J`.  This is the evaluation `phi(h^dag_m) = [z^m] (1 / H(-z))` of the coordinate
homomorphism on the letters.
"""

import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cfm
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases
from check_dual_theta_coframe import dual_point
from check_opposite_duality_entries import Mk

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rng = random.Random(9)


def main():
    tot = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(D)
            N = X[0]
            base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5))
                    for i in range(1, N) if i not in X}
            base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
            base['G', t] = Fr(1)
            base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
            Xd, Yd, dual = dual_point(X, Y, N, s, t, base)
            cfm.betas = lambda J: J
            cfm.phases = lambda m: m.ph
            K = N + 1
            h = cfm._moments((X, Y), Mk(r, v, s, t), base, K)
            hd = cfm._moments((Xd, Yd), Mk(r, v, t, s), dual, K)
            prod = [sum((-1) ** i * h[i] * hd[m - i] for i in range(m + 1)) for m in range(K)]
            nz = [m for m, x in enumerate(prod) if x != 0]
            assert nz == [0] and prod[0] == 1, ('H(-z) H^dag(z) != 1', sorted(D), r, v, s, t, nz)
            tot += 1
    assert tot > 0
    print('marks tested:', tot)
    print('ALL PASS')


if __name__ == '__main__':
    main()
