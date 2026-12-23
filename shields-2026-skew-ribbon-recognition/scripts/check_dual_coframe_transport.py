r"""The left coframe of the antitranspose is the numerator of the rotation (ph:transpose).

At the transported point of check_opposite_duality_entries.py (the point of J^dag is the transport
`G^dag'_a = (-1)^{a-s} P'_a / R_0`, `P^dag'_a = (-1)^{a-s} G'_a / R_0` of a generic point of J),
let `cf` be the left coframe of J (the right coframe of the normalized rotation of J: `cf_N = 1` and
`sum_x cf_x h_{x-y} = 0` at the columns y != 0 of J) with letters `h`, and `cf^dag` that of J^dag
with the letters `h^dag`.  The numerator of the rotation of J in the same alphabet is
`P^rot_a = sum_y cf_y h_{y-(N-a)}`.

Asserted on every ordinary mark through J_CELLS cells and period at most MAX_R:

    cf^dag_x = (-1)^{N-x} P^rot_{N-x}      for every row x of J^dag,

so the coframe of J^dag is the numerator, not the coframe, of J's rotation (`cf^dag_x` is NOT a
signed copy of `cf_x` or of `cf_{N-x}`).
"""
import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cfm
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases
from check_dual_theta_coframe import dual_point, left_coframe
from check_opposite_duality_entries import Mk

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rng = random.Random(5)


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
            K = 2 * r + N + 4
            h = cfm._moments((X, Y), Mk(r, v, s, t), base, K)
            hd = cfm._moments((Xd, Yd), Mk(r, v, t, s), dual, K)
            hf = lambda k: h[k] if 0 <= k < K else Fr(0)
            hdf = lambda k: hd[k] if 0 <= k < K else Fr(0)
            cf = left_coframe(X, Y, hf)
            cfd = left_coframe(Xd, Yd, hdf)
            if cf is None or cfd is None:
                continue
            prot = lambda a: sum(c * hf(y - (N - a)) for y, c in cf.items())
            for x, c in cfd.items():
                sign = -1 if (N - x) % 2 else 1
                assert c == sign * prot(N - x), ('coframe transport', sorted(D), r, v, s, t, x)
            tot += 1
    assert tot > 0
    print('marks tested:', tot)
    print('ALL PASS')


if __name__ == '__main__':
    main()
