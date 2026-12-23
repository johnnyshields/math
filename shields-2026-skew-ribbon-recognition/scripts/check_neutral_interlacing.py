r"""INTERLACING of the flag sets of an ordinary finer (ph:first-response).

For an ordinary finer with flags `(X, Y)` (`N = max X`, `0 = min Y`) and phase `t`, the neutral fixed
system has rows `X \ {N}` and columns `Y \ {t}`.  Writing both in decreasing order `xi_1 > ...` and
`zeta_1 > ...`, the script asserts that the two lists have the same length and `zeta_i <= xi_i` for
all `i`, which makes the Jacobi-Trudi determinant of the system a nonzero polynomial
(`det_jtF_ne_zero`).  The same is asserted for the corner `T` (rows `X \ {N}`, columns `Y \ {0}`).
Mutation: `mutate` compares against columns `Y \ {t}` shifted by one and must fail.
"""
import sys

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 10
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 7
MUT = len(sys.argv) > 3 and sys.argv[3] == 'mutate'


def main():
    seen = set()
    tot = bad = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            s, t = phases(mk)
            X, Y = betas(D)
            if (tuple(X), tuple(Y), t) in seen:
                continue
            seen.add((tuple(X), tuple(Y), t))
            N = X[0]
            rows = sorted([x for x in X if x != N], reverse=True)
            for dropped in (t, 0):
                cols = sorted([y for y in Y if y != dropped], reverse=True)
                if MUT:
                    cols = [c + 1 for c in cols]
                tot += 1
                if len(rows) != len(cols) or any(z > x for z, x in zip(cols, rows)):
                    bad += 1
    print(f'systems {tot}, violating interlacing {bad}')
    assert tot > 0 and bad == 0


if __name__ == '__main__':
    main()
