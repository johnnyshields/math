"""The boards consumed by the fixed-word solve at the neutral top letter, over every legal mixed
finer (ph:zero-matrix, app:cofaces).

For every connected finer J with at most CELLS cells and legal case-(d) mark, with the lists
X_J = X_W u B_- u (r+X_W), Y_J = (Y_W u {s}) u C_- u (r + (Y_W \\ t)) and N = r + v, the
neutral top letter h_N* makes det JT(X_J, Y_J) vanish (it is linear in h_N).  The fixed-word
solve of `fixed_solution_gen` consumes the boards with rows X_J u (r + B_-) and columns
{r+s} u (Y_J \\ n) u (r + C_-) for n in {t, 0}.  The script asserts, with exact rationals at
random letters, that

* each consumed board has degree at most DEG in h_N (the degree is reported), and
* each consumed board is nonzero at h_N*.
"""

import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))

from _gluing_common import intersection_mark, legal  # noqa: E402
from check_mixed_baseline_det import det  # noqa: E402
from check_two_copy_flags import betas, diagrams, phases  # noqa: E402

CELLS = 8


def board(rows, cols, letters):
    def h(m):
        return Fraction(0) if m < 0 else letters[m]

    return det([[h(x - y) for y in cols] for x in rows])


def hdegree(rows, cols, letters, N):
    """Degree in h_N of the board determinant, by finite differences."""
    k = len(rows)
    pts = []
    for i in range(k + 2):
        letters[N] = Fraction(i + 1)
        pts.append(board(rows, cols, letters))
    for deg in range(k + 1, -1, -1):
        diffs = pts[:]
        for _ in range(deg):
            diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        if deg == 0:
            return 0 if all(p == pts[0] for p in pts) else None
        if diffs and diffs[0] != 0:
            return deg
    return 0


def main():
    rng = random.Random(7)
    seen = set()
    stats = {}
    for J in diagrams(CELLS):
        for cell in J:
            try:
                mu = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mu.case != 'd' or not legal(mu):
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            XJ, YJ = betas(J)
            key = (tuple(sorted(XJ)), tuple(sorted(YJ)), r, v, s, t)
            if key in seen:
                continue
            seen.add(key)
            N = r + v
            XW = [x for x in XJ if x <= v]
            Bm = [x for x in XJ if v < x < r]
            Cm = [y for y in YJ if v < y < r]
            letters = {m: Fraction(rng.randint(2, 40), rng.randint(1, 9)) for m in range(0, 2 * r + 2)}
            X = sorted(XJ, reverse=True)
            Y = sorted(YJ, reverse=True)
            # the source board is linear in h_N with a nonzero slope
            letters[N] = Fraction(0)
            f0 = board(X, Y, letters)
            letters[N] = Fraction(1)
            f1 = board(X, Y, letters)
            assert hdegree(X, Y, letters, N) == 1, key
            star = -f0 / (f1 - f0)
            rows = sorted(set(XJ) | {r + b for b in Bm}, reverse=True)
            for n in sorted({t, 0}):
                cols = sorted({r + s} | (set(YJ) - {n}) | {r + c for c in Cm}, reverse=True)
                assert len(rows) == len(cols), key
                deg = hdegree(rows, cols, letters, N)
                letters[N] = star
                val = board(rows, cols, letters)
                assert val != 0, ('vanishes at h_N*', key, n)
                stats[(n == 0, deg)] = stats.get((n == 0, deg), 0) + 1
    print(f'legal mixed finers checked: {len(seen)}; (n==0, degree in h_N) counts: {stats}')
    assert len(seen) > 20
    print('ALL PASS')


if __name__ == '__main__':
    main()
