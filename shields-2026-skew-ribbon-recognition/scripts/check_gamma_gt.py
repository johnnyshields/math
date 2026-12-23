"""The coframe of the two-copy diagram at the column t, on actual legal case (d) marks.

Paper section `sec:comparison` (Finite comparisons on actual composition charts), ph:mixed-native,
ph:two-copy-equation, ph:coface-data.

For every legal case (d) mark of a connected diagram J with at most CELLS cells and phase t > 0,
with exact random rational letters h (h_0 = 1):

* g solves the baseline system of the two-copy diagram Z,
  `sum_y g(y) h(x - y) = -h(x - t)` on the rows x of Z (the amplified point of the paper);
* G^J_t is the right-coframe coordinate of J at the column t and G^Z_t that of Z.

Asserted on every mark: `g(0) * G^J_t = 1`, `G^Z_t = G^J_t` and `g(0) * G^Z_t = 1`.
"""

import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))

from _gluing_common import intersection_mark, legal  # noqa: E402
from check_two_copy_flags import betas, diagrams, phases  # noqa: E402

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 12


def solve(A, b):
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def coframe_at(rows, cols, t, hh):
    """Right-coframe coordinate at the column t of the profile with decreasing rows and columns."""
    prow = rows[1:]
    pcol = cols[:-1]
    G = solve([[hh(a - b) for b in pcol] for a in prow], [hh(a) for a in prow])
    if G is None:
        return None
    return -G[pcol.index(t)]


def main():
    rnd = random.Random(11)
    seen = set()
    tested = 0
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
            if t == 0:
                continue
            X, Y = betas(J)
            key = (r, v, tuple(sorted(X)), tuple(sorted(Y)), s, t)
            if key in seen:
                continue
            seen.add(key)
            Bp = [x for x in X if x <= v]
            Bm = [x for x in X if v < x < r]
            Cm = [y for y in Y if v < y < r]
            Cs = [s] + [y for y in Y if y <= v and y not in (s, t)]
            rows = sorted({2 * r + b for b in Bp} | {r + b for b in Bm + Bp} | set(Bm + Bp),
                          reverse=True)
            cols = sorted({2 * r + c for c in Cs} | {r + c for c in Cm + Cs} | set(Cm + Cs),
                          reverse=True)
            assert len(rows) == len(cols), key
            xi = sorted(X, reverse=True)
            zeta = sorted(Y, reverse=True)
            zcols = sorted((set(cols) - {2 * r + s}) | {t}, reverse=True)
            for _ in range(40):
                h = {m: Fraction(rnd.randint(1, 30), rnd.randint(1, 7)) for m in range(1, 3 * r + 2)}
                h[0] = Fraction(1)

                def hh(m, h=h):
                    return h[m] if m >= 0 else Fraction(0)

                sol = solve([[hh(x - y) for y in cols] for x in rows], [-hh(x - t) for x in rows])
                GJ = coframe_at(xi, zeta, t, hh)
                GZ = coframe_at(rows, zcols, t, hh)
                if sol is not None and GJ is not None and GZ is not None:
                    break
            else:
                raise AssertionError(("no nonsingular letters", key))
            g0 = dict(zip(cols, sol))[0]
            assert g0 * GJ == 1, key
            assert GZ == GJ, key
            assert g0 * GZ == 1, key
            tested += 1
    assert tested > 0
    print(f"legal case (d) marks with t > 0 tested: {tested}")
    print("ALL PASS")


if __name__ == "__main__":
    main()
