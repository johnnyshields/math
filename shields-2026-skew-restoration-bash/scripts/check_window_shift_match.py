"""Index-shift matching of two windows of a periodic native probe.

Statement tested (the premise of `window_blocks_eq_of_shift` in lean/): for the row probe of M
periods of a periodic flag pattern (rows at residues I, columns at residues C of each period, top
N = M p + w) whose proper flags have the square cuts at every grid position j p and j p + w + 1,
the proper flags are sorted by decreasing position and indexed from 0 (row i has position
xi_{i+1}, column i has zeta_i).  The window [a, a+len) with a = j p + w + 1, len = p - w - 1, then
occupies a block of consecutive indices; between the windows of two grids j' > j the index shift
Delta = (index of the first flag of the window at grid j) - (index of the first flag of the window at
grid j') carries every row and column index i of the lower window to the index i - Delta of the
upper one, with the same local position (position minus the window start) for both the row and
the column.  The check is exact on all patterns with M = 2 and M = 3, p <= 5, and asserts that
Delta is the same for rows and columns, the shift is a bijection of the window indices, and local
positions agree.

Scope: a model of the closed words (periodic flags with the grid cuts imposed), not the physical
bands of a skew diagram.

Paper section: E.11, `rs:regular-end-seed` (windows of the run along the native probe).
"""
import itertools
import sys


def square_cut(rows, cols, pos):
    return sum(1 for r in rows if r < pos) == sum(1 for c in cols if c < pos)


def main():
    checked = 0
    for p, w in [(3, 0), (3, 1), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (5, 3)]:
        res = [i for i in range(1, p) if i != w]
        length = p - w - 1
        for M in (2, 3):
            N = M * p + w
            for k in range(1, len(res) + 1):
                for I in itertools.combinations(res, k):
                    for C in itertools.combinations(res, k):
                        rows = sorted([j * p + i for j in range(M + 1) for i in I
                                       if 0 < j * p + i < N], reverse=True)
                        cols = sorted([j * p + i for j in range(M + 1) for i in C
                                       if 0 < j * p + i < N], reverse=True)
                        if len(rows) != len(cols):
                            continue
                        if not all(square_cut(rows, cols, j * p + w + 1) and
                                   square_cut(rows, cols, (j + 1) * p) for j in range(M)):
                            continue
                        starts = [j * p + w + 1 for j in range(M)]
                        idx = []
                        for a in starts:
                            ri = [i for i, x in enumerate(rows) if a <= x < a + length]
                            ci = [i for i, x in enumerate(cols) if a <= x < a + length]
                            assert ri == ci, (p, w, I, C, a, ri, ci)
                            idx.append(ri)
                        for u in range(M):
                            for l in range(u):
                                a_up, a_lo = starts[u], starts[l]
                                up, lo = idx[u], idx[l]
                                assert len(up) == len(lo), (p, w, I, C, u, l)
                                if not up:
                                    continue
                                delta = lo[0] - up[0]
                                assert delta >= 0
                                assert [i - delta for i in lo] == up
                                for i in lo:
                                    ii = i - delta
                                    assert rows[ii] - a_up == rows[i] - a_lo
                                    assert cols[ii] - a_up == cols[i] - a_lo
                                checked += 1
    assert checked > 0
    print(f"window pairs checked (rows and columns, M = 2 and 3): {checked}")
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
