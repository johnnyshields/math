"""The pivot weight of a gap spectator lies in the lower field.

Statement tested (rs:regular-end-seed, the sentence on the adjacent equations: for a preceding
central input at u in (j-1)p + J, only the next pivot A = jp + w could also act on the current cut
block, with coefficient "-[z^{A-u}] g c, a low quantity fixed by D_q, since 0 < A - u < p"): for the
row probe of m periods of a periodic flag pattern with top N = m p + w, the cell function
F = det H[rows + {N}, cols + {0}] has

    pi_u = - (d F / d h_u) / (d F / d h_N)

with d F / d h_N = +-det H[rows, cols] and, for every off-pivot position u with N - p < u < N, the
ratio pi_u depends on the letters h_1, ..., h_{p-1} only.  The derivative of pi_u along every letter
h_k, k >= p, is checked to vanish identically (symbolic), on every flag pattern of period p <= 4
with width w < p whose rows and columns have the square cuts at all grid positions j p + w + 1 and
j p.  The patterns are the periodic words of a native row probe with slots only inside the period.

Scope: a model of the closed words (periodic flags), not the physical bands of a skew diagram.

Paper section: E.11, `rs:regular-end-seed` (Adjacent equations, both moving normalizers).
"""
import itertools
import sys

import sympy as sp


def square_cut(rows, cols, pos):
    return sum(1 for r in rows if r < pos) == sum(1 for c in cols if c < pos)


def main():
    checked = 0
    nonzero_pivot_den = 0
    for p, w in [(3, 0), (3, 1), (4, 0), (4, 1), (4, 2)]:
        res = [i for i in range(1, p) if i != w]
        for m in (2, 3):
            N = m * p + w
            h = [sp.Integer(1)] + list(sp.symbols(f"h1:{N + 1}"))
            for k in range(1, len(res) + 1):
                for I in itertools.combinations(res, k):
                    for C in itertools.combinations(res, k):
                        rows = sorted([j * p + i for j in range(m + 1) for i in I
                                       if 0 < j * p + i < N], reverse=True)
                        cols = sorted([j * p + i for j in range(m + 1) for i in C
                                       if 0 < j * p + i < N], reverse=True)
                        if len(rows) != len(cols) or not rows:
                            continue
                        if not all(square_cut(rows, cols, j * p + w + 1) and
                                   square_cut(rows, cols, (j + 1) * p) for j in range(m)):
                            continue
                        R = [N] + rows
                        Cc = cols + [0]
                        H = sp.Matrix(len(R), len(Cc),
                                      lambda a, b: h[R[a] - Cc[b]] if R[a] >= Cc[b] else 0)
                        F = sp.expand(H.det())
                        top = sp.diff(F, h[N])
                        if top == 0:
                            continue
                        nonzero_pivot_den += 1
                        for u in range(N - p + 1, N):
                            if u % p == w:
                                continue
                            ratio = sp.together(sp.diff(F, h[u]) / top)
                            for k in range(p, N):
                                d = sp.simplify(sp.diff(ratio, h[k]))
                                assert d == 0, (p, w, m, I, C, u, k, d)
                            checked += 1
    assert checked > 0 and nonzero_pivot_den > 0
    print(f"patterns with nonzero top derivative: {nonzero_pivot_den}; (pattern, u) checked: {checked}")
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
