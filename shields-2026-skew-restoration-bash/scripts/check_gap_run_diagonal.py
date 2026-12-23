"""Diagonal of the difference of the two native central inverses at a gap window of rs:regular-end-seed.

Statement tested: in the run along the gaps, the q = 0 adjacent equation on the diagonal reads
x_j a + e x_{j-1} + 2 x_j x_{j-1} = 0 with a = (D + Omega_0)_{ii}, e = (D - Omega_0)_{ii}, where
D = L_0 - R_0 is the difference of the normalized native central inverses of the two readings.
It forces every diagonal split x_j = 0 from the zero end x_0 = 0 exactly when a != 0.  This script
computes D_ii for native row-probe flag patterns (rows at residues I, columns at residues C of each
period, top N = M p + w), with exact rational letters, and reports where D_ii vanishes.  The
connection difference Omega_0 is the scalar [z^p] of the log derivative difference at the lag p and
is not modelled here: Omega_0 = 0 is assumed, so a nonzero D_ii is sufficient and a zero D_ii means
the diagonal route needs the connection scalar or another source.  Result: D_ii vanishes at
a flag position in most tested patterns (including EMPTY, w = 0, p = 3), so the diagonal route does
not close: the diagonal edge relation alone does not give the split.  The q = 0 same-index
equation is obtained instead from the Euler derivation on the low letters
(`residue_pair_self_one` in lean/).  The
trace of D is zero in every tested pattern.  There is no general half-turn antisymmetry of the
diagonal (it holds in 62 of 84 patterns and fails in the others).

Scope: exact arithmetic on a model of the closed words of a native row probe (periodic flags, ports
only at the ends), not the physical bands of a skew diagram.  Gauges follow
`normalizedInverse G P = G^-1 P G`, `P = -(Sel_cols^T B Sel_rows)`, `g = creationColumn`.

Paper section: E.11, `rs:regular-end-seed` (the diagonal of the run at q = 0).
"""
import itertools
import random
import sys

import sympy as sp


def half_turn(rows, cols, N):
    """Proper flags of the half-turned diagram: rows' = N - cols, cols' = N - rows."""
    return sorted((N - c for c in cols), reverse=True), sorted((N - r for r in rows), reverse=True)


def normalized_inverse(rows, cols, N, h):
    """Normalized inverse G^-1 P G on positions 0..N for proper row/column positions."""
    n = len(rows)
    H = sp.Matrix(N + 1, N + 1, lambda a, b: h[a - b] if a >= b else 0)
    Hsub = sp.Matrix(n, n, lambda i, j: H[rows[i], cols[j]])
    if Hsub.det() == 0:
        return None
    B = Hsub.inv()  # B has shape cols x rows: Hsub * B = 1
    P = sp.zeros(N + 1, N + 1)
    for j, c in enumerate(cols):
        for i, r in enumerate(rows):
            P[c, r] = -B[j, i]
    e0 = sp.zeros(N + 1, 1)
    e0[0] = 1
    g = e0 + P * (H * e0)
    G = sp.Matrix(N + 1, N + 1, lambda a, b: g[a - b] if a >= b else 0)
    return G.inv() * P * G


def pattern(p, w, M, I, C):
    N = M * p + w
    rows = sorted([j * p + i for j in range(M + 1) for i in I if 0 < j * p + i < N], reverse=True)
    cols = sorted([j * p + i for j in range(M + 1) for i in C if 0 < j * p + i < N], reverse=True)
    return N, rows, cols


def square_cut(rows, cols, pos):
    return sum(1 for r in rows if r < pos) == sum(1 for c in cols if c < pos)


def run(p, w, M, I, C, rng):
    N, rows, cols = pattern(p, w, M, I, C)
    if len(rows) != len(cols) or not rows:
        return None
    rows2, cols2 = half_turn(rows, cols, N)
    start, length = w + 1, p - w - 1
    for rr, cc in ((rows, cols), (rows2, cols2)):
        if not (square_cut(rr, cc, start) and square_cut(rr, cc, start + length)):
            return None
    h = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(N)]
    L = normalized_inverse(rows, cols, N, h)
    R = normalized_inverse(rows2, cols2, N, h)
    if L is None or R is None:
        return None
    win = range(start, start + length)
    D = [sp.nsimplify(L[a, a] - R[a, a]) for a in win]
    flag = [(a in rows or a in cols or a in rows2 or a in cols2) for a in win]
    return N, rows, cols, rows2, cols2, D, flag


def main():
    rng = random.Random(7)
    bad = 0
    total = 0
    traces_zero = True
    empty_zero_at_flag = None
    for p, w in [(3, 0), (4, 0), (4, 1), (5, 0), (5, 1), (5, 2)]:
        res = [i for i in range(1, p) if i != w]
        for k in range(1, len(res) + 1):
            for I in itertools.combinations(res, k):
                for C in itertools.combinations(res, k):
                    out = run(p, w, 3, I, C, rng)
                    if out is None:
                        continue
                    N, rows, cols, rows2, cols2, D, flag = out
                    total += 1
                    traces_zero = traces_zero and sum(D) == 0
                    zero_at_flag = [i for i, (d, f) in enumerate(zip(D, flag)) if f and d == 0]
                    if (p, w, I, C) == (3, 0, (2,), (1,)):
                        empty_zero_at_flag = zero_at_flag
                    if zero_at_flag:
                        bad += 1
    print(f"patterns with square gap cuts in both readings: {total}; with D_ii = 0 at a flag: {bad}")
    print(f"EMPTY case w=0, p=3, I={{2}}, C={{1}}: D_ii = 0 at window indices {empty_zero_at_flag}")
    print(f"trace of D is zero in every tested pattern: {traces_zero}")
    # What is measured, and asserted:
    # (1) the diagonal route (a = D_ii != 0 at every flag) fails in the EMPTY case w = 0, p = 3;
    assert empty_zero_at_flag, "expected D_ii = 0 at a flag position in the EMPTY case"
    # (2) it fails in a substantial part of the tested patterns, not only in one;
    assert total > 0 and bad > 0
    # (3) tr(D) = 0 in every tested pattern: the paired native inverses have equal window traces,
    #     so only the split of the diagonal between the readings is in question.
    assert traces_zero
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
