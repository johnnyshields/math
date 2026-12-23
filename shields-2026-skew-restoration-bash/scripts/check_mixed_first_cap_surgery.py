"""The first-cap surgery and the block cutoff of the mixed split zero, on a small instance.

For a lower triangular Toeplitz raw matrix `H` of width `w + 1`, a square zero board `Z` that keeps
column zero, and the cap `I` obtained from `Z` by deleting column zero and one row, with
`g = e_0 + P_I H e_0` the cap gauge column and `G` the lower triangular Toeplitz matrix on `g`,
the script checks, in exact rational arithmetic:

1. `G^{-1} P_Z G - G^{-1} P_I G = e_0 (e_0^T P_Z G)`: the difference of the two normalized
   inverses is supported in the first row, with the row `e_0^T P_Z G`;
2. if the flag counts of `Z` agree before a cut `L`, then `P_Z[c, r] = 0` for every output
   `c < L` and input `r >= L`, hence the first-row tensor vanishes at every position `b >= L`.

Paper section: `subsec:two-mixed-tails-e51`, "Actual source cuts, cap changes and normalized
corrections" (`B_F - I_F = e_0 (e_0^T P_Z G)` in each native normalized gauge).  `P` denotes the
negative inverse of the board submatrix embedded by zero at the absent flags.  Evidence only for
the sampled boards; the Lean statements are `mixed_first_cap_surgery_explicit` and
`ordinary_inverse_vanish_across_cut`.
"""
from fractions import Fraction
import random

import sympy as sp


def toeplitz(coeffs, n):
    return sp.Matrix(n, n, lambda i, j: coeffs[i - j] if i >= j else 0)


def embedded_neg_inverse(H, rows, cols, n):
    sub = H.extract(rows, cols)
    inv = sub.inv()
    P = sp.zeros(n, n)
    for a, c in enumerate(cols):
        for b, r in enumerate(rows):
            P[c, r] = -inv[a, b]
    return P


def run(w, rows, cols, drop_row, seed):
    n = w + 1
    rnd = random.Random(seed)
    coeffs = [sp.Rational(rnd.randint(1, 9), rnd.randint(1, 5)) for _ in range(n)]
    H = toeplitz(coeffs, n)
    assert len(rows) == len(cols) and 0 in cols and drop_row in rows
    sub = H.extract(rows, cols)
    if sub.det() == 0:
        return None
    cap_rows = [r for r in rows if r != drop_row]
    cap_cols = [c for c in cols if c != 0]
    if H.extract(cap_rows, cap_cols).det() == 0:
        return None
    PZ = embedded_neg_inverse(H, rows, cols, n)
    PI = embedded_neg_inverse(H, cap_rows, cap_cols, n)
    e0 = sp.zeros(n, 1)
    e0[0] = 1
    g = e0 + PI * H * e0
    G = toeplitz([g[i] for i in range(n)], n)
    assert G.det() == 1
    Gi = G.inv()
    diff = Gi * PZ * G - Gi * PI * G
    row = (PZ.row(0)) * G
    expected = e0 * row
    assert diff == expected, "first-cap surgery fails"
    return PZ, row


def cut_levels(rows, cols, w):
    return [L for L in range(1, w + 1)
            if len([r for r in rows if r < L]) == len([c for c in cols if c < L])]


def main():
    w = 5
    # zero board keeping column 0 with rows {1, 2, 4, 5} and columns {0, 1, 3, 4}; the cap
    # drops column 0 and row 2.  Flag counts agree before L = 3 only.
    rows, cols, drop = [1, 2, 4, 5], [0, 1, 3, 4], 2
    cuts = cut_levels(rows, cols, w)
    assert cuts == [3], cuts
    checked = 0
    for seed in range(40):
        out = run(w, rows, cols, drop, seed)
        if out is None:
            continue
        PZ, row = out
        for L in cuts:
            for c in range(L):
                for r in range(L, w + 1):
                    assert PZ[c, r] == 0, (seed, L, c, r)
            for b in range(L, w + 1):
                assert row[b] == 0, (seed, L, b)
        checked += 1
    assert checked >= 20, checked
    print(f"cuts {cuts}: surgery and cutoff verified on {checked} random raw matrices")
    print("PASS")


if __name__ == "__main__":
    main()
