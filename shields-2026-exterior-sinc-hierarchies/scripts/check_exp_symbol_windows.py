#!/usr/bin/env python3
"""Section 3: the exponential symbol inhabits the Sturm hypotheses.

`thm:odd-staircase` assumes two things about a symbol `d`:

  * `lem:strict-pf`  -- every minor of every Toeplitz window `T_{n,k}` is >= 0;
  * `eq:strict-rect` -- every window determinant is > 0.

A finite Polya-frequency symbol satisfies neither at every window shape: once the
window outruns the root count the determinant vanishes.  This script checks, in
exact rational arithmetic, that `d_m = 1/m!` -- the symbol of `f(-t) = e^t` --
satisfies both, and that the window determinant is exactly

    det T_{n,k} = (prod_{0<=i<i'<n} (i'-i)) / (prod_{i<n} (k+i)!),

which is the closed form the Lean proof establishes by scaling row `i` by
`(k+i)!` and reading off a Vandermonde determinant.

It also measures the contrast: on the finite symbol `(1+t)^N` the window
determinant vanishes exactly when the shift `k` exceeds `N`, which is why no
finite symbol can be the witness.

No floating point anywhere.
"""

from fractions import Fraction
from itertools import combinations
from math import factorial


def window(d, k, n):
    """The Toeplitz window `T_{n,k}`: entry (i,l) is `d_{k+i-l}`, zero when negative."""
    return [[d(k + i - l) if k + i - l >= 0 else Fraction(0) for l in range(n)]
            for i in range(n)]


def det(m):
    """Exact fraction-free-enough determinant by Gaussian elimination over Fraction."""
    m = [row[:] for row in m]
    n = len(m)
    sign = 1
    acc = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            sign = -sign
        acc *= m[c][c]
        inv = Fraction(1) / m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] * inv
            if f:
                for cc in range(c, n):
                    m[r][cc] -= f * m[c][cc]
    return sign * acc


def submatrix(m, rows, cols):
    return [[m[i][j] for j in cols] for i in rows]


def exp_symbol(m):
    return Fraction(1, factorial(m))


def binom_symbol(N):
    """Coefficients of `(1+t)^N`."""
    def d(m):
        if m > N:
            return Fraction(0)
        return Fraction(factorial(N), factorial(m) * factorial(N - m))
    return d


def closed_form(k, n):
    num = 1
    for i in range(n):
        for j in range(i + 1, n):
            num *= (j - i)
    den = 1
    for i in range(n):
        den *= factorial(k + i)
    return Fraction(num, den)


def main():
    # --- eq:strict-rect for e^t, against the closed form -------------------
    for k in range(0, 7):
        for n in range(1, 8):
            got = det(window(exp_symbol, k, n))
            want = closed_form(k, n)
            assert got == want, f"det mismatch at k={k}, n={n}: {got} != {want}"
            assert got > 0, f"non-positive window determinant at k={k}, n={n}"
    print("eq:strict-rect  det T_{n,k} = prod(i'-i)/prod (k+i)!  exact for "
          "k<=6, n<=7  [OK]")

    # --- lem:strict-pf for e^t: every minor of every window ----------------
    checked = 0
    for k in range(0, 5):
        for n in range(1, 6):
            W = window(exp_symbol, k, n)
            for r in range(1, n + 1):
                for rows in combinations(range(n), r):
                    for cols in combinations(range(n), r):
                        v = det(submatrix(W, rows, cols))
                        assert v >= 0, (f"negative minor at k={k}, n={n}, "
                                        f"rows={rows}, cols={cols}: {v}")
                        checked += 1
    print(f"lem:strict-pf   all {checked} increasing-selection minors >= 0 for "
          "k<=4, n<=5  [OK]")

    # --- when a minor is strictly positive, measured ----------------------
    #   The hypotheses ask only for `>= 0`, and that is what is proved.  A minor
    #   can genuinely vanish: taking a row above the band and a column below it
    #   leaves an all-zero row.  Measured here, over every increasing selection,
    #   the minor `det[1/(k+f(a)-g(b))!]` is positive exactly when the selections
    #   are dominated pairwise, `k + f(a) >= g(a)` for every `a`, and zero
    #   otherwise -- which is the usual criterion for a minor of the exponential
    #   Toeplitz matrix, and is why "totally positive" here means positive on the
    #   dominated selections, not on all of them.
    mismatch = 0
    positive = 0
    for k in range(0, 5):
        for n in range(1, 6):
            W = window(exp_symbol, k, n)
            for r in range(1, n + 1):
                for rows in combinations(range(n), r):
                    for cols in combinations(range(n), r):
                        v = det(submatrix(W, rows, cols))
                        dominated = all(k + rows[a] >= cols[a] for a in range(r))
                        if (v > 0) != dominated:
                            mismatch += 1
                        if v > 0:
                            positive += 1
    assert mismatch == 0, f"{mismatch} minors disagree with the dominance criterion"
    print(f"                positive exactly on the dominated selections "
          f"({positive} of {checked}), 0 mismatches  [OK]")

    # --- the contrast: a finite symbol fails eq:strict-rect ----------------
    #   Measured, not assumed.  `(1+t)^N` has coefficients `e_m` of `N` variables,
    #   so the transposed window is a Jacobi-Trudi determinant in the `e` basis and
    #   equals a Schur function of the *conjugate* rectangle -- `k` rows of length
    #   `n`.  It therefore vanishes exactly when `k > N`, in the shift and not in
    #   the size, which is what makes strictness at every window shape need a
    #   symbol with infinitely many roots.
    mismatch = 0
    for N in range(1, 6):
        d = binom_symbol(N)
        for k in range(0, 6):
            for n in range(1, 6):
                if (det(window(d, k, n)) == 0) != (k > N):
                    mismatch += 1
    assert mismatch == 0, f"{mismatch} finite-symbol windows disagree with k > N"
    print("contrast        (1+t)^N: det T_{n,k} = 0 exactly when k > N, "
          "N <= 5, k <= 5, n <= 5  [OK]")

    # --- the approximants converge -----------------------------------------
    #   binom(N,m)/N^m -> 1/m!, which is the limit the Lean proof takes to get
    #   the minors of e^t from the finite Polya-frequency case.
    for m in range(0, 6):
        approx = [Fraction(factorial(N), factorial(m) * factorial(N - m))
                  / Fraction(N) ** m for N in (100, 1000, 10000)]
        target = exp_symbol(m)
        errs = [abs(a - target) for a in approx]
        assert errs[0] >= errs[1] >= errs[2], f"not monotone at m={m}: {errs}"
        assert errs[2] < Fraction(1, 1000) * target or target == 0 or m == 0, \
            f"slow convergence at m={m}: {float(errs[2] / target)}"
    print("convergence     binom(N,m)/N^m -> 1/m! monotonically, m <= 5  [OK]")

    print("ALL PASS")


if __name__ == "__main__":
    main()
