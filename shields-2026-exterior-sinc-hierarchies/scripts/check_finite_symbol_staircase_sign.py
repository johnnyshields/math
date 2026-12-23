"""Finite Polya-frequency symbols do not give a positive staircase minor.

A finite symbol f(t) = prod_{v<N} (1 - t/x_v) with every x_v > 0 has the
elementary-symmetric coefficient sequence d_n = e_n(1/x_1, ..., 1/x_N), which is
the class the Lean statement quantified over.  The pencil

    F_p(t) = 1 / (1 - p h(t)),   h = 1 - f,   [t^j]h = (-1)^{j+1} d_j,

then has coefficients B_n(p) that CHANGE SIGN in n, because the denominator
1 - p h(t) acquires a complex-conjugate root pair as soon as N >= 2 and p is
small.  So

    D_{n,k}(p) = det[B_{n-i+j}(p)]   (paper eq:staircase-intro)

is not positive for an arbitrary p > 0 on this class, and the k = 1 case
D_{n,1}(p) = B_n(p) already exhibits it.

This is consistent with the paper: thm:odd-staircase puts n - k simple zeros of
P_{n,k} = D_{n,k}/p^k inside (0,1), so positivity holds only to the RIGHT of the
largest zero, which is what cor:staircase-critical-positive establishes at the
hard edge p_r.  Positivity for every p > 0 is a strictly stronger -- and false --
claim.

Run: python3 check_finite_symbol_staircase_sign.py
"""

from itertools import combinations

from mpmath import mp, mpf, matrix, det, sqrt

mp.dps = 40


def elementary_symmetric(vals, n):
    """e_n of the given list."""
    if n == 0:
        return mpf(1)
    if n > len(vals):
        return mpf(0)
    return sum(
        (lambda c: c[0] * c[1] if len(c) == 2 else _prod(c))(combo)
        for combo in combinations(vals, n)
    )


def _prod(xs):
    out = mpf(1)
    for x in xs:
        out *= x
    return out


def symbol_coeffs(xs, upto):
    """d_n = e_n(1/x_1, ..., 1/x_N) for n = 0..upto."""
    recips = [mpf(1) / mpf(x) for x in xs]
    return [
        sum(_prod(c) for c in combinations(recips, n)) if n <= len(recips) else mpf(0)
        for n in range(upto + 1)
    ]


def pencil_coeffs(d, p, upto):
    """B_n(p) from (1 - p h) F = 1, with [t^j]h = (-1)^{j+1} d_j, [t^0]h = 0."""
    h = [mpf(0)] + [mpf(-1) ** (j + 1) * d[j] for j in range(1, upto + 1)]
    B = [mpf(1)]
    for n in range(1, upto + 1):
        B.append(p * sum(h[j] * B[n - j] for j in range(1, n + 1)))
    return B


def staircase_minor(B, k, n):
    """D_{n,k} = det[B_{n-i+j}], i,j = 0..k-1, with B_m = 0 for m < 0."""
    M = matrix(k, k)
    for i in range(k):
        for j in range(k):
            m = n - i + j
            M[i, j] = B[m] if 0 <= m < len(B) else mpf(0)
    return det(M)


def main():
    # A double zero at x = 1: f(t) = (1 - t)^2, so d = (1, 2, 1, 0, 0, ...).
    xs = [1, 1]
    upto = 12
    d = symbol_coeffs(xs, upto)
    assert [d[0], d[1], d[2], d[3]] == [1, 2, 1, 0], d[:4]

    p = mpf(1) / 2
    B = pencil_coeffs(d, p, upto)

    # Closed form: 1 - p h = 1 - 2 p t + p t^2, roots 1 +- i at p = 1/2, so the
    # B_n oscillate with modulus p^{-n/2} = 2^{n/2}.  Check the first sign flip.
    assert B[0] == 1, B[0]
    assert B[1] == p * 2 * d[1] / 2, B[1]
    assert B[4] < 0, ("B_4 should be negative", B[4])

    # k = 1: the staircase minor IS the pencil coefficient, so it is negative.
    D41 = staircase_minor(B, 1, 4)
    assert D41 == B[4], (D41, B[4])
    assert D41 < 0, ("D_{4,1}(1/2) must be negative", D41)

    # The root moduli confirm the mechanism: a conjugate pair off the real axis.
    disc = 4 * p * p - 4 * p
    assert disc < 0, disc
    modulus_sq = mpf(1) / p
    assert abs(modulus_sq - 2) < mpf(10) ** (-30), modulus_sq

    # Odd k = 3 fails too, and more sharply: with only N = 2 zeros the pencil
    # denominator has degree 2, so (B_n) obeys a two-term recurrence and every
    # 3x3 staircase minor vanishes identically.  Zero is not positive either.
    minors3 = {n: staircase_minor(B, 3, n) for n in range(3, upto - 3)}
    assert all(abs(v) < mpf(10) ** (-30) for v in minors3.values()), minors3

    # And it is not an artifact of the repeated zero: two distinct zeros also fail.
    d2 = symbol_coeffs([1, 3], upto)
    B2 = pencil_coeffs(d2, mpf(1) / 5, upto)
    assert any(B2[n] < 0 for n in range(len(B2))), B2

    print("staircase minors on finite PF symbols are not positive:")
    print(f"  d = e_n(1/x) for x = {xs}:  B_4(1/2) = {B[4]}")
    print(f"  D_(4,1)(1/2) = {D41}  (negative)")
    print(f"  D_(n,3)(1/2) = 0 for n in {sorted(minors3)}  (rank 2 symbol)")
    print("ALL PASS")


if __name__ == "__main__":
    main()
