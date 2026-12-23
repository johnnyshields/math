"""Degenerate staircase pencils in the projective-rigidity corollary.

cor:all-arrays-recovered states that the limiting measure determines "the zero
multiset of every P_{n,k}".  A staircase pencil can vanish identically, and an
identically zero polynomial has no zero multiset, so the quantifier "every" is
tested here against the symbols where the pencil degenerates.

For D(z) = 1 + z the coefficients are d_0 = d_1 = 1 and d_r = 0 for r >= 2, so
by eq:candD the first row of the (n,k) staircase matrix is c_{k}, ..., c_{k+n-1},
which vanishes entirely as soon as k >= 2.  The determinant is then zero for
every degree n, not merely at one (n, k).

Run: python3 verify_all_arrays_degenerate_pencil.py
"""

import sympy as sp

p = sp.symbols("p")


def coeffs_of_symbol(dvec, mmax):
    """c_0 = 1, c_m = p * d_m for m >= 1; d_m = 0 beyond the given list."""
    out = [sp.Integer(1)]
    for m in range(1, mmax + 1):
        d_m = dvec[m] if m < len(dvec) else 0
        out.append(p * sp.Integer(d_m))
    return out


def staircase_det(dvec, n, k):
    """cD_{n,k}(p) = det[c_{k+j-i}]_{i,j=0}^{n-1}, entries with index < 0 are 0."""
    c = coeffs_of_symbol(dvec, k + n + 2)
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            M[i, j] = c[idx] if 0 <= idx < len(c) else sp.Integer(0)
    return sp.expand(sp.det(M))


def main():
    # D(z) = 1 + z  ->  d = [1, 1, 0, 0, ...]
    d_1plusz = [1, 1]

    # The referee's explicit instance.
    D32 = staircase_det(d_1plusz, n=3, k=2)
    assert D32 == 0, f"expected the (3,2) pencil to vanish, got {D32}"
    print("D(z)=1+z:  cD_{3,2}(p) =", D32, " -> P_{3,2} == 0")

    # It is not an isolated (n, k): every k >= 2 degenerates at every degree n > k.
    degenerate = []
    for k in range(1, 6):
        for n in range(k + 1, k + 6):
            val = staircase_det(d_1plusz, n, k)
            if val == 0:
                degenerate.append((n, k))
            if k >= 2:
                assert val == 0, f"(n,k)=({n},{k}) expected 0, got {val}"
    print("D(z)=1+z:  pencil vanishes identically at (n,k) =", degenerate)

    # Rank one is the surviving case, and is genuinely nonzero: B_n(p) = 1 + n*p
    # is not the zero polynomial, so a zero multiset does exist there.
    for n in range(2, 6):
        val = staircase_det(d_1plusz, n, k=1)
        assert val != 0, f"rank one should survive at n={n}"
    print("D(z)=1+z:  rank one survives, cD_{n,1} =",
          [staircase_det(d_1plusz, n, 1) for n in range(2, 6)])

    # A second finite symbol, to show the phenomenon is not special to 1 + z:
    # D(z) = (1+z)^2 has d = [1, 2, 1] and degenerates for k >= 3.
    d_sq = [1, 2, 1]
    vanishing = [(n, k) for k in range(1, 5) for n in range(k + 1, k + 4)
                 if staircase_det(d_sq, n, k) == 0]
    print("D(z)=(1+z)^2:  vanishing (n,k) =", vanishing)
    assert all(k >= 3 for _, k in vanishing), "expected degeneracy only for k >= 3"

    # The measure side: 1 + z is the a=1, b=0, gamma=0 symbol, whose normalized
    # limit is the point mass at 0.  Two DIFFERENT such symbols cannot be told
    # apart by a zero multiset that does not exist, which is the point of the row.
    print("\nAll assertions passed.")


if __name__ == "__main__":
    main()
