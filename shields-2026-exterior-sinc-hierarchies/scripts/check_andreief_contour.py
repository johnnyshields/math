#!/usr/bin/env python3
r"""Paper Section 6: the contour form of eq:andreief-staircase, checked against
quadrature.

`verify_exterior_cluster.py` (3) proves the algebra behind the identity
symbolically: Andreief's expansion and the two Vandermonde evaluations.  What
that route never touches is the *analytic* packaging — the constant
`(-1)^{k(k-1)/2} / (k! (2 pi i)^k)`, the orientation of the contours, and the
identification of `B_m` with a coefficient integral.  This script closes that
gap by evaluating both sides numerically:

    det[B_{n-i+j}]_{i,j=1}^k
      = (-1)^{k(k-1)/2} / (k! (2 pi i)^k)
        * oint...oint Delta(t)^2 prod_a G(t_a) t_a^{-n-k} dt_a,

    Delta(t) = prod_{a<b} (t_b - t_a),   |t_a| = rho,

with `B_m = (2 pi i)^{-1} oint G(z) z^{-m-1} dz` the `m`th Laurent coefficient.
The left side is computed from exact integer coefficients; the right side by the
`k`-fold trapezoidal rule in the angular variables, which converges
geometrically for an integrand analytic in an annulus.

The symbol is the rational Polya-frequency-type product
`G(t) = prod_i 1/(1 - a_i t)` on four distinct nodes, so that `B_m` is the
complete homogeneous symmetric polynomial `h_m(a)` and the staircase minors stay
nonzero up to `k = 4`; a two-node symbol makes every `k = 3` minor vanish and
turns the comparison vacuous.  Negative orders `n` are included: nothing in the
identity asks the coefficient sequence to be one-sided.

This is the statement formalized in `lean/ExtSinc/ContourAndreief.lean` as
`ExtSinc.det_staircase_eq_circleIntegralPow`.
"""

from itertools import product

import mpmath as mp

mp.mp.dps = 40

TOL = mp.mpf(10) ** (-12)

NODES = (2, 3, 5, 7)
RHO = mp.mpf(1) / 20  # below 1/7, so every pole of G sits outside the contour


def homogeneous(nodes, M):
    """Exact `h_0, ..., h_M` of `nodes`, the Taylor coefficients of the product."""
    coeffs = [1] + [0] * M
    for a in nodes:
        run = 0
        new = [0] * (M + 1)
        for m in range(M + 1):
            run = run * a + coeffs[m]
            new[m] = run
        coeffs = new
    return coeffs


def coefficient_table(nodes, lo, hi):
    """`B_m` for `lo <= m <= hi`; `B_m = 0` for `m < 0`, `G` being holomorphic at 0."""
    table = homogeneous(nodes, max(hi, 0))
    return {m: (table[m] if m >= 0 else 0) for m in range(lo, hi + 1)}


def det_exact(rows):
    """Exact integer determinant by Bareiss' fraction-free elimination."""
    k = len(rows)
    mat = [list(r) for r in rows]
    sign = 1
    prev = 1
    for c in range(k - 1):
        if mat[c][c] == 0:
            swap = next((r for r in range(c + 1, k) if mat[r][c] != 0), None)
            if swap is None:
                return 0
            mat[c], mat[swap] = mat[swap], mat[c]
            sign = -sign
        for r in range(c + 1, k):
            for cc in range(c + 1, k):
                mat[r][cc] = (mat[r][cc] * mat[c][c] - mat[r][c] * mat[c][cc]) // prev
            mat[r][c] = 0
        prev = mat[c][c]
    return sign * mat[k - 1][k - 1]


def staircase_minor(B, n, k):
    """det[B_{n-i+j}]_{i,j=0}^{k-1}, the paper's `D_{n,k}` for this symbol."""
    return det_exact([[B[n - i + j] for j in range(k)] for i in range(k)])


def symbol(t):
    G = mp.mpc(1)
    for a in NODES:
        G /= 1 - a * t
    return G


def contour_side(n, k, N):
    """The `k`-fold contour integral of eq:andreief-staircase, by trapezoidal rule.

    Parametrizing `t_c = rho e^{i theta_c}` turns `dt_c` into `i t_c dtheta_c`,
    so the `N`-point rule contributes `(2 pi / N)^k` times the grid sum of
    `Delta(t)^2 prod_c [ i t_c G(t_c) t_c^{-n-k} ]`.
    """
    nodes = [RHO * mp.expjpi(mp.mpf(2 * j) / N) for j in range(N)]
    weights = [mp.mpc(0, 1) * t * symbol(t) * t ** (-n - k) for t in nodes]
    total = mp.mpc(0)
    for idx in product(range(N), repeat=k):
        ts = [nodes[i] for i in idx]
        delta = mp.mpc(1)
        for p in range(k):
            for q in range(p + 1, k):
                delta *= ts[q] - ts[p]
        term = delta * delta
        for i in idx:
            term *= weights[i]
        total += term
    integral = total * (2 * mp.pi / N) ** k
    sign = (-1) ** ((k * (k - 1)) // 2)
    return sign * integral / (mp.factorial(k) * (2 * mp.pi * mp.mpc(0, 1)) ** k)


def coefficient_integral(m, N):
    """`B_m = (2 pi i)^{-1} oint G(z) z^{-m-1} dz`, the input the identity assumes."""
    total = mp.mpc(0)
    for j in range(N):
        t = RHO * mp.expjpi(mp.mpf(2 * j) / N)
        total += mp.mpc(0, 1) * t * symbol(t) * t ** (-m - 1)
    return total * (2 * mp.pi / N) / (2 * mp.pi * mp.mpc(0, 1))


def main():
    B = coefficient_table(NODES, -8, 16)

    print("=== coefficient integrals reproduce the Laurent coefficients ===")
    for m in (-2, -1, 0, 1, 4, 7):
        num = coefficient_integral(m, 128)
        err = abs(num - B[m])
        assert err < TOL, (m, num, B[m], err)
        print(f"  m={m:3d}: contour {mp.nstr(num.real, 12)}  exact {B[m]}"
              f"  |err| {mp.nstr(err, 3)}")

    print("=== eq:andreief-staircase, contour form ===")
    cases = [
        (1, 5, 128),
        (1, -1, 128),
        (2, 5, 64),
        (2, 6, 64),
        (2, -1, 64),
        (3, 6, 40),
        (3, 7, 40),
        (3, -1, 40),
    ]
    nonzero_seen = set()
    for k, n, N in cases:
        lhs = staircase_minor(B, n, k)
        rhs = contour_side(n, k, N)
        scale = max(mp.mpf(1), abs(mp.mpf(lhs)))
        assert abs(rhs.imag) < TOL * scale, (k, n, rhs)
        rel = abs(rhs.real - lhs) / scale
        assert rel < TOL, (k, n, lhs, rhs, rel)
        if lhs != 0:
            nonzero_seen.add(k)
        print(f"  k={k} n={n:3d} N={N:3d}: det {lhs}"
              f"  contour {mp.nstr(rhs.real, 18)}  rel {mp.nstr(rel, 3)}")
    assert {1, 2, 3} <= nonzero_seen, nonzero_seen
    print("  nonzero minors reached at every k in {1,2,3}: comparison is not vacuous")

    print("=== the sign and the 1/k! are load-bearing ===")
    # At k = 3 neither factor is 1: the sign is -1 and k! is 6.
    k, n, N = 3, 6, 40
    lhs = staircase_minor(B, n, k)
    assert lhs != 0, lhs
    rhs = contour_side(n, k, N)
    for label, wrong in (("without (-1)^{k(k-1)/2}", -rhs),
                         ("without 1/k!", rhs * mp.factorial(k))):
        assert abs(wrong.real - lhs) > abs(mp.mpf(lhs)) / 2, (label, wrong, lhs)
        print(f"  k={k}: {label} misses by {mp.nstr(abs(wrong.real - lhs), 6)}")

    print("ALL PASS: eq:andreief-staircase in contour form")


if __name__ == "__main__":
    main()
