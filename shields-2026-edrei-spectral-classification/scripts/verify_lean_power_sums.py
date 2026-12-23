#!/usr/bin/env python3
"""Power sums of the rank-k zeros: the Newton bridge, and what it does not give.

Paper section: §8 (`sec:riesz`, `thm:riesz`, `eq:weak-exterior`) and Appendix A
(`prop:app-L1-rational`).  Lean file: `EdreiClass/PowerSums.lean`.

`EdreiClass/WeakLimit.lean` reduces `eq:weak-exterior` to convergence of the normalized power
sums (n-k)^{-1} sum_j (rho_j)^r of the rank-k zeros, because on a compact interval weak
convergence is equivalent to convergence of every moment.  This script checks the four
statements the Lean file then proves about those power sums, and refutes a fifth that looks
like the obvious next step and is false.

1. Newton's identities in the coefficients of the monic polynomial carrying the roots:

       p_r = -r c_{m-r} - sum_{0 < i < r} c_{m-i} p_{r-i},    c_j = coeff_j prod_j (X - rho_j).

   Every sign of the elementary-symmetric form cancels against Vieta's, which is what makes
   this usable.  Checked symbolically on indeterminate roots.

2. The same recursion on the moments of the empirical measure, i.e. after division by m.

3. That the recursion does NOT reduce moment convergence to convergence of normalized
   coefficients.  Two root families in [0,1] are exhibited whose coefficient ratios
   e_i / C(m,i) and e_i / m^i agree in the limit for every i, and whose normalized power sums
   p_r / m have different limits.  Any criterion of the form "the normalized coefficient
   sequences converge, hence so do the normalized power sums" is therefore false, whatever
   deterministic normalization of e_i is used: the two families are indistinguishable to it.

4. The two-point power sum used at the terminal rank, where `eq:terminal-general` puts every
   zero of P_{n,R} at one point.

5. The atomic split of `prop:app-L1-rational`: for r >= 1 the power sum over all n-k zeros of
   P_{n,k} is delta_1(n,k) plus the power sum over the m_{n,k} residual zeros, so the moment
   transfer between mu_{n,k} and nu_{n,k} is exact at every finite n.
"""

from fractions import Fraction
from math import comb, factorial

import sympy as sp


def elementary(roots):
    """e_0, ..., e_m of a list of roots, by expanding prod (1 + t rho_j)."""
    t = sp.Symbol("t")
    poly = sp.Poly(sp.prod([1 + t * r for r in roots]), t)
    return [sp.expand(poly.coeff_monomial(t**i)) for i in range(len(roots) + 1)]


def monic_coeffs(roots):
    """Coefficients c_0, ..., c_m of the monic prod (X - rho_j)."""
    x = sp.Symbol("x")
    poly = sp.Poly(sp.prod([x - r for r in roots]), x)
    return [sp.expand(poly.coeff_monomial(x**i)) for i in range(len(roots) + 1)]


def power_sum(roots, r):
    return sp.expand(sum(rho**r for rho in roots))


def check_newton_in_coefficients():
    """Statement 1: p_r = -r c_{m-r} - sum_{0<i<r} c_{m-i} p_{r-i}, symbolically."""
    for m in range(1, 7):
        roots = sp.symbols(f"r0:{m}")
        c = monic_coeffs(roots)
        for r in range(1, m + 1):
            lhs = power_sum(roots, r)
            rhs = -r * c[m - r] - sum(
                c[m - i] * power_sum(roots, r - i) for i in range(1, r)
            )
            assert sp.simplify(sp.expand(lhs - rhs)) == 0, (m, r)
    print("  [1] Newton in the monic coefficients: OK for m <= 6, all 1 <= r <= m")


def check_moment_recursion():
    """Statement 2: the same after division by m, which is the moment form."""
    for m in range(1, 6):
        roots = sp.symbols(f"r0:{m}")
        c = monic_coeffs(roots)
        for r in range(1, m + 1):
            lhs = sp.Rational(1, m) * power_sum(roots, r)
            rhs = sp.Rational(1, m) * (-r * c[m - r]) - sum(
                c[m - i] * (sp.Rational(1, m) * power_sum(roots, r - i))
                for i in range(1, r)
            )
            assert sp.simplify(sp.expand(lhs - rhs)) == 0, (m, r)
    print("  [2] moment form of the recursion: OK for m <= 5, all 1 <= r <= m")


def check_normalized_coefficients_do_not_decide():
    """Statement 3: the normalized-coefficient criterion is false.

    Family A_m: m roots all at 1/2.        e_i = C(m,i) 2^{-i}.
    Family B_m: m/2 roots at 1, m/2 at 0.  e_i = C(m/2, i).

    Both give e_i / C(m,i) -> 2^{-i} and e_i / m^i -> 1 / (i! 2^i) for every fixed i, while
    p_r / m tends to 2^{-r} for A and to 1/2 for B.
    """
    imax, rmax = 5, 5
    sizes = [2 * 10**e for e in range(1, 6)]

    for m in sizes:
        eA = [Fraction(comb(m, i), 2**i) for i in range(imax + 1)]
        eB = [Fraction(comb(m // 2, i)) for i in range(imax + 1)]
        # the exact elementary symmetric functions, cross-checked at small m
        if m <= 20:
            eA_sym = elementary([sp.Rational(1, 2)] * m)[: imax + 1]
            eB_sym = elementary([sp.Integer(1)] * (m // 2) + [sp.Integer(0)] * (m // 2))[
                : imax + 1
            ]
            for i in range(imax + 1):
                assert sp.Rational(eA[i].numerator, eA[i].denominator) == eA_sym[i]
                assert sp.Rational(eB[i].numerator, eB[i].denominator) == eB_sym[i]

    # binomial normalization: both ratios converge to 2^{-i}
    for i in range(1, imax + 1):
        target = Fraction(1, 2**i)
        for m in sizes:
            ratA = Fraction(comb(m, i), 2**i) / Fraction(comb(m, i))
            ratB = Fraction(comb(m // 2, i), comb(m, i))
            assert ratA == target, (i, m)
            gap = abs(ratB - target)
            assert gap < Fraction(4 * i * i, m), (i, m, gap)
        # the gap really does vanish
        far = Fraction(comb(sizes[-1] // 2, i), comb(sizes[-1], i)) - target
        near = Fraction(comb(sizes[0] // 2, i), comb(sizes[0], i)) - target
        assert abs(far) * 100 <= abs(near), (i, far, near)

    # m^i normalization: both ratios converge to 1 / (i! 2^i)
    for i in range(1, imax + 1):
        target = Fraction(1, factorial(i) * 2**i)
        for m in sizes:
            ratA = Fraction(comb(m, i), 2**i * m**i)
            ratB = Fraction(comb(m // 2, i), m**i)
            assert abs(ratA - target) < Fraction(4 * i * i, m), (i, m)
            assert abs(ratB - target) < Fraction(4 * i * i, m), (i, m)

    # sharper: e_i(A) / e_i(B) -> 1 for every fixed i, so NO deterministic normalization
    # e_i / c_{m,i} can separate the two families, whatever c_{m,i} is chosen to be
    for i in range(1, imax + 1):
        prev = None
        for m in sizes:
            ratio = Fraction(comb(m, i), 2**i) / Fraction(comb(m // 2, i))
            gap = abs(ratio - 1)
            assert gap < Fraction(4 * i * i, m), (i, m, gap)
            if prev is not None:
                assert gap <= prev, (i, m, gap, prev)
            prev = gap

    # yet the normalized power sums have different limits from r = 2 on
    for r in range(1, rmax + 1):
        limA, limB = Fraction(1, 2**r), Fraction(1, 2)
        for m in sizes:
            psA = Fraction(m, 2**r) / m
            psB = Fraction(m // 2, m)
            assert psA == limA, (r, m)
            assert psB == limB, (r, m)
        if r >= 2:
            assert limA != limB, r
    print(
        "  [3] the normalized-coefficient criterion is REFUTED: two families in [0,1] agree "
        "in every e_i/C(m,i) and e_i/m^i limit and differ in p_r/m for r >= 2"
    )


def check_two_point_power_sum():
    """Statement 4: sum_j rho_j^r = #{rho = x} x^r + (m - #{rho = x}) y^r."""
    x, y = sp.symbols("x y")
    for m in range(1, 8):
        for cx in range(m + 1):
            roots = [x] * cx + [y] * (m - cx)
            for r in range(0, 6):
                lhs = power_sum(roots, r)
                rhs = cx * x**r + (m - cx) * y**r
                assert sp.simplify(sp.expand(lhs - rhs)) == 0, (m, cx, r)
    print("  [4] two-point power sum: OK for m <= 7, all splits, r <= 5")


def check_atomic_split():
    """Statement 5: with c0 zeros, c1 ones and a residual family, for r >= 1

        sum over all roots of rho^r = c1 + sum over the residual roots of rho^r,

    and the moment of mu_{n,k} is theta_1(n) + omega(n) times the moment of nu_{n,k}.
    """
    for c0 in range(0, 4):
        for c1 in range(0, 4):
            for mres in range(1, 4):
                res = sp.symbols(f"s0:{mres}")
                roots = [sp.Integer(0)] * c0 + [sp.Integer(1)] * c1 + list(res)
                total = c0 + c1 + mres
                for r in range(1, 6):
                    lhs = power_sum(roots, r)
                    rhs = c1 + power_sum(res, r)
                    assert sp.simplify(sp.expand(lhs - rhs)) == 0, (c0, c1, mres, r)
                    # the moment form
                    mom_full = sp.Rational(1, total) * lhs
                    mom_res = sp.Rational(1, mres) * power_sum(res, r)
                    mixed = (
                        sp.Rational(c1, total)
                        + sp.Rational(mres, total) * mom_res
                    )
                    assert sp.simplify(sp.expand(mom_full - mixed)) == 0, (
                        c0,
                        c1,
                        mres,
                        r,
                    )
                # and at r = 0 the three masses sum to one
                assert (
                    sp.Rational(c0, total)
                    + sp.Rational(c1, total)
                    + sp.Rational(mres, total)
                    == 1
                )
    print("  [5] atomic split and moment transfer: OK for c0, c1 <= 3, mres <= 3, r <= 5")


def main():
    print("Power sums of the rank-k zeros (sec:riesz, prop:app-L1-rational)")
    check_newton_in_coefficients()
    check_moment_recursion()
    check_normalized_coefficients_do_not_decide()
    check_two_point_power_sum()
    check_atomic_split()
    print("PASS")


if __name__ == "__main__":
    main()
