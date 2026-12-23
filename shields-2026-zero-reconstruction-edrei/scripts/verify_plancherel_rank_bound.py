"""The rank bound R = max(a, b) at a Plancherel symbol.

subsec:setup-symbols sets a = #{i : alpha_i > 0}, b = #{j : beta_j > 0} and
R = max(a, b), calls the symbol rational exactly when gamma = 0 and R < infinity,
and then states that the restriction k < R is "vacuous for a nonrational symbol".

A pure Plancherel symbol D(z) = e^{gamma z} with gamma > 0 is nonrational and has
a = b = 0, hence R = 0.  For such a symbol "k < R" is satisfied by no k >= 1 at
all, so the restriction is not vacuous but unsatisfiable.  This script exhibits
the arithmetic at the smallest instance and checks the two consequences that the
text draws from R.

Run: python3 verify_plancherel_rank_bound.py
"""

import sympy as sp

p = sp.symbols("p")


def exp_symbol_coeffs(gamma, mmax):
    """d_n for D(z) = exp(gamma z):  d_n = gamma^n / n!."""
    return [sp.Rational(1, 1) * gamma**n / sp.factorial(n) for n in range(mmax + 1)]


def staircase_det(d, n, k):
    """cD_{n,k}(p) = det[c_{k+j-i}]_{i,j=0}^{n-1}, c_0 = 1, c_m = p*d_m (m >= 1)."""
    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d[m]

    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            M[i, j] = c(k + j - i)
    return sp.expand(sp.det(M))


def main():
    gamma = sp.Integer(1)          # D(z) = e^z
    d = exp_symbol_coeffs(gamma, 12)

    # a = b = 0 (no alpha_i, no beta_j), so R = max(a, b) = 0, while gamma > 0
    # makes the symbol nonrational.
    a = b = 0
    R = max(a, b)
    print(f"D(z) = e^z:  a = {a}, b = {b}, R = max(a,b) = {R}, gamma = {gamma} > 0 (nonrational)")

    # 1. "k < R is vacuous for a nonrational symbol" -- here it is UNSATISFIABLE.
    satisfying = [k for k in range(1, 6) if k < R]
    assert satisfying == [], "expected no k >= 1 to satisfy k < R"
    print(f"   k < R is satisfied by k in {satisfying} for k = 1..5 "
          f"-- unsatisfiable, not vacuous")

    # 2. "for k > R and n > b the pencil determinant vanishes identically".
    #    With R = 0 and b = 0 that predicts EVERY k >= 1, n >= 1 vanishes.
    #    The referee's instance is k = 1, n = 2.
    D21 = staircase_det(d, n=2, k=1)
    print(f"   cD_{{2,1}}(p) = {D21}")
    assert D21 != 0, "the (2,1) pencil should not vanish"
    assert sp.simplify(D21 - (p**2 - p / 2)) == 0, f"unexpected value {D21}"

    # and it is not a one-off: rank one is nonzero at every degree checked.
    vals = [staircase_det(d, n, 1) for n in range(2, 7)]
    assert all(v != 0 for v in vals), "rank one must survive for e^z"
    print("   rank one at n = 2..6:", vals)

    # 3. Contrast: a genuinely rational symbol, D(z) = 1 + z, has gamma = 0,
    #    a = 1, b = 0, R = 1, and there k > R does vanish -- so the beyond-hook
    #    statement is about the rational case and the defect is the quantifier
    #    "nonrational", not the hook law itself.
    d_rat = [sp.Integer(1), sp.Integer(1)] + [sp.Integer(0)] * 10
    assert staircase_det(d_rat, n=3, k=2) == 0
    print("D(z) = 1+z:  a = 1, b = 0, R = 1; cD_{3,2} = 0, consistent with k > R")

    print("\nAll assertions passed.")


if __name__ == "__main__":
    main()
