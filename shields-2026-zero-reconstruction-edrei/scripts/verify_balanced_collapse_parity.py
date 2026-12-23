"""The balanced terminal collapse, tested across the parity of R.

eq:balanced-collapse is introduced for "a rational symbol with a = b = R", with
no restriction on the parity of R, and asserts

    cD_{n,R}(p) = K_{A,C} (A_* + B_*)^{n-R} p^R (p - p_*)^{n-R},
    p_* = B_* / (A_* + B_*),
    K_{A,C} = prod_j beta_j^R A(-1/beta_j),  A_* = prod_i alpha_i,  B_* = prod_j beta_j.

This compares the two sides for D(z) = ((1+z)/(1-z))^R, which is rational with
a = b = R and all alpha_i = beta_j = 1, over R = 1, 2, 3, 4 and several degrees n.

Run: python3 verify_balanced_collapse_parity.py
"""

import sympy as sp

p, z = sp.symbols("p z")


def coeffs(R, mmax):
    """Taylor coefficients d_m of D(z) = ((1+z)/(1-z))^R."""
    D = ((1 + z) / (1 - z)) ** R
    ser = sp.series(D, z, 0, mmax + 1).removeO()
    poly = sp.Poly(sp.expand(ser), z)
    return [poly.coeff_monomial(z**m) for m in range(mmax + 1)]


def coeffs_expr(expr, mmax):
    """Taylor coefficients of an arbitrary rational symbol."""
    ser = sp.series(expr, z, 0, mmax + 1).removeO()
    poly = sp.Poly(sp.expand(ser), z)
    return [poly.coeff_monomial(z**m) for m in range(mmax + 1)]


def staircase_det(d, n, k):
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


def predicted(R, n):
    """RHS of eq:balanced-collapse for alpha_i = beta_j = 1, A(t) = (1-t)^R."""
    A_star = sp.Integer(1)          # prod alpha_i = 1
    B_star = sp.Integer(1)          # prod beta_j  = 1
    # K = prod_{j=1..b} beta_j^R * A(-1/beta_j) = prod_{j=1..R} A(-1) = (2^R)^R
    K = (sp.Integer(2) ** R) ** R
    p_star = B_star / (A_star + B_star)
    return sp.expand(K * (A_star + B_star) ** (n - R) * p**R * (p - p_star) ** (n - R))


def main():
    rows = []
    for R in (1, 2, 3, 4):
        d = coeffs(R, 3 * R + 8)
        for n in range(R + 1, R + 4):
            lhs = staircase_det(d, n, R)
            rhs = predicted(R, n)
            ok = sp.simplify(lhs - rhs) == 0
            rows.append((R, n, ok, lhs, rhs))
            print(f"R={R} n={n}  {'MATCH ' if ok else 'FAIL  '}"
                  f"lhs={sp.factor(lhs)}   rhs={sp.factor(rhs)}")

    odd_ok = all(ok for R, n, ok, _, _ in rows if R % 2 == 1)
    even_ok = [ok for R, n, ok, _, _ in rows if R % 2 == 0]

    print()
    print("odd  R: all match      ->", odd_ok)
    print("even R: match flags    ->", even_ok)

    assert odd_ok, "the identity is expected to hold for odd R"
    assert not any(even_ok), "every even-R case is expected to FAIL"

    # The specific instance the referee gave.
    d2 = coeffs(2, 12)
    lhs32 = staircase_det(d2, 3, 2)
    assert lhs32 == 16 * p**2, f"expected 16*p**2, got {lhs32}"
    assert sp.expand(predicted(2, 3)) == sp.expand(32 * p**2 * (p - sp.Rational(1, 2)))
    print("\nR=2, n=3:  actual cD_{3,2} =", lhs32,
          " predicted =", sp.factor(predicted(2, 3)))

    # The alpha_i = beta_j = 1 family above is degenerate: its even-R terminal
    # staircase is a pure monomial, so it has no nonstructural zero anywhere.
    # That is NOT the general even-R picture, and reading it as one overstates
    # the case.  With distinct parameters the nonstructural zeros are present
    # and sit OUTSIDE [0,1], which is what thm:transfer states for even k and
    # what cor:atomic-compactification records.
    a1, a2, b1, b2 = 2, 3, 1, 4
    D = ((1 + a1 * z) * (1 + a2 * z)) / ((1 - b1 * z) * (1 - b2 * z))
    dd = coeffs_expr(D, 14)
    for n in (3, 4):
        val = staircase_det(dd, n, 2)
        P = sp.expand(sp.cancel(val / p**2))
        roots = sp.roots(sp.Poly(P, p))
        print(f"distinct-parameter balanced R=2, n={n}: "
              f"cD = {sp.factor(val)}, P = {sp.factor(P)}, roots = {roots}")
        assert roots, "expected a nonstructural zero with distinct parameters"
        for r in roots:
            assert not (0 <= sp.re(r) <= 1), f"root {r} should lie outside [0,1]"
    print("           so for even R the correct statement is 'no nonstructural"
          " zero IN [0,1]', not 'none at all'.")

    print("\nAll assertions passed.")


if __name__ == "__main__":
    main()
