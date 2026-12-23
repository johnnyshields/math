"""Paper §3 `thm:odd-staircase` and §7 `cor:staircase-critical-positive`, as an equivalence.

`cor:staircase-critical-positive` derives `D_{n,k}(p_r) > 0` from the edge separation
`rho^{(k)}_{n,1} < p_r`.  On a strict Sturm array the implication runs both ways, and
this script checks the finite content of that converse on two Polya-frequency symbols:

  (F)  at one level, all parameter zeros of `P_{n,k}` below `p`  ==>  `P_{n,k}(p) > 0`;

  (S)  one step of interlacing: all zeros of `P_{n,k}` below `p` together with
       `P_{n+1,k}(p) > 0` forces all zeros of `P_{n+1,k}` below `p`;

  (G)  the sign law behind both: `sgn P_{n,k}(p) = (-1)^{#{zeros above p}}`;

  (E)  the sharp contrapositive: at the *smallest* level `n_0` carrying a zero at or
       above `p`, positivity already fails, `P_{n_0,k}(p) < 0`.

(E) is what makes the equivalence bite.  Were positivity to survive at that level, the
edge hypothesis of `main_endpoint_pos` would be strictly stronger than the conclusion it
is used to prove; (E) says it is not, so no argument from the Sturm structure alone can
discharge it and the analytic identification of the edge in §7 is doing real work.

Everything is exact.  Zeros are counted by Sturm's theorem over the rationals
(`sympy.count_roots`) rather than located numerically, so no tolerance enters and no
root-finder can mislocate a zero near an endpoint.

Model conventions are those of `verify_toeplitz_sturm.py`:
  f(-t) = sum_{n>=0} d_n t^n,  d_0 = 1,  c_0(p) = 1,  c_i(p) = p d_i (i>=1),
  F_p = 1/(1-p+p f) = sum_n B_n(p) t^n,  B_n = sum_{i=1}^n (-1)^{i+1} c_i B_{n-i},
  D_{n,k}(p) = det[B_{n-i+j}(p)]_{i,j=1}^k,  P_{n,k} = D_{n,k}/p^k,  k odd.
"""

import sympy as sp

p = sp.Symbol("p")


def cosine_coeff(n):
    """f(t) = cos(2 sqrt t): d_n = 1/(2n)!."""
    return sp.Rational(1, sp.factorial(2 * n))


def bessel_coeff(n):
    """f(t) = J_0(2 sqrt t): d_n = 1/(n!)^2."""
    return sp.Rational(1, sp.factorial(n) ** 2)


def pencil_coeffs(d, nmax):
    """B_0..B_nmax of the reciprocal pencil, as polynomials in p."""
    B = [sp.Integer(1)]
    for n in range(1, nmax + 1):
        acc = sp.Integer(0)
        for i in range(1, n + 1):
            acc += (-1) ** (i + 1) * p * d(i) * B[n - i]
        B.append(sp.expand(acc))
    return B


def staircase_reduced(B, k, n):
    """P_{n,k} = D_{n,k}/p^k, with the convention B_m = 0 for m < 0."""
    M = sp.Matrix(
        k,
        k,
        lambda i, j: sp.Integer(0) if n - (i + 1) + (j + 1) < 0 else B[n - i + j],
    )
    D = sp.expand(M.det())
    quo, rem = sp.div(sp.Poly(D, p), sp.Poly(p**k, p))
    assert rem.is_zero, ("p^k does not divide D_{n,k}", k, n)
    return quo


def zeros_above(P, q):
    """Number of real zeros of P in (q, 1], by Sturm's theorem.  Exact."""
    return P.count_roots(q, 1)


def check_symbol(name, d, k, nmax, grid):
    B = pencil_coeffs(d, nmax + 1 + k)
    P = {n: staircase_reduced(B, k, n) for n in range(k, nmax + 2)}

    # `thm:odd-staircase`: degree n-k, and n-k zeros, all inside (0,1).
    for n in range(k, nmax + 2):
        assert P[n].degree() == n - k, ("degree", name, k, n, P[n].degree())
        assert P[n].count_roots(0, 1) == n - k, ("zeros in (0,1)", name, k, n)
        assert P[n].count_roots(-sp.oo, 0) == 0, ("zero at or below 0", name, k, n)
        assert P[n].count_roots(1, sp.oo) == 0, ("zero at or above 1", name, k, n)
    print(f"PASS: {name} k={k}: deg P_{{n,k}} = n-k and all n-k zeros lie in (0,1), "
          f"n = {k}..{nmax + 1}")

    checked_G = checked_F = checked_S = 0
    nontrivial_S = 0
    for q in grid:
        counts = {}
        for n in range(k, nmax + 2):
            val = P[n].eval(q)
            assert val != 0, ("grid point is a zero of P_{n,k}", name, k, n, q)
            counts[n] = zeros_above(P[n], q)

            # (G) the sign law `gapSign`.
            expected = 1 if counts[n] % 2 == 0 else -1
            assert sp.sign(val) == expected, ("sign law", name, k, n, q, counts[n])
            checked_G += 1

            # (F) confinement at one level forces positivity there.
            if counts[n] == 0:
                assert val > 0, ("forward direction", name, k, n, q)
                checked_F += 1

        # (S) the induction step of `SturmArray.roots_lt_of_eval_pos`.
        for n in range(k, nmax + 1):
            if counts[n] == 0 and P[n + 1].eval(q) > 0:
                assert counts[n + 1] == 0, ("induction step", name, k, n, q)
                checked_S += 1
                if n - k >= 1:
                    nontrivial_S += 1

        # (E) positivity fails already at the first level carrying a high zero.
        high = [n for n in range(k, nmax + 2) if counts[n] > 0]
        if high:
            n0 = min(high)
            assert P[n0].eval(q) < 0, ("first failure is not negative", name, k, n0, q)
            if n0 > k:
                assert counts[n0 - 1] == 0, ("first failure is not the first", name, k, n0, q)

    print(f"PASS: {name} k={k}: sign law at {checked_G} (n,p) pairs; forward direction at "
          f"{checked_F}; induction step at {checked_S} ({nontrivial_S} of them with "
          f"P_{{n,k}} nonconstant)")
    print(f"PASS: {name} k={k}: at every grid point admitting a zero at or above p, the "
          f"smallest such level already has P_{{n,k}}(p) < 0")
    assert nontrivial_S > 0, ("induction step never exercised nonvacuously", name, k)


# A grid of rationals in (0,1).  Denominator 37 keeps every point clear of the zeros,
# which are algebraic of degree n-k and never rational at these levels; the assert on
# `val != 0` is what enforces that rather than an assumption.
GRID = [sp.Rational(j, 37) for j in range(1, 37)]

check_symbol("cosine", cosine_coeff, 1, 7, GRID)
check_symbol("cosine", cosine_coeff, 3, 9, GRID)
check_symbol("Bessel", bessel_coeff, 1, 7, GRID)
check_symbol("Bessel", bessel_coeff, 3, 9, GRID)

print("ALL PASS")
