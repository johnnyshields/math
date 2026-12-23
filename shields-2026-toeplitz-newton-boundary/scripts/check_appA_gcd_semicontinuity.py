"""Bezout comparison and upper semicontinuity of deg gcd (Appendix A, lem:appNF-effective-rank).

The proof of the converse of Lemma \\ref{lem:appNF-effective-rank} fixes the parameter
lambda^0 "in the dense open subset on which the generic value is attained", justified by
upper semicontinuity of deg gcd(H_lambda, P_lambda).  This script checks the two statements
that make that step elementary rather than analytic-geometric.

(1) The Bezout comparison.  With n = deg P and m = deg H, both nonzero,

        deg gcd(P, H) >= d
    <=> A*P + B*H = 0 for some (A, B) != 0 with deg A <= m - d and deg B <= n - d.

    The right-hand side is the vanishing of a determinantal condition on a FIXED
    finite-dimensional space: the linear map (A, B) |-> A*P + B*H in monomial bases is a
    Sylvester-type matrix whose entries are the coefficients of P and H.  So the locus
    {deg gcd >= d} is cut out by polynomial equations in the coefficients, and is closed for
    any family whose coefficients merely vary continuously.

(2) Openness of {r_eff >= k}, r_eff = deg P - deg gcd.  Sampled on a one-parameter family
    whose common factor appears only at isolated parameters, deg gcd jumps UP at the special
    points and is at its minimum on the complement -- so the set where r_eff is large is open,
    and its complement being dense forces it to be empty.  That is the whole content of
    "generically" in the lemma: the converse needs one point, not a dense open set.

Exact arithmetic throughout (sympy over QQ); no floating point.
"""

import itertools

import sympy as sp

x = sp.Symbol("x")


def coeffs(poly, var=x):
    """Coefficient list of ``poly``, index = degree, over QQ."""
    p = sp.Poly(poly, var)
    return list(reversed(p.all_coeffs()))


def syzygy_matrix(P, H, d):
    """Matrix of (A, B) |-> A*P + B*H with deg A <= m-d, deg B <= n-d, in monomial bases.

    Columns are u_0..u_a then v_0..v_b; rows are coefficient indices 0..(m+n-d).
    """
    cp, ch = coeffs(P), coeffs(H)
    n, m = len(cp) - 1, len(ch) - 1
    a, b = m - d, n - d
    assert a >= 0 and b >= 0
    nrows = m + n - d + 1
    cols = []
    for j in range(a + 1):
        cols.append([cp[i - j] if 0 <= i - j < len(cp) else 0 for i in range(nrows)])
    for j in range(b + 1):
        cols.append([ch[i - j] if 0 <= i - j < len(ch) else 0 for i in range(nrows)])
    return sp.Matrix(cols).T


def has_syzygy(P, H, d):
    """Is there a nonzero (A, B) with the degree bounds and A*P + B*H = 0?"""
    M = syzygy_matrix(P, H, d)
    return M.rank() < M.cols


def deg_gcd(P, H):
    return sp.Poly(sp.gcd(sp.Poly(P, x), sp.Poly(H, x)), x).degree()


# --------------------------------------------------------------------------------------
# (1) the Bezout comparison, on an exhaustive family of small pairs
# --------------------------------------------------------------------------------------

def check_bezout_comparison():
    """deg gcd(P,H) >= d  <=>  a nonzero syzygy with the stated degree bounds exists."""
    roots = [0, 1, 2, -1]
    tested = 0
    for rp in itertools.combinations_with_replacement(roots, 3):
        for rh in itertools.combinations_with_replacement(roots, 2):
            P = sp.expand(sp.prod([(x - r) for r in rp]))
            H = sp.expand(3 * sp.prod([(x - r) for r in rh]))
            n, m = sp.Poly(P, x).degree(), sp.Poly(H, x).degree()
            e = deg_gcd(P, H)
            for d in range(0, min(n, m) + 1):
                lhs = d <= e
                rhs = has_syzygy(P, H, d)
                assert lhs == rhs, (
                    f"Bezout comparison failed: P={P}, H={H}, d={d}, "
                    f"deg gcd={e}, syzygy={rhs}"
                )
                tested += 1
    return tested


# --------------------------------------------------------------------------------------
# (2) the closed locus and the open complement
# --------------------------------------------------------------------------------------

def check_locus_is_closed():
    """{deg gcd >= 1} is the zero locus of the resultant, hence closed and (here) finite.

    Family: P_lam = x^2 - 1 (fixed), H_lam = x - lam.  A common factor exists exactly at
    lam = +-1, and the resultant Res(P, H) = lam^2 - 1 cuts that locus out.
    """
    lam = sp.Symbol("lam")
    P = x**2 - 1
    H = x - lam
    res = sp.resultant(sp.Poly(P, x), sp.Poly(H, x))
    assert sp.expand(res - (lam**2 - 1)) == 0, f"unexpected resultant {sp.expand(res)}"
    bad = sorted(sp.solve(sp.Eq(res, 0), lam))
    assert bad == [-1, 1], f"exceptional set {bad}"

    # sampled: deg gcd is 1 exactly on the exceptional set, 0 elsewhere
    for value in [-3, -2, sp.Rational(-3, 2), -1, sp.Rational(-1, 2), 0,
                  sp.Rational(1, 2), 1, sp.Rational(3, 2), 2, 5]:
        e = deg_gcd(P, H.subs(lam, value))
        expected = 1 if value in bad else 0
        assert e == expected, f"deg gcd at lam={value} is {e}, expected {expected}"
    return bad


def check_reff_open_and_generic():
    """r_eff >= k is open, and "generically r_eff < k" would force r_eff < k everywhere.

    With r = deg P = 2, r_eff = 2 - deg gcd.  So r_eff >= 2 off {+-1} and r_eff = 1 on it.
    The set {r_eff >= 2} is the complement of a finite set, hence open and DENSE -- it is
    certainly not empty, which is exactly why 'J_2 == 0 on the stratum' fails here.  Its
    complement {r_eff < 2} = {+-1} is not dense, consistent with the lemma.
    """
    lam = sp.Symbol("lam")
    P = x**2 - 1
    H = x - lam
    r = sp.Poly(P, x).degree()

    def reff(value):
        return r - deg_gcd(P, H.subs(lam, value))

    # openness, sampled: at a point where r_eff = 2, a whole neighborhood has r_eff = 2
    center = sp.Rational(1, 3)
    for eps in [sp.Rational(1, 10), sp.Rational(1, 100), sp.Rational(-1, 50)]:
        assert reff(center + eps) == 2, f"r_eff dropped near lam={center}"
    # the exceptional points are where it drops, and they are isolated
    assert reff(1) == 1 and reff(-1) == 1
    for eps in [sp.Rational(1, 10), sp.Rational(-1, 10)]:
        assert reff(1 + eps) == 2, "r_eff failed to recover next to lam=1"

    # the minimum of deg gcd over the family is attained -- no semicontinuity needed to
    # produce a point where r_eff is maximal, which is all the converse consumes
    sample = [-3, -2, -1, 0, sp.Rational(1, 2), 1, 2, 5]
    mindeg = min(deg_gcd(P, H.subs(lam, v)) for v in sample)
    assert mindeg == 0
    witnesses = [v for v in sample if deg_gcd(P, H.subs(lam, v)) == mindeg]
    assert witnesses, "the generic value is attained nowhere"
    return witnesses


def check_semicontinuity_direction():
    """deg gcd only jumps UP at special parameters: it is upper, not lower, semicontinuous.

    Family: P_lam = x^2 - lam^2, H_lam = x^2 - 2*lam*x + lam^2 = (x-lam)^2.  For lam != 0 the
    gcd is x - lam (degree 1); at lam = 0 both are x^2 and the gcd has degree 2.
    """
    lam = sp.Symbol("lam")
    P = x**2 - lam**2
    H = (x - lam) ** 2
    at_zero = deg_gcd(P.subs(lam, 0), H.subs(lam, 0))
    assert at_zero == 2, f"deg gcd at lam=0 is {at_zero}"
    for v in [sp.Rational(1, 7), 1, -2, 5]:
        e = deg_gcd(P.subs(lam, v), H.subs(lam, v))
        assert e == 1, f"deg gcd at lam={v} is {e}"
        assert e <= at_zero, "deg gcd is not upper semicontinuous at lam=0"
    return at_zero


if __name__ == "__main__":
    count = check_bezout_comparison()
    print(f"Bezout comparison: {count} (pair, d) instances agree with deg gcd")

    bad = check_locus_is_closed()
    print(f"{{deg gcd >= 1}} = zero locus of Res = {bad}, closed")

    witnesses = check_reff_open_and_generic()
    print(f"{{r_eff >= 2}} open; generic value attained at lam in {witnesses[:3]} ...")

    top = check_semicontinuity_direction()
    print(f"deg gcd jumps up to {top} at the special parameter, down to 1 nearby")

    print("PASS")
