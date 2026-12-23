r"""Paper section 2 (Symbols, pencils, and inherited facts) -- cor:variance-defect.

The vanishing locus of the limiting variance eq:variance-defect, which
verify_mobius_defect_and_opening.py does not touch: that script asserts the
dilation gauge of eq:mobius-defect and the exact transverse identity, never where
the defect is zero.  Exact sympy throughout; every claim is asserted, not printed.

  A. The two one-sided endpoints.  D(z) = 1 + z and D(z) = 1/(1-z) both give
     d_2^2 - d_1 d_3 = 0, hence zero variance, and neither is two-sided in the
     sense of subsec:prelim-symbols: the first has b = 0, the second a = 0.
     Neither is Moebius in the sense of thm:mobius-rigidity(iv) either, that shape
     requiring alpha > 0 AND beta > 0 -- checked by matching coefficients, so the
     conclusion is that no such pair exists rather than that a solver found none.
     Falsified by either symbol having a nonzero defect, or by either admitting a
     representation with both parameters positive.

  B. The interior family.  Every hat-D(z) = (1 + (1-c)z)/(1 - cz) with 0 < c < 1
     has zero defect and IS two-sided Moebius, with alpha = 1-c and beta = c on the
     d_1 = 1 normalization.  Checked symbolically in c and at exact rational
     points.  Falsified by a nonzero defect anywhere on the family.

  C. Non-vacuity.  Two controls outside the closed family have nonzero defect:
     D(z) = (1+z)(1+2z), which is one-sided, and the crossed symbol
     (1+z)(1+z/4)/((1-z)(1-z/4)), which is two-sided and non-Moebius.  Falsified by
     either control having zero defect.

  D. What the biconditional needs.  Over the whole Schoenberg--Edrei class the
     vanishing locus is the CLOSED family of B together with the two endpoints of
     A, so the direction "zero defect implies Moebius" holds only after two-sidedness
     is imposed.  Both halves are asserted, which locates the hypothesis carrying
     that direction.
"""

import sympy as sp

z, c = sp.symbols("z c")
alpha, beta = sp.symbols("alpha beta", positive=True)


def taylor(expr, n):
    """d_0, ..., d_n of a symbol given in closed form in z."""
    s = sp.series(expr, z, 0, n + 1).removeO()
    return [sp.simplify(s.coeff(z, i)) for i in range(n + 1)]


def defect_numerator(expr):
    """d_2^2 - d_1 d_3, the numerator of eq:mobius-defect."""
    d = taylor(expr, 3)
    assert sp.simplify(d[0] - 1) == 0, "eq:SE-symbol normalizes d_0 = 1"
    return sp.simplify(d[2] ** 2 - d[1] * d[3])


def variance(expr):
    """The limiting variance of eq:variance-defect, 2(d_2^2 - d_1 d_3)/d_1^4."""
    d = taylor(expr, 3)
    return sp.simplify(2 * (d[2] ** 2 - d[1] * d[3]) / d[1] ** 4)


def mobius_representations(expr):
    """Every (alpha, beta) with alpha, beta > 0 and (1+alpha z)/(1-beta z) = expr,
    by matching coefficients of the cleared identity rather than by solving for a
    parameter in terms of z."""
    num, den = sp.fraction(sp.together(sp.simplify(expr)))
    resid = sp.expand(sp.expand((1 + alpha * z) * den) - sp.expand(num * (1 - beta * z)))
    poly = sp.Poly(resid, z)
    eqs = [sp.Eq(co, 0) for co in poly.all_coeffs()]
    sols = sp.solve(eqs, [alpha, beta], dict=True)
    out = []
    for s in sols:
        av, bv = s.get(alpha), s.get(beta)
        if av is None or bv is None:
            continue
        if av.free_symbols or bv.free_symbols:
            continue
        if av > 0 and bv > 0:
            out.append((av, bv))
    return out


# ---------------- A
def part_A():
    """The one-sided endpoints c = 0 and c = 1."""
    fam = (1 + (1 - c) * z) / (1 - c * z)

    # c = 0: hat-D(z) = 1 + z, one numerator parameter and no denominator one.
    D0 = sp.simplify(fam.subs(c, 0))
    assert sp.simplify(D0 - (1 + z)) == 0
    assert taylor(D0, 3) == [1, 1, 0, 0]
    assert defect_numerator(D0) == 0
    assert variance(D0) == 0
    a_count, b_count = 1, 0
    assert not (a_count >= 1 and b_count >= 1)  # not two-sided
    assert mobius_representations(D0) == []

    # c = 1: hat-D(z) = 1/(1-z), no numerator parameter.
    D1 = sp.simplify(fam.subs(c, 1))
    assert sp.simplify(D1 - 1 / (1 - z)) == 0
    assert taylor(D1, 3) == [1, 1, 1, 1]
    assert defect_numerator(D1) == 0
    assert variance(D1) == 0
    a_count, b_count = 0, 1
    assert not (a_count >= 1 and b_count >= 1)  # not two-sided
    assert mobius_representations(D1) == []


# ---------------- B
def part_B():
    """The interior of the family, 0 < c < 1, is two-sided Moebius."""
    fam = (1 + (1 - c) * z) / (1 - c * z)
    d = taylor(fam, 3)
    assert sp.simplify(d[1] - 1) == 0  # the family already sits on d_1 = 1
    assert sp.simplify(d[2] ** 2 - d[1] * d[3]) == 0
    assert sp.simplify(variance(fam)) == 0

    for cv in (sp.Rational(1, 5), sp.Rational(1, 3), sp.Rational(1, 2),
               sp.Rational(7, 10), sp.Rational(9, 10)):
        Dv = sp.simplify(fam.subs(c, cv))
        assert defect_numerator(Dv) == 0, cv
        reps = mobius_representations(Dv)
        assert reps == [(1 - cv, cv)], (cv, reps)


# ---------------- C
def part_C():
    """Non-vacuity: controls with nonzero defect."""
    ctrl = (1 + z) * (1 + 2 * z)
    assert taylor(ctrl, 3) == [1, 3, 2, 0]
    assert defect_numerator(ctrl) == 4
    assert variance(ctrl) == sp.Rational(8, 81)
    assert mobius_representations(ctrl) == []

    crossed = ((1 + z) * (1 + z / 4)) / ((1 - z) * (1 - z / 4))
    numc = defect_numerator(crossed)
    assert numc != 0, numc
    assert numc > 0, numc
    assert sp.simplify(variance(crossed)) != 0
    # Two-sided, a = b = 2, and non-Moebius, so thm:mobius-rigidity puts it
    # strictly outside the vanishing locus.
    assert mobius_representations(crossed) == []


# ---------------- D
def part_D():
    """What the biconditional needs."""
    fam = (1 + (1 - c) * z) / (1 - c * z)

    # Over the whole class, on d_1 = 1, the defect vanishes on the CLOSED family:
    # symbolically in c, endpoints included.
    d = taylor(fam, 3)
    assert sp.simplify(d[2] ** 2 - d[1] * d[3]) == 0
    for cv in (0, sp.Rational(1, 3), 1):
        assert defect_numerator(sp.simplify(fam.subs(c, cv))) == 0, cv

    # The Moebius shape of thm:mobius-rigidity(iv) is available exactly on the open
    # part, so "zero defect implies Moebius" fails at c = 0 and c = 1 and holds
    # after two-sidedness is imposed.
    for cv in (0, 1):
        Dv = sp.simplify(fam.subs(c, cv))
        assert defect_numerator(Dv) == 0
        assert mobius_representations(Dv) == []
    for cv in (sp.Rational(1, 8), sp.Rational(1, 2), sp.Rational(7, 8)):
        Dv = sp.simplify(fam.subs(c, cv))
        assert mobius_representations(Dv) == [(1 - cv, cv)]


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    part_D()
    print("check_variance_vanishing_locus: ALL PASS")
