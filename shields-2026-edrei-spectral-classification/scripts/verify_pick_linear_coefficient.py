r"""Paper section 7 (Meromorphic exterior asymptotics) -- thm:Pick-Edrei,
eq:Pick-factorization.

The printed proof asserts the Donoghue representation

    "... is there of the form c_1 z + c_0 + sum_i r_i/(sigma_i - z) with c_1 > 0
     and r_i > 0 [Donoghue, Ch. II, pp. 19 and 26]"

but the theorem it is proving concludes \gamma \ge 0.  The strict inequality is
wrong, and the paper's own class supplies the counterexample.

Donoghue, *Monotone Matrix Functions and Analytic Continuation*, Grundlehren 207
(1974), verified against refs/Donoghue1974MonotoneMatrix.pdf:

  p. 20, Theorem I:  every Pick function has a unique representation
      phi(z) = alpha z + beta + int [1/(lambda - z) - lambda/(lambda^2+1)] dmu,
      "where alpha >= 0, beta is real, and dmu a positive Borel measure".
  p. 26:  for a Pick function real on an interval, "the function is of the form
      phi(z) = alpha z + beta + sum_i m_i/(lambda_i - z) where m_i > 0.  This
      also makes it clear that the poles are simple, with negative residues."
      -- positivity is asserted for the m_i, NOT for alpha.
  p. 19:  the alpha > 0 there belongs to the enumeration of a RATIONAL Pick
      function of degree N with a pole AT INFINITY -- "of course one of the poles
      may be at infinity, in which case the corresponding term in the rational
      function looks like alpha z with alpha > 0".  That is a case hypothesis,
      not a general conclusion: alpha > 0 iff infinity is a pole.

So the general bound is c_1 >= 0, exactly matching \gamma \ge 0 in the theorem's
own conclusion.  This script exhibits an f in the paper's class with c_1 = 0.

Witness: f(z) = (1-z)/(1+z), i.e. a = b = 1 and \gamma = 0 -- the Moebius
stratum the paper names in rem:Karlin-hook.  Then

    R(z) = -z f'(z)/f(z) = 2z/(1 - z^2),

which is a Pick function with c_1 = lim_{y->infty} R(iy)/(iy) = 0.

Also checks the reciprocal-summability step of the same proof, where the printed
argument differentiates the representation term by term: for a Schoenberg--Edrei
symbol every term of R'(0) is positive, so the partial sums are increasing and
bounded by R'(0), which is what makes the interchange legitimate.  Exact
symbolic arithmetic (sympy).
"""

import sympy as sp

z, y = sp.symbols('z y')


def main():
    print("=" * 72)
    print("(1) c_1 = 0 occurs inside the paper's own class")
    print("=" * 72)
    f = (1 - z) / (1 + z)                      # a = b = 1, gamma = 0
    R = sp.simplify(-z * sp.diff(f, z) / f)
    print("    f(z)      = %s   (gamma = 0, a = b = 1)" % f)
    print("    R(z)      = %s" % R)
    assert sp.simplify(R - 2 * z / (1 - z ** 2)) == 0, R

    # Pick property: Im R > 0 in the upper half-plane (lem:pick-rigidity)
    for pt in (sp.I, 2 * sp.I, sp.Rational(1, 2) + sp.I,
               -3 + sp.I / 4, sp.Rational(1, 10) * sp.I):
        val = sp.simplify(R.subs(z, pt))
        assert sp.im(val) > 0, ("Im R <= 0 in the UHP at z=%s" % pt, val)
    print("    [ok] Im R > 0 at 5 upper-half-plane points")

    # c_1 is the coefficient of the linear term: lim R(iy)/(iy)
    c1 = sp.limit(sp.simplify(R.subs(z, sp.I * y) / (sp.I * y)), y, sp.oo)
    print("    c_1 = lim_{y->oo} R(iy)/(iy) = %s" % c1)
    assert c1 == 0, ("expected c_1 = 0", c1)
    print("    [ok] c_1 = 0, so the printed 'c_1 > 0' is false on this symbol")

    # and gamma = 0 is exactly what eq:Pick-factorization gives back
    print("    the factorization eq:Pick-factorization for this f is")
    print("      f(z) = e^{-0*z} (1 - z/1)/(1 + z/1),  i.e. gamma = c_1 = 0")
    print("    [ok] consistent with the theorem's own conclusion gamma >= 0")

    print()
    print("=" * 72)
    print("(2) R(0) = 0 normalization and R'(0) = -f'(0)")
    print("=" * 72)
    assert sp.limit(R, z, 0) == 0, "R(0) must vanish"
    Rp0 = sp.diff(R, z).subs(z, 0)
    fp0 = sp.diff(f, z).subs(z, 0)
    print("    R(0)   = 0")
    print("    R'(0)  = %s ;  -f'(0) = %s" % (Rp0, -fp0))
    assert sp.simplify(Rp0 + fp0) == 0, (Rp0, fp0)
    print("    [ok] R'(0) = -f'(0), the identity the summability step uses")

    # the reciprocal sum: gamma + sum m_i/x_i + sum n_j/y_j = R'(0)
    tot = sp.Rational(0) + sp.Rational(1, 1) + sp.Rational(1, 1)   # gamma=0, x=1, y=1
    print("    gamma + sum m_i/x_i + sum n_j/y_j = %s = R'(0)" % tot)
    assert tot == Rp0, (tot, Rp0)
    print("    [ok] term-by-term value agrees; every term is positive, so the")
    print("         partial sums increase and are bounded by R'(0) -- which is")
    print("         what licenses the interchange the printed proof performs")
    print("         without comment")

    print()
    print("=" * 72)
    print("(3) a second witness with two factors, still c_1 = 0")
    print("=" * 72)
    g = ((1 - z / 2) * (1 - z / 5)) / ((1 + z / 3) * (1 + z / 7))
    Rg = sp.simplify(-z * sp.diff(g, z) / g)
    c1g = sp.limit(sp.simplify(Rg.subs(z, sp.I * y) / (sp.I * y)), y, sp.oo)
    assert c1g == 0, ("expected c_1 = 0", c1g)
    tot_g = sp.Rational(1, 2) + sp.Rational(1, 5) + sp.Rational(1, 3) + sp.Rational(1, 7)
    Rgp0 = sp.diff(Rg, z).subs(z, 0)
    assert sp.simplify(tot_g - Rgp0) == 0, (tot_g, Rgp0)
    print("    g(z) = (1-z/2)(1-z/5)/((1+z/3)(1+z/7)):  c_1 = %s, R'(0) = %s"
          % (c1g, Rgp0))
    print("    [ok] c_1 = 0 again; sum of reciprocals = R'(0) = %s" % tot_g)

    # gamma > 0 case: c_1 = gamma > 0, so the strict form is the special case
    print()
    print("    for comparison, f(z) = e^{-gamma z} (gamma > 0):")
    gam = sp.symbols('gamma', positive=True)
    h = sp.exp(-gam * z)
    Rh = sp.simplify(-z * sp.diff(h, z) / h)
    print("      R(z) = %s,  c_1 = %s > 0" % (Rh, sp.simplify(Rh / z)))
    assert sp.simplify(Rh - gam * z) == 0
    print("    [ok] c_1 > 0 exactly when the exponential factor is present,")
    print("         i.e. exactly when infinity is a pole of R -- Donoghue p. 19")

    print()
    print("=" * 72)
    print("VERDICT: the referee is right.  'c_1 > 0' in the proof of")
    print("  thm:Pick-Edrei must read 'c_1 >= 0'; Donoghue p. 20 Thm I and")
    print("  p. 26 both give alpha >= 0, and the paper's own Moebius stratum")
    print("  (gamma = 0, a = b = 1) has c_1 = 0.  The theorem's conclusion")
    print("  gamma >= 0 is unaffected -- only its stated justification.")
    print("=" * 72)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
