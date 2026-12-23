r"""Paper appendix B (Rational endpoint-order combinatorics) -- prop:app-L1-rational.

Scope of the fall-by-one step in the proof of prop:app-L1-rational.

The proof reaches the parameter where deg H_z drops, disposes of a != b by
noting that the parameter is then a structural endpoint z in {0,1} whose atom
prop:app-atomic-masses computes, and argues the remaining case:

    "Only a = b = R remains ...  There the degree falls by exactly one: a fall
     by two would force C_R A_{R-1} - C_{R-1} A_R = 0, whereas that determinant
     equals (-1)^{R-1}[ e_R(beta) e_{R-1}(alpha) + e_{R-1}(beta) e_R(alpha) ],
     a sum of positive terms since a = b."

With A(t) = prod_i (1 - alpha_i t) and C(t) = prod_j (1 + beta_j t) one has
A_m = (-1)^m e_m(alpha) and C_m = e_m(beta), so the identity is exact for every
(a,b).  The hypothesis is load-bearing for the *positivity*: e_m(beta) vanishes
for m > b, so at |a-b| >= 2 both bracket terms vanish, the determinant is zero,
and the degree falls by more than one -- by |a-b|, as the table below shows.
This script pins the scope from both sides, so that widening the claim back to
all (a,b) would fail here:

  * the displayed identity holds in every configuration;
  * where the bracket is nonzero the fall is exactly one;
  * the bracket vanishes exactly on |a-b| >= 2, and there the fall exceeds one;
  * every |a-b| <= 1 configuration, a = b included, has a nonzero bracket.

Degrees are read off the actual polynomial H_z = (1-z)C + zA at the drop
parameter, not inferred from the identity.  sympy exact rationals; no floats.
"""
import sympy as sp

z = sp.symbols('z')
t = sp.symbols('t')


def e(vals, m):
    """Elementary symmetric polynomial e_m."""
    if m == 0:
        return sp.Integer(1)
    if m > len(vals):
        return sp.Integer(0)
    return sp.expand(sp.symmetric_poly(m, vals))


def bracket(alphas, betas, R):
    """(-1)^{R-1} [ e_R(beta) e_{R-1}(alpha) + e_{R-1}(beta) e_R(alpha) ]."""
    return sp.expand((-1)**(R - 1) * (e(betas, R) * e(alphas, R - 1)
                                      + e(betas, R - 1) * e(alphas, R)))


def coeff_det(alphas, betas, R):
    """C_R A_{R-1} - C_{R-1} A_R, read off the actual polynomials."""
    A = sp.Poly(sp.expand(sp.prod([1 - a * t for a in alphas])), t)
    C = sp.Poly(sp.expand(sp.prod([1 + b * t for b in betas])), t)
    Am = lambda m: A.coeff_monomial(t**m) if m <= A.degree() else sp.Integer(0)
    Cm = lambda m: C.coeff_monomial(t**m) if m <= C.degree() else sp.Integer(0)
    return sp.expand(Cm(R) * Am(R - 1) - Cm(R - 1) * Am(R))


def degree_drop(alphas, betas):
    """R, the drop parameter z0, and deg H_{z0}."""
    A = sp.expand(sp.prod([1 - a * t for a in alphas]))
    C = sp.expand(sp.prod([1 + b * t for b in betas]))
    R = max(sp.Poly(A, t).degree(), sp.Poly(C, t).degree())
    H = sp.expand((1 - z) * C + z * A)
    lead = sp.expand(sp.Poly(H, t).coeff_monomial(t**R))
    sols = sp.solve(sp.Eq(lead, 0), z)
    if not sols:
        return R, None, None
    z0 = sols[0]
    H0 = sp.Poly(sp.expand(H.subs(z, z0)), t)
    return R, z0, H0.degree()


print("=" * 74)
print("prop:app-L1-rational: scope of 'the degree falls by exactly one'")
print("=" * 74)
print(f"{'(a,b)':>8} {'R':>3} {'bracket':>10} {'C_R A_{R-1}-C_{R-1} A_R':>24} "
      f"{'z0':>8} {'deg H_z0':>9} {'fall':>5}")

# Distinct positive rationals so no accidental coincidence drives the result.
POOL_A = [sp.Rational(1), sp.Rational(2), sp.Rational(3), sp.Rational(5)]
POOL_B = [sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 5),
          sp.Rational(1, 7)]

falls = {}
for a in range(1, 5):
    for b in range(0, 5):
        if a == 0 and b == 0:
            continue
        alphas, betas = POOL_A[:a], POOL_B[:b]
        R = max(a, b)
        br = bracket(alphas, betas, R)
        cd = coeff_det(alphas, betas, R)
        # the identity the proof asserts, checked exactly
        assert sp.simplify(br - cd) == 0, (a, b, br, cd)
        Rd, z0, degH = degree_drop(alphas, betas)
        assert Rd == R, (a, b, Rd, R)
        fall = None if degH is None else R - degH
        falls[(a, b)] = (br, fall)
        print(f"{str((a,b)):>8} {R:>3} {str(br):>10} {str(cd):>24} "
              f"{str(z0):>8} {str(degH):>9} {str(fall):>5}")

print()
print("-- the identity of the proof holds in every configuration: OK")

# The proof's own claim: bracket != 0 (a sum of positive terms) => fall == 1.
positive_bracket = {k: v for k, v in falls.items() if v[0] != 0}
zero_bracket = {k: v for k, v in falls.items() if v[0] == 0}

for k, (br, fall) in positive_bracket.items():
    assert fall == 1, (k, br, fall)
print(f"-- where the bracket is nonzero ({len(positive_bracket)} configs), "
      f"the fall is exactly one: OK")

# The scope defect: the bracket vanishes exactly when |a-b| >= 2, and there the
# fall exceeds one, so "a sum of positive terms" is not available.
assert zero_bracket, "expected configurations with a vanishing bracket"
for (a, b), (br, fall) in zero_bracket.items():
    assert abs(a - b) >= 2, ((a, b), br)
    assert br == 0
    if fall is not None:
        assert fall >= 2, ((a, b), fall)
print(f"-- the bracket vanishes in {len(zero_bracket)} configs, all with "
      f"|a-b| >= 2: {sorted(zero_bracket)}")

# And conversely every |a-b| <= 1 configuration has a nonzero bracket.
for (a, b), (br, fall) in falls.items():
    if abs(a - b) <= 1:
        assert br != 0, ((a, b), br)
print("-- every |a-b| <= 1 config has a nonzero bracket: OK")

# The named witness.
br31, fall31 = falls[(3, 1)]
assert br31 == 0, br31
assert fall31 == 2, fall31
print()
print("witness a=3, b=1, R=3:  e_3(beta) = e_2(beta) = 0, so the bracket is 0,")
print("                        deg H_{z0} = 1 = b, and the degree falls by 2.")
print()
print("CONCLUSION: the identity in the proof of prop:app-L1-rational is exact for")
print("            every (a,b), and 'a sum of positive terms' holds exactly on")
print("            |a-b| <= 1, which the proof's scope a = b = R satisfies.  For")
print("            |a-b| >= 2 the bracket vanishes and more than one root")
print("            escapes, but the parameter is then a structural endpoint")
print("            z in {0,1}, whose atom prop:app-atomic-masses computes.")
print()
print("PASS")
