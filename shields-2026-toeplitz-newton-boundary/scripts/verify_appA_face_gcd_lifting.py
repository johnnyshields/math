r"""Paper appendix A (Finite Newton-face classification) -- rem:appNF-rank,
lem:appNF-termination case (B).

The witness behind "a common factor of the face polynomials need not lift to a
common factor of the analytic pair (B, W)", which is what makes case (B) of
lem:appNF-termination terminal with no reduction, and what leaves the surviving
lower-order contribution outside the profile list.  Exact sympy throughout.

(1) The witness:
        W = x^2 - u^2,   B = x - u + u^2,   x = z/n,  u = lambda/n.
    Both initial forms carry the factor x - u, yet B(u, u) = u^2 != 0, so no
    analytic factor is shared.  The exact local ratio is computed; the leading
    behavior at order n^1 comes from the *cross* term 1/(z + lambda), i.e. from
    the root the face gcd would have canceled.  Division by a common face
    factor is therefore a statement about the faces alone.

(2) The same witness shows the reduction cannot be run on the faces: dividing
    the faces by their gcd gives the pair (1, x + u), of packet degree 1, whose
    profile is not the limit of the true ratio.

(3) A second witness: P_lambda = (z - lambda)^2, H_lambda = z - lambda, k = 2.
    Here P is a perfect square for every lambda, so the stratum is nowhere
    square-free and r_eff = 1 < k = 2; and the face coefficients of P are the
    weighted-homogeneous sums (-2 lambda, lambda^2) of
    eq:appNF-face-coefficient rather than monomials.  Both are checked
    symbolically.
"""

import sympy as sp

x, u = sp.symbols("x u")
z, lam = sp.symbols("z lambda")          # complex parameters: not positive,
n = sp.symbols("n", positive=True)       # or sp.solve drops the pole z = -lambda

# ------------------------------------------- (1) the non-lifting gcd witness
W = x ** 2 - u ** 2
B = x - u + u ** 2

# initial forms at weight (x, u) -> (1, 1): lowest total degree
def initial_form(poly):
    p = sp.Poly(sp.expand(poly), x, u)
    d = min(sum(m) for m in p.monoms())
    return sp.expand(sum(c * x ** a * u ** b for (a, b), c in p.terms()
                         if a + b == d))


IW, IB = initial_form(W), initial_form(B)
g = sp.gcd(sp.Poly(IW, x, u), sp.Poly(IB, x, u)).as_expr()
assert sp.simplify(IW - (x - u) * (x + u)) == 0
assert sp.simplify(IB - (x - u)) == 0
assert sp.simplify(g - (x - u)) == 0, g
print("(1) initial forms:  in(W) =", IW, "  in(B) =", IB, "  gcd =", g)

# the face gcd does NOT lift: B does not vanish on the branch x = u of W
assert sp.simplify(B.subs(x, u)) == u ** 2
assert sp.simplify(sp.rem(sp.Poly(B, x), sp.Poly(x - u, x)).as_expr()) == u ** 2
print("    B|_{x=u} =", sp.simplify(B.subs(x, u)), "!= 0, so x - u is not an "
      "analytic factor of B")

ratio = sp.simplify((B / W).subs({x: z / n, u: lam / n}))
closed = n / (z + lam) + lam ** 2 / (z ** 2 - lam ** 2)
assert sp.simplify(sp.together(ratio - closed)) == 0, sp.simplify(ratio - closed)
print("    exact local ratio B/W =", sp.nsimplify(closed))
# the O(n) part is supported at z = -lambda, the root the face gcd cancels
lead = sp.limit(ratio / n, n, sp.oo)
assert sp.simplify(lead - 1 / (z + lam)) == 0, lead
print("    lim_{n->inf} (B/W)/n =", lead, " -- carried by the cross factor, not "
      "by the canceled root")

# --------------------------------------------- (2) reduced faces get it wrong
IWr, IBr = sp.simplify(IW / g), sp.simplify(IB / g)
assert sp.simplify(IWr - (x + u)) == 0 and sp.simplify(IBr - 1) == 0
red = sp.simplify((IBr / IWr).subs({x: z / n, u: lam / n}))
assert sp.simplify(red - n / (z + lam)) == 0
# reduced packet degree is 1, but the true ratio still has a pole at z = +lambda
poles = sp.solve(sp.denom(sp.together(ratio)), z)
assert set(poles) == {lam, -lam}, poles
print("(2) reduced faces (H, P) = (%s, %s), packet degree 1, single pole at "
      "z = -lambda;" % (IBr, IWr))
print("    the true ratio still has poles at z =", poles,
      "-- the second pole survives the face division")

# ----------------------------------------- (3) the non-square-free pair
P = (z - lam) ** 2
H = z - lam
assert sp.degree(sp.gcd(sp.Poly(P, z), sp.Poly(H, z)), z) == 1
r_eff = sp.degree(P, z) - sp.degree(sp.gcd(sp.Poly(P, z), sp.Poly(H, z)), z)
assert r_eff == 1 < 2, r_eff
# P is a perfect square for every lambda: discriminant vanishes identically
assert sp.simplify(sp.discriminant(sp.Poly(P, z))) == 0
assert sp.factor_list(P, z)[1][0][1] == 2
print("(3) P = %s has discriminant %s for every lambda, so the stratum is"
      % (sp.expand(P), sp.discriminant(sp.Poly(P, z))))
print("    nowhere square-free; counting with multiplicity, r_eff =",
      r_eff, "< k = 2")
# and its face coefficients are weighted-homogeneous sums, not monomials
coeffs = [sp.Poly(sp.expand(P), z).coeff_monomial(z ** j) for j in (0, 1)]
assert coeffs == [lam ** 2, -2 * lam], coeffs
print("    face coefficients c_0, c_1 =", coeffs,
      "-- weighted homogeneous of weights 2, 1")

print("\nall assertions passed")
