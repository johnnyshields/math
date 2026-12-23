"""A regular Puiseux path whose leading parameter sits on a cancellation stratum.

The completeness statement of `prop:app-Newton-completeness` asserts that, along a
regular monomial or Puiseux scaling `eq:appNF-regular-path` keeping the whole packet on
the coefficient scale, the limiting denominator is an exposed pair of the family -- after
restriction to the analytic stratum on which the lower-weight coefficients vanish, via the
descent of `lem:appNF-termination`(A).

`eq:appNF-regular-path` admits

    u_{l,n} = n^{-mu_l} ( lambda_l + eps_{l,n} ),

with each eps_{l,n} carrying an asymptotic expansion in descending real powers of n.  A
path may therefore have its LEADING parameter on the locus where a face coefficient
cancels while a subleading term of the expansion moves transversally off that locus.  The
descent restricts to a component of the vanishing locus Z; such a path does not lie in Z.

This script exhibits one such path and measures the consequence.  Take tau = 1, B == 1 and

    W(x, u1, u2) = x^3 + u1 x^2 + (u1 - u2) x + u1 (u1 - u2),

so that W(x, 0, 0) = x^3 has a zero of exact order r = 3 at x = 0.  Along

    u1_n = lam/n,        u2_n = lam/n - lam/n^2,

both coordinates have weight mu = (1, 1) and leading parameters lambda_1 = lambda_2 = lam,
which lie on the cancellation locus {lambda_1 = lambda_2} of the coefficient of x.

What is checked, each as a failing assertion:

  (1) the normalized packet has an exact monic degree-3 limit, so the path does keep the
      complete packet on the coefficient scale;
  (2) the exposed face carried by the weight vector mu = (1, 1) in the coordinates
      (u1, u2) is z^3 + lambda_1 z^2, which is NOT that limit -- the limit carries two
      further monomials;
  (3) in the refined coordinates (u1, v) with v = u1 - u2, where the path has weight
      vector (1, 2), the exposed face DOES reproduce the limit exactly.

So the limit is an exposed face of the family read in refined coordinates, and is not the
face the weight vector of the original coordinates exposes.  The gap is between those two
readings: reaching the refined coordinates is a change of parameters along the path, not a
restriction to a subvariety, and the descent supplies only the latter.

A finite-n root computation is included so the symbolic identity is corroborated by the
actual zeros of the packet.
"""

import sympy as sp
import mpmath as mp

x, z, n, lam, u1, u2, v = sp.symbols("x z n lam u1 u2 v")

R = 3  # packet degree

# The analytic family.  W(x, 0, 0) = x^3: an isolated triple zero at the origin.
W = x**3 + u1 * x**2 + (u1 - u2) * x + u1 * (u1 - u2)

assert sp.simplify(W.subs({u1: 0, u2: 0})) == x**3, "W must degenerate to x^3 at u = 0"
assert sp.Poly(W, x).degree() == R, "W must be monic of degree r in x"
assert sp.simplify(sp.Poly(W, x).all_coeffs()[0]) == 1, "W must be monic in x"


def normalized_limit(path, weightless_var=z):
    """n^r W(z/n, path(n)), expanded and with n -> oo taken coefficientwise."""
    Wn = (n**R * W.subs({x: weightless_var / n, u1: path[0], u2: path[1]})).expand()
    poly = sp.Poly(sp.expand(Wn), weightless_var)
    out = 0
    for k, c in zip(range(poly.degree(), -1, -1), poly.all_coeffs()):
        out += sp.limit(sp.simplify(c), n, sp.oo) * weightless_var**k
    return sp.expand(out)


# ---------------------------------------------------------------- (1) packet scale
path = (lam / n, lam / n - lam / n**2)
limit_poly = normalized_limit(path)
expected_limit = z**3 + lam * z**2 + lam * z + lam**2

assert sp.simplify(limit_poly - expected_limit) == 0, (
    f"normalized limit is {limit_poly}, expected {expected_limit}"
)
assert sp.Poly(limit_poly, z).degree() == R, "the limit must have full degree r"
assert sp.Poly(limit_poly, z).all_coeffs()[0] == 1, "the limit must be monic"
print(f"(1) normalized packet limit  n^3 W(z/n, u_n) -> {limit_poly}")
print("    monic of degree 3: the complete packet stays on the coefficient scale.")


def exposed_face(poly_in_x, coords, mu, lambdas):
    """The face selected by weight vector mu: keep the monomials with j + <mu,kappa> = r.

    poly_in_x is a polynomial in x whose coefficients are polynomials in `coords`;
    `lambdas` are the leading parameters substituted for those coords.
    """
    P = sp.Poly(sp.expand(poly_in_x), x)
    face = 0
    for (j,), cj in zip(P.monoms(), P.coeffs()):
        cj_poly = sp.Poly(sp.expand(cj), *coords) if cj.free_symbols & set(coords) else None
        if cj_poly is None:
            # constant in the parameters: weight 0
            if j == R:
                face += cj * z**j
            continue
        for kappa, a in zip(cj_poly.monoms(), cj_poly.coeffs()):
            weight = sum(m * k for m, k in zip(mu, kappa))
            if j + weight == R:
                term = a
                for c_sym, k, l_sym in zip(coords, kappa, lambdas):
                    term *= l_sym**k
                face += term * z**j
    return sp.expand(face)


# ------------------------------------------- (2) the face exposed in the original coords
lam1, lam2 = sp.symbols("lambda_1 lambda_2")
face_orig = exposed_face(W, (u1, u2), (1, 1), (lam1, lam2))
face_orig_on_path = sp.expand(face_orig.subs({lam1: lam, lam2: lam}))

assert sp.simplify(face_orig - (z**3 + lam1 * z**2)) == 0, (
    f"face in (u1,u2) at mu=(1,1) is {face_orig}"
)
assert sp.simplify(face_orig_on_path - limit_poly) != 0, (
    "the original-coordinate face must NOT equal the limit, or there is no gap to report"
)
missing = sp.expand(limit_poly - face_orig_on_path)
assert sp.simplify(missing - (lam * z + lam**2)) == 0, f"missing part is {missing}"
print(f"(2) exposed face at mu=(1,1) in (u1,u2): {face_orig}")
print(f"    on the path this is {face_orig_on_path}, short of the limit by {missing}.")

# ------------------------------------------- (3) the face exposed in refined coordinates
# v = u1 - u2 has weight 2 along the path: v_n = lam/n^2.
W_refined = sp.expand(W.subs({u2: u1 - v}))
assert sp.simplify(W_refined - (x**3 + u1 * x**2 + v * x + u1 * v)) == 0

lam_v = sp.Symbol("lambda_v")
face_refined = exposed_face(W_refined, (u1, v), (1, 2), (lam1, lam_v))
face_refined_on_path = sp.expand(face_refined.subs({lam1: lam, lam_v: lam}))

assert sp.simplify(face_refined - (z**3 + lam1 * z**2 + lam_v * z + lam1 * lam_v)) == 0, (
    f"refined face is {face_refined}"
)
assert sp.simplify(face_refined_on_path - limit_poly) == 0, (
    "the refined-coordinate face must reproduce the limit exactly"
)
print(f"(3) exposed face at mu=(1,2) in (u1,v):  {face_refined}")
print(f"    on the path this is {face_refined_on_path} == the limit.")

# ------------------------------------------------------------ finite-n corroboration
mp.mp.dps = 40
lam_val = mp.mpf("0.7")
target = [mp.mpc(r) for r in mp.polyroots([1, lam_val, lam_val, lam_val**2], maxsteps=200)]
wrong = [mp.mpc(r) for r in mp.polyroots([1, lam_val, 0, 0], maxsteps=200, error=False)[0]] \
    if False else [mp.mpc(0), mp.mpc(0), mp.mpc(-lam_val)]


def packet_roots(N):
    a1 = lam_val / N
    a2 = lam_val / N - lam_val / N**2
    coeffs = [1, a1, a1 - a2, a1 * (a1 - a2)]  # W(x, u1_n, u2_n) in x
    return [mp.mpc(r) * N for r in mp.polyroots(coeffs, maxsteps=400)]  # z = n x


def matched_distance(roots, ref):
    used, tot = set(), mp.mpf(0)
    for r in roots:
        best, bi = None, None
        for i, s in enumerate(ref):
            if i in used:
                continue
            dd = abs(r - s)
            if best is None or dd < best:
                best, bi = dd, i
        used.add(bi)
        tot = max(tot, best)
    return tot


# --------------------------------- (3b) the recentering ambiguity does not close the gap
# `eq:appNF-translation` permits an optional recentering x = (z + alpha)/n, so the profile
# is fixed only up to z -> z + alpha.  If the limit were a translate of the
# original-coordinate face the gap would be cosmetic.  Compare the translation invariants
# of the depressed cubic: for z^3 + a z^2 + b z + c, putting z = w - a/3 gives
#   p = b - a^2/3,      q = 2a^3/27 - a b/3 + c,
# and (p, q) is a complete invariant of the translation class.
def depressed(poly):
    P = sp.Poly(poly, z)
    a, b, c = P.all_coeffs()[1], P.all_coeffs()[2], P.all_coeffs()[3]
    return sp.simplify(b - a**2 / 3), sp.simplify(2 * a**3 / 27 - a * b / 3 + c)


p_lim, q_lim = depressed(limit_poly)
p_face, q_face = depressed(face_orig_on_path)
assert sp.simplify(p_lim - (lam - lam**2 / 3)) == 0, f"p of the limit is {p_lim}"
assert sp.simplify(q_lim - (2 * lam**3 / 27 + 2 * lam**2 / 3)) == 0, f"q of the limit is {q_lim}"
assert sp.simplify(p_face - (-(lam**2) / 3)) == 0, f"p of the face is {p_face}"
assert sp.simplify(q_face - (2 * lam**3 / 27)) == 0, f"q of the face is {q_face}"
# The two classes coincide only at lam = 0, the undeformed point.
sols = sp.solve([sp.Eq(p_lim, p_face), sp.Eq(q_lim, q_face)], lam, dict=True)
assert sols == [{lam: sp.Integer(0)}] or all(s[lam] == 0 for s in sols), (
    f"limit and face must be translation-inequivalent for lam != 0; got {sols}"
)
print("(3b) depressed-cubic invariants (p,q):")
print(f"     limit {(p_lim, q_lim)}   face {(p_face, q_face)}")
print("     equal only at lam = 0, so no recentering carries one to the other.")

print("(4) finite-n scaled packet roots z = n x, max distance to each candidate:")
worst = mp.mpf(0)
for N in (10**3, 10**4, 10**5, 10**6):
    rts = packet_roots(N)
    d_true = matched_distance(rts, target)
    d_face = matched_distance(rts, wrong)
    print(f"    n=10^{len(str(N))-1}: to refined face {mp.nstr(d_true, 8):>14}"
          f"   to original face {mp.nstr(d_face, 8):>12}")
    assert d_true < d_face, "roots must sit on the refined face, not the original one"
    worst = max(worst, d_true)

# For this family the rescaling is EXACT at every finite n:
#   n^3 W(z/n, u1_n, u2_n) = z^3 + lam z^2 + lam z + lam^2   identically in n,
# because each monomial of W carries exactly the weight its coefficient supplies.  So the
# scaled packet roots do not merely converge to the refined face -- they lie on it for
# every n, and the residual below is root-solver noise rather than a rate.
assert worst < mp.mpf("1e-30"), f"scaled roots must lie on the refined face, got {worst}"
print("    the rescaling is exact in n: the scaled roots lie ON the refined face at")
print("    every n, and stay a fixed distance from the original-coordinate face.")

print("\nALL PASS")
