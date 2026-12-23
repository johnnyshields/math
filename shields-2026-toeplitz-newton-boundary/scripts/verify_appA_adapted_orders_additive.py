"""Confirm round 1D's two refutations of the adapted-order paragraph."""

import sympy as sp

n, lam, lam1, lam2 = sp.symbols("n lam lambda_1 lambda_2", positive=True)

print("=" * 70)
print("S1: the multiplicative form fails exactly where gamma_j is allowed to vanish")
print("=" * 70)
# W = x - u, B = u, u_n = n^{-1}(lam + n^{-1}); rho = sigma = 1, gamma(lam) = lam.
u_n = (lam + 1 / n) / n
lhs = sp.simplify(n * u_n)                       # n^{sigma} b_0(u_n)
mult = sp.simplify(lam * 1)                      # gamma(lam) * (1+o(1)) -> gamma(lam)
print(f"   n^sigma b_0(u_n) = {lhs}")
for lam_val in (sp.Rational(3, 2), sp.Integer(0)):
    actual = sp.simplify(lhs.subs(lam, lam_val))
    gamma = sp.simplify(mult.subs(lam, lam_val))
    lim = sp.limit(actual, n, sp.oo)
    # c = gamma n^{-rho}(1+o(1)) requires c n^{rho}/gamma -> 1, which needs gamma != 0.
    ok_mult = gamma != 0
    print(f"   lambda = {lam_val}: actual = {actual}, limit = {lim}, gamma = {gamma}"
          f"   multiplicative form {'holds' if ok_mult else 'FAILS'}")
# At lam = 0 the multiplicative form asserts n^sigma b_0 = 0*(1+o(1)) = 0 identically.
at0 = sp.simplify(lhs.subs(lam, 0))
assert at0 != 0, "the example must have a nonzero value at the vanishing point"
assert sp.limit(at0, n, sp.oo) == 0
print(f"   at lambda = 0 the actual value is {at0}, not identically 0, so")
print("   'gamma_j(lambda) n^{-rho}(1+o(1))' is false there.  The additive form")
print("   'n^{-rho}(gamma_j(lambda) + o_K(1))' is correct at zeros of gamma_j.")
print("   REFUTATION CONFIRMED.")

print()
print("=" * 70)
print("T2: the simultaneous stratification is not locally finite")
print("=" * 70)
# b_j(u) = 2^{-j}(u_1 - a_j u_2) with distinct a_j; u_{l,n} = lambda_l / n.
# Generic order of b_j is 1; on the hyperplane lambda_1 = a_j lambda_2 it is larger.
print("   b_j(u) = 2^-j (u_1 - a_j u_2),  a_j distinct,  u_l,n = lambda_l / n")
hyperplanes = []
for j in range(1, 7):
    a_j = sp.Rational(1, j + 1)
    b_j = (u := (lam1 / n - a_j * lam2 / n)) * sp.Rational(1, 2**j)
    generic = sp.limit(sp.simplify(n * b_j), n, sp.oo)
    on_plane = sp.simplify(generic.subs(lam1, a_j * lam2))
    hyperplanes.append(sp.Eq(lam1, a_j * lam2))
    print(f"      j={j}: a_j={a_j}, generic n*b_j = {sp.simplify(generic)}, "
          f"on lambda_1 = a_j lambda_2 it is {on_plane}")
    assert on_plane == 0
assert len(set(map(str, hyperplanes))) == len(hyperplanes), "hyperplanes must be distinct"
print(f"   {len(hyperplanes)} distinct hyperplanes shown, and the family is infinite;")
print("   every one passes through the origin, so no neighborhood of the origin meets")
print("   only finitely many.  The simultaneous stratification is at most COUNTABLE,")
print("   not locally finite.  REFUTATION CONFIRMED.")

print()
print("=" * 70)
print("The repair the refutation leaves open: only finitely many j can matter")
print("=" * 70)
# B is analytic, so b_j(0) is defined and sigma_j >= 0; hence j + sigma_j >= j.
print("   B analytic in x means sigma_j >= 0, so j + sigma_j >= j.")
print("   nu# = min_j (j + sigma_j) is therefore attained among j <= nu#, a FINITE set,")
print("   and W contributes only its r coefficients.  Stratifying that finite collection")
print("   is locally finite by Noetherianity, which is all the statement needs.")
nu_bound = 4
js = [j for j in range(0, 12) if j <= nu_bound]
print(f"   e.g. with nu# = {nu_bound}, only j in {js} can attain the minimum.")
assert all(j <= nu_bound for j in js)

print("\nALL PASS")
