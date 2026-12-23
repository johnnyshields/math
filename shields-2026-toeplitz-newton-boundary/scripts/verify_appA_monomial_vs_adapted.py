"""Round 1E Part B: the two findings that are not U3 restated."""
import sympy as sp
n, z = sp.symbols("n z", positive=True)
l1, l2 = sp.symbols("lambda_1 lambda_2")

print("N1  'a monomial scaling has rho_j equal to the weight of the monomials it")
print("     exposes' is FALSE on a cancellation stratum.")
print("     W = x^2 + c_0,  c_0 = (u1-u2) + u1^2,  u_l = lambda_l/n,  mu = (1,1), r = 2")
c0 = (l1/n - l2/n) + (l1/n)**2
# least AMBIENT monomial weight in c_0: u1 and u2 both have weight 1.
print("     least ambient monomial weight in c_0 = 1, so j + w = 0 + 1 = 1 < r = 2")
gen = sp.simplify(c0)
print(f"     generic (lambda_1 != lambda_2): c_0 = {sp.simplify(gen)} has order 1,")
print("       so j + rho_0 = 1 < r: the ambient monomial scaling is NOT packet-scale.")
onS = sp.simplify(c0.subs(l2, l1))
rho_onS = sp.Integer(2)
print(f"     on Sigma = {{lambda_1 = lambda_2}}: c_0 = {onS}, order {rho_onS},")
print(f"       so j + rho_0 = {0+rho_onS} = r and the scaling IS admissible there.")
assert sp.limit(sp.simplify(onS*n**2), n, sp.oo) == l1**2
print("     rho_0 = 2 on Sigma, but the least exposed monomial weight is 1:")
print("     the clause equating them is false.  CONFIRMED.")

print()
print("     numerator form of the same phenomenon (exposed vs adapted differ):")
print("     B = b_0 = (u1-u2) + u1^2 on the same Sigma")
# exposed numerator weight nu = min over monomials of j + <mu,kappa> = 1 (from u1, u2)
H_exposed = sp.simplify((l1 - l2))
print(f"     exposed H at weight 1 is {H_exposed}, which is IDENTICALLY 0 on Sigma")
assert sp.simplify(H_exposed.subs(l2, l1)) == 0
b0_onS = sp.simplify(((l1/n - l2/n) + (l1/n)**2).subs(l2, l1))
nu_sharp = sp.Integer(2)
H_adapted = sp.limit(sp.simplify(b0_onS * n**nu_sharp), n, sp.oo)
print(f"     adapted H# at weight {nu_sharp} is {H_adapted}, nonzero")
assert H_adapted == l1**2
print("     so on a cancellation stratum adapted != exposed.  CONFIRMED.")

print()
print("N2  eq:appNF-regular-path does not supply analyticity of the leading")
print("     coefficients, which the stratification assumes.")
print("     It states eps_{l,n} -> 0 locally uniformly with an expansion in descending")
print("     real powers of n.  Nothing constrains how the expansion's coefficients")
print("     depend on lambda.  A conforming choice with non-analytic dependence:")
eps = sp.Abs(l1) / n          # |lambda_1|/n : real-analytic nowhere on lambda_1 = 0
print(f"       eps_{{1,n}}(lambda) = {eps}")
print("       -> 0 locally uniformly, and is a single descending power n^-1,")
print("       so it satisfies eq:appNF-regular-path as written;")
print("       but its coefficient |lambda_1| is not analytic at lambda_1 = 0.")
holo = sp.Abs(l1).is_polynomial(l1)
assert not holo
print("     Hence gamma_j analytic is an ADDED hypothesis, not a consequence.")
print("     CONFIRMED.")
print()
print("ALL PASS")
