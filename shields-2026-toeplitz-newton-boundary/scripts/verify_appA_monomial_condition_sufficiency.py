"""Round 1F: is the V2 condition necessary, or only sufficient?"""
import sympy as sp
n, z = sp.symbols("n z", positive=True)
l1, l2 = sp.symbols("lambda_1 lambda_2")

print("lane3 witness: B = x + (u1 - u2),  u_i = lambda_i/n,  mu = (1,1)")
# b_1 = 1 (sigma_1 = 0, weight 0); b_0 = u1 - u2 (weight 1)
nu_amb = min(1+0, 0+1)
H_exposed = z + (l1 - l2)
print(f"   ambient nu = {nu_amb}, exposed H = {H_exposed}")
print("   on Sigma = {lambda_1 = lambda_2}:")
H_restricted = sp.simplify(H_exposed.subs(l2, l1))
print(f"      the exposed H restricted is {H_restricted}")
# adapted: on Sigma the path has u1 - u2 identically 0, so sigma_0 = infinity
nu_sharp = 1
H_adapted = z          # only b_1 = 1 carries a finite order, j + sigma = 1
print(f"      the adapted H# is {H_adapted} (b_0 is path-flat there, sigma_0 = oo)")
assert sp.simplify(H_restricted - H_adapted) == 0
print("   the two POLYNOMIALS agree, although the least-weight contribution to the")
print("   j = 0 coefficient (lambda_1 - lambda_2) vanishes identically on Sigma.")
print()
print("   My clause says adapted = exposed EXACTLY WHEN no least-weight contribution")
print("   vanishes identically.  Here one does and they agree anyway, so the")
print("   condition is SUFFICIENT but NOT NECESSARY.  'exactly when' overclaims.")
print()
print("   The distinction is polynomial-level vs coefficient-by-coefficient: a")
print("   coefficient may drop out without changing the polynomial, which happens")
print("   precisely when the vanishing contribution was not the only one at its")
print("   combined weight, or when its own degree is absent from the face.")
print()
print("ALL PASS")
