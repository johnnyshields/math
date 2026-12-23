"""The fixed-power conclusion is asserted on paths where no normalization exists.

`eq:appNF-adapted-orders` names three cases and says a power-irregular coefficient carries
no order, asserting no fixed-power profile for it and requiring it only to be negligible at
the normalization selected.  But `prop:app-Newton-completeness` gates its numerator limit
on the numerator being "not path-flat", and a power-irregular numerator is not path-flat.
So the statement covers paths its own definition excludes.  Two witnesses.
"""

import sympy as sp

n, z, lam = sp.symbols("n z lam", positive=True)

print("W1: no finite nu# exists at all   (W = x, B = u, u_n = 1/(n log n))")
u_n = 1 / (n * sp.log(n))
print(f"   b_0(u_n) = {u_n}")
for nu in (sp.Rational(1, 2), sp.Integer(1), sp.Rational(3, 2), sp.Integer(2)):
    v = sp.limit(sp.simplify(n**nu * u_n), n, sp.oo)
    print(f"      n^{nu} b_0 -> {v}")
assert sp.limit(sp.simplify(n**1 * u_n), n, sp.oo) == 0
assert sp.limit(sp.simplify(n**sp.Rational(3, 2) * u_n), n, sp.oo) == sp.oo
print("   0 at nu = 1 and infinite for every nu > 1: no normalization gives a finite")
print("   nonzero limit, so nu# does not exist.  The numerator is not path-flat either")
print("   (it is nonzero for every n), so the proposition's gate admits this path.")

print()
print("W2: nu# exists but the irregular term dominates it")
print("    (W = x, B = x + u, u_n = n^{-1/2}/log n)")
u2 = 1 / (sp.sqrt(n) * sp.log(n))
# b_1 = 1 gives sigma_1 = 0, so among coefficients carrying an order, nu# = 1 + 0 = 1.
nu_star = sp.Integer(1)
scaled = sp.simplify(n**nu_star * (z / n + u2))
lim = sp.limit(scaled, n, sp.oo)
print(f"   nu# from the regular coefficient b_1 = 1 is {nu_star}")
print(f"   n^{nu_star} B(z/n, u_n) = {sp.simplify(scaled)}  ->  {lim}")
assert lim == sp.oo
print("   the power-irregular coefficient is NOT negligible at that normalization, so the")
print("   limit diverges.  eq:appNF-adapted-orders REQUIRES negligibility, but the")
print("   requirement sits in the definition and is not a hypothesis of the statement.")

print()
print("Both are admitted by eq:appNF-regular-path through an empty correction expansion,")
print("and both keep the packet on the coefficient scale: n^r W(z/n) = z with r = 1.")
r_check = sp.simplify(n**1 * (z / n))
assert r_check == z
print(f"   n^1 W(z/n) = {r_check}, monic of degree 1.")
print()
print("The repair does not narrow the path class: gate the fixed-power CONCLUSION on")
print("nu# existing and every power-irregular coefficient being negligible at it, and")
print("say plainly that no fixed-power profile is asserted otherwise.")

print("\nALL PASS")
