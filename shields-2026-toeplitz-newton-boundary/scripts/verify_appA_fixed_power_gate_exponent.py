"""Round 1E: the fixed-power gate is too strong, by the factor n^{-j} from x^j."""
import sympy as sp
n, z, lam = sp.symbols("n z lam", positive=True)

print("lane5 witness: W = x^3, B = x^2 + u x, u_n = n^{-3/2}/log n")
u = 1/(n**sp.Rational(3,2)*sp.log(n))
nu = sp.Integer(2)                      # from b_2 = 1: j + sigma_j = 2 + 0
print(f"   nu# = {nu} from b_2 = 1")
my_gate = sp.limit(sp.simplify(n**nu * u), n, sp.oo)          # my condition: b_1 = o(n^-nu)
print(f"   MY gate  n^nu * b_1 -> {my_gate}   (needs 0; so my gate REJECTS the path)")
assert my_gate == sp.oo
their = sp.limit(sp.simplify(n**(nu-1) * u), n, sp.oo)        # correct: n^{nu-j} b_j, j=1
print(f"   correct  n^(nu-1) * b_1 -> {their}   (so the correct gate ACCEPTS)")
assert their == 0
actual = sp.limit(sp.simplify(n**nu * ((z/n)**2 + u*(z/n))), n, sp.oo)
print(f"   actual limit n^nu B(z/n,u_n) -> {actual}   (exists, so rejection is wrong)")
assert actual == z**2

print()
print("lane3 witness: B = u_1 + u_2 x, u_1 = lam n^-2, u_2 = 1/(n log n)")
u1, u2 = lam/n**2, 1/(n*sp.log(n))
nu2 = sp.Integer(2)                     # from b_0 = u_1: j + sigma_j = 0 + 2
print(f"   nu# = {nu2} from b_0")
mg = sp.limit(sp.simplify(n**nu2 * u2), n, sp.oo)
cg = sp.limit(sp.simplify(n**(nu2-1) * u2), n, sp.oo)
print(f"   MY gate  n^nu * b_1 -> {mg}      correct  n^(nu-1) * b_1 -> {cg}")
assert mg == sp.oo and cg == 0
act2 = sp.limit(sp.simplify(n**nu2 * (u1 + u2*(z/n))), n, sp.oo)
print(f"   actual limit -> {act2}   (exists)")
assert act2 == lam
print()
print("Both witnesses confirmed: the gate must read n^{nu#-j} b_j -> 0 for j <= nu#.")
print("ALL PASS")
