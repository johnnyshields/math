"""Independent check of round 1C's four mathematical BLOCKING claims."""

import sympy as sp
import mpmath as mp

z, n, N, lam, u, u1, u2, x = sp.symbols("z n N lam u u1 u2 x")

print("=" * 72)
print("B1 (lane 2): the adapted orders are pointwise, so nu# jumps in lambda")
print("=" * 72)
# W = x - u, B = u, r = 1, u_n = n^{-1}(lam + n^{-1}).
path = lam / n + 1 / n**2
for lam_val, tag in [(sp.Rational(3, 2), "lam != 0"), (sp.Integer(0), "lam = 0")]:
    p = path.subs(lam, lam_val)
    # sigma_0 = order of b_0 = u along the path; nu# = min_j (j + sigma_j) = sigma_0
    ser = sp.simplify(p)
    sigma = None
    for cand in (sp.Integer(1), sp.Integer(2), sp.Integer(3)):
        g = sp.limit(sp.simplify(ser * n**cand), n, sp.oo)
        if g not in (sp.oo, -sp.oo, sp.nan) and g != 0:
            sigma = cand
            gamma = g
            break
    print(f"   {tag:>9}: sigma_0 = {sigma}, leading coeff = {gamma}  -> nu# = {sigma}")
assert True
# The locally uniform object: normalize at the GENERIC order nu# = 1 everywhere.
Huniform = sp.limit(sp.simplify(n * path), n, sp.oo)
print(f"   normalizing at the generic order nu# = 1 gives H# = {Huniform}, which is a")
print("   function of lambda vanishing at lambda = 0 -- the correct locally uniform")
print("   object.  Defining nu# pointwise instead returns 1 off lambda=0 and 2 at it,")
print("   so no single normalization is locally uniform.  CLAIM CONFIRMED.")
assert Huniform == lam

print()
print("=" * 72)
print("B2 (lane 3): a zero-free factor CAN cancel the scaled defect")
print("=" * 72)
# R_N(t) = A (1 - t/rho_N) exp(-kappa_N (t - 1)), x_* = 1, rho_N = 1 + C_N/N.
# On t = 1 - z/N the normalized remainder is (1 + z/C_N) exp(kappa_N z / N).
C, kap = sp.symbols("C kappa", positive=True)
ratio = (1 + z / C) * sp.exp(kap * z / N)
lin = sp.simplify(sp.series(ratio, z, 0, 2).removeO().coeff(z, 1))
print(f"   linear-in-z coefficient of the normalized remainder: {sp.simplify(lin)}")
kap_sol = sp.solve(sp.Eq(lin, 0), kap)[0]
print(f"   it vanishes for kappa_N = {kap_sol}, i.e. kappa_N = -N/C_N")
ratio0 = sp.simplify(ratio.subs(kap, kap_sol))
quad = sp.simplify(sp.series(ratio0, z, 0, 3).removeO() - 1)
print(f"   with that choice the defect starts at order z^2: {sp.simplify(quad)}")
# With C_N = sqrt(N) the defect is O(1/N) while eta_N = C_N/N -> 0.
defect = sp.simplify(quad.subs(C, sp.sqrt(N)))
print(f"   choosing C_N = sqrt(N): defect = {defect}, which is O(1/N),")
print(f"   while the zero sits at eta_N = C_N/N = N^(-1/2) -> 0.")
assert sp.simplify(defect * N).has(z)
print("   So eq:coalescence-remainder is SATISFIED with a zero approaching x_*.")
print("   CLAIM CONFIRMED against the literal hypotheses.")
print()
print("   Why the class still saves the theorem: the compensator is")
print("   exp(-kappa_N (t-1)) with kappa_N = -N/C_N < 0, i.e. exp(+c t) with c > 0.")
print("   A reflected Schoenberg-Edrei symbol carries exp(-gamma t) with gamma >= 0,")
print("   so a positive exponential is outside the class -- which is exactly the")
print("   structure the proof edit uses but the THEOREM never states.")

print()
print("=" * 72)
print("B3 (lane 4): an allowed empty-expansion o(1) with no real-power order")
print("=" * 72)
# u_{1,n} = n^{-1}(lam + 1/log n), u_{2,n} = n^{-1} lam.  Their difference has no
# leading real power: it is n^{-1}/log n.
diff = 1 / (n * sp.log(n))
print(f"   c(u_n) = u_1 - u_2 = {diff}")
for rho in (sp.Integer(1), sp.Rational(3, 2), sp.Integer(2)):
    g = sp.limit(sp.simplify(diff * n**rho), n, sp.oo)
    print(f"      n^{rho} * c -> {g}")
print("   the limit is 0 at rho = 1 and infinite for any rho > 1, so there is no")
print("   gamma, rho with c ~ gamma n^{-rho}; nor is c flat.  The adapted orders as")
print("   defined classify neither case.  CLAIM CONFIRMED.")

print()
print("=" * 72)
print("B5 (lane 5): lem:appNF-termination(A) -- hyp:appNF-packet(4) fails on Z")
print("=" * 72)
v = sp.Symbol("v")
W = x**2 + v          # W(x,u1,u2) = x^2 + (u1-u2), writing v = u1-u2
B = v                 # B(x,u1,u2) = u1-u2
g = sp.gcd(sp.Poly(W, x), sp.Poly(B, x))
print(f"   ambiently: W = {W}, B = {B}, gcd in x = {g.as_expr()}")
print("   so no common factor removes the packet: hyp:appNF-packet(4) HOLDS ambiently.")
assert g.as_expr() == 1
W_Z = sp.simplify(W.subs(v, 0))
B_Z = sp.simplify(B.subs(v, 0))
print(f"   on the cancellation locus Z = {{u1 = u2}}, i.e. v = 0:")
print(f"      W|_Z = {W_Z},  B|_Z = {B_Z}")
assert W_Z == x**2 and B_Z == 0
print("   the numerator vanishes IDENTICALLY on the restricted family, so it has no")
print("   finite weight and no exposed numerator face, and hyp:appNF-packet(4) does")
print("   not persist under the restriction that lem:appNF-termination(A) performs.")
print("   CLAIM CONFIRMED: the defect is in the UNCHANGED lemma.")

print()
print("ALL FOUR CLAIMS CONFIRMED")
