"""Does the finite index set stratified for nu# stay fixed under restriction?  No."""
import sympy as sp
n, l1, l2 = sp.symbols("n lambda_1 lambda_2")

print("My text fixes the index set as j <= nu# computed BEFORE any restriction.")
print("But restricting raises orders, which raises nu#, which enlarges the set.")
print()
print("B = b_0 + b_3 x^3 with b_0 = u1 - u2 and b_3 = u1, u_l = lambda_l/n")
print("  ambient: sigma_0 = 1 (generic), so nu# = 0 + 1 = 1  -> stratify j <= 1")
sig0_amb, sig3 = 1, 1
nu_amb = min(0+sig0_amb, 3+sig3)
print(f"           nu# = min(0+{sig0_amb}, 3+{sig3}) = {nu_amb}; index set = {{0,1}}")
assert nu_amb == 1
print("  restrict to Sigma = {lambda_1 = lambda_2}, where u1-u2 has order 2:")
sig0_res = 2
nu_res = min(0+sig0_res, 3+sig3)
print(f"           nu# = min(0+{sig0_res}, 3+{sig3}) = {nu_res}; index set = {{0,1,2}}")
assert nu_res == 2 and nu_res > nu_amb
print("  the set GREW, and b_2 was never stratified in the first pass.")
print()
print("So 'a candidate normalization nu is attained among j <= nu, a finite set'")
print("is true at each stage but does NOT give a set fixed once and for all; the")
print("argument must re-choose after each restriction and terminate some other way.")
print("Dimension does it: each enlargement follows a restriction to a proper analytic")
print("zero set, so the complex dimension drops, bounding the chain by d.")
print()
print("Tail bound: with |z| <= M and |b_j| <= C R^-j (Cauchy on a fixed polydisc),")
print("   sum_{j>J} |b_j| |z/n|^j <= C sum_{j>J} (M/(R n))^j = O(n^{-(J+1)}),")
print("   so n^{nu#} times the tail is O(n^{nu#-J-1}) -> 0 for J > nu#.")
J, nu = sp.symbols("J nu", positive=True)
print("   'b_j is bounded' alone leaves the uniformity in j unstated, which is what")
print("   the Cauchy estimate supplies.")
print()
print("ALL PASS")
