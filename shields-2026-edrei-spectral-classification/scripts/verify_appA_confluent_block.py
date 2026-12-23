r"""Paper appendix A (Uniform meromorphic Andréief and residue estimates) -- app:uniform-asymptotics.

Does lem:app-higher-confluence-amplitude's displayed value hold?

lem:app-higher-confluence-amplitude states that Q_r has degree m-1 with
LEADING COEFFICIENT
    lead = tau^{-(m-1)} phi(tau) / (m-1)!
Its displayed value is det[Q_{i+j}]_{i,j=0}^{m-1} = +- ( tau^{-(m-1)} phi(tau) )^m .
So the claim is det = +-(lead*(m-1)!)^m, NOT +-lead^m.
Independence of the shift c is checked symbolically in
verify_appA_residue_sign.py part (2); c is fixed at 3 here to isolate the value.
"""
import sympy as sp

u = sp.Symbol('u')
L = sp.Symbol('L')
cval = 3

print("A)  det / lead^m  versus  ((m-1)!)^m  and the sign (-1)^(m(m-1)/2)")
for m in range(1, 6):
    co = sp.symbols(f'a0:{m}')
    Q = sum(co[i] * u ** i for i in range(m))
    M = sp.Matrix(m, m, lambda i, j: Q.subs(u, i + j + cval))
    ratio = sp.simplify(sp.expand(M.det()) / co[m - 1] ** m)
    fact = sp.factorial(m - 1) ** m
    pred = (-1) ** (m * (m - 1) // 2)
    print(f"   m={m}: det/lead^m = {str(ratio):>10}   ((m-1)!)^m = {str(fact):>8}"
          f"   sign pred = {str(pred):>2}")
    assert sp.simplify(sp.Abs(ratio) - fact) == 0, f"magnitude fails at m={m}"
    assert sp.sign(ratio) == pred, f"sign fails at m={m}"

print()
print("B)  the paper's displayed identity, with lead = L/(m-1)!")
for m in range(1, 6):
    co = list(sp.symbols(f'b0:{m}'))
    co[m - 1] = L / sp.factorial(m - 1)
    Q = sum(co[i] * u ** i for i in range(m))
    M = sp.Matrix(m, m, lambda i, j: Q.subs(u, i + j + cval))
    d = sp.simplify(sp.expand(M.det()))
    claim = (-1) ** (m * (m - 1) // 2) * L ** m
    same = sp.simplify(d - claim) == 0
    print(f"   m={m}: det = {d}    paper +-L^m = {claim}    equal: {same}")
    assert same, f"paper's displayed value fails at m={m}"

print()
print("VERDICT: the paper's det[Q_{i+j}] = +-(tau^{-(m-1)}phi(tau))^m is CORRECT.")
print("The ((m-1)!)^m in det/lead^m cancels exactly against the 1/(m-1)!")
print("already carried by the leading coefficient of Q_r.")
