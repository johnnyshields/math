r"""Paper appendix C (Operator identities, nonlinearity, and counterexamples) -- app:operators.

Appendix C, prop:app-cross-rank: an EXACT certificate.

The proposition listed 7-digit decimals, which conflicts with the Declarations'
"the proofs do not depend on numerical computation".  Replaced by rational sign
evaluations and Sturm counts.

Self-dual geometric q-Edrei model at q = 1/2,
    D_q(z) = prod_{m>=0} (1 + q^m z)/(1 - q^m z),
with Taylor coefficients exact by Euler's identities

    prod_{m>=0}(1 + q^m z)   = sum_j q^{j(j-1)/2} z^j / (q;q)_j ,
    1/prod_{m>=0}(1 - q^m z) = sum_l z^l / (q;q)_l ,
    d_N = sum_{j+l=N} q^{j(j-1)/2} / ((q;q)_j (q;q)_l).

cD_{n,k} is formed through the k x k dual Jacobi-Trudi determinant
det[B_{n-i+j}] (eq:dualJT-main), not the n x n form -- the latter is a 10 x 10
symbolic determinant and is not tractable here.

NOTE for anyone extending this: do NOT pass the exact rational d_N through
sympy's nsimplify.  It hunts for a closed form and returns radicals such as
2**(34/157)*3**(83/157)*..., silently corrupting every later coefficient.
"""
import sympy as sp

p = sp.symbols('p')
q = sp.Rational(1, 2)


def qpoch(n):
    r = sp.Integer(1)
    for i in range(1, n + 1):
        r *= (1 - q ** i)
    return r


def d(N):
    s = sp.Integer(0)
    for j in range(N + 1):
        s += q ** sp.Rational(j * (j - 1), 2) / (qpoch(j) * qpoch(N - j))
    return sp.Rational(s)


def integerize(P):
    den = sp.ilcm(*[sp.Rational(c).q for c in P.all_coeffs()])
    return sp.Poly(sp.expand(P.as_expr() * den), p)


ds = [sp.Integer(1)] + [d(N) for N in range(1, 15)]
print("d_1..d_6 =", ds[1:7])
assert ds[1:6] == [sp.Integer(4), sp.Integer(8), sp.Rational(80, 7),
                   sp.Rational(96, 7), sp.Rational(3264, 217)], \
    "Euler coefficients disagree"
print("  confirms 4, 8, 80/7, 96/7, 3264/217")

# B_n = p sum_{j=1}^n (-1)^{j+1} d_j B_{n-j},  B_0 = 1
B = [sp.Integer(1)]
for n in range(1, 14):
    B.append(sp.expand(p * sum((-1) ** (j + 1) * ds[j] * B[n - j]
                               for j in range(1, n + 1))))

P1 = sp.Poly(sp.cancel(sp.expand(B[10] / p)), p)
D3 = sp.expand(sp.Matrix(3, 3, lambda i, j: B[10 - (i + 1) + (j + 1)]).det())
P3 = sp.Poly(sp.cancel(sp.expand(D3 / p ** 3)), p)

print()
for nm, P, dg in (("P_{10,1}", P1, 9), ("P_{10,3}", P3, 7)):
    Pi = integerize(P)
    cnt = sp.polys.polytools.count_roots(Pi, 0, 1)
    print(f"{nm}: degree {P.degree()}, {cnt} zeros in (0,1) by Sturm, "
          f"integer coefficients: {all(c.is_Integer for c in Pi.all_coeffs())}")
    assert P.degree() == dg and cnt == dg, f"{nm} degree/count"
    assert all(c.is_Integer for c in Pi.all_coeffs())

print()
print("exact rational sign evaluations:")
for pt in (sp.Rational(4, 5), sp.Rational(41, 50),
           sp.Rational(47, 50), sp.Rational(24, 25)):
    print(f"  p = {pt}:   sign P_(10,3) = {int(sp.sign(P3.eval(pt))):+d},"
          f"   sign P_(10,1) = {int(sp.sign(P1.eval(pt))):+d}")
assert sp.sign(P3.eval(sp.Rational(4, 5))) == -1
assert sp.sign(P3.eval(sp.Rational(41, 50))) == +1
assert sp.sign(P3.eval(sp.Rational(47, 50))) == +1
assert sp.sign(P3.eval(sp.Rational(24, 25))) == -1

lo, hi = sp.Rational(41, 50), sp.Rational(47, 50)
n3 = sp.polys.polytools.count_roots(integerize(P3), lo, hi)
n1 = sp.polys.polytools.count_roots(integerize(P1), lo, hi)
print()
print(f"Sturm counts on the middle window ({lo}, {hi}):")
print(f"  P_(10,3): {n3} zeros      P_(10,1): {n1} zeros")
assert n3 == 0, "rank three must have no zero in the middle window"
assert n1 == 2, "rank one must have exactly two zeros there"

print()
print("CERTIFICATE")
print("  sign change on (4/5, 41/50)    -> a rank-three zero there")
print("  sign change on (47/50, 24/25)  -> a rank-three zero there")
print("  no rank-three zero on (41/50, 47/50), but exactly two rank-one zeros")
print("  => two rank-one zeros lie strictly between adjacent rank-three zeros,")
print("     by rational sign evaluations and Sturm counts alone.")
