"""Pre-formalization check of prop:Jacobi-no-go's arithmetic (subsec:functor-Hessenberg).

The paper displays Q_0..Q_3 for f(t)=(1-t)/((1+t)(1+2t)), says the first two Jacobi
steps force a_1=a_2=5/8, b_1^2=3/64, and that "the next difference is -3(4p-3)/256,
not a scalar multiple of p-5/8".  Everything below is exact rational sympy.
"""
import sympy as sp

p, a, b = sp.symbols('p a b')
Q0 = sp.Integer(1)
Q1 = p - sp.Rational(5, 8)
Q2 = p**2 - sp.Rational(5, 4) * p + sp.Rational(11, 32)
Q3 = p**3 - sp.Rational(15, 8) * p**2 + sp.Rational(69, 64) * p - sp.Rational(23, 128)

# --- Q_n really are the monic char. polys of the Hessenberg sections of 1/hhat -----
t = sp.symbols('t')
f = (1 - t) / ((1 + t) * (1 + 2 * t))
h = sp.series(1 - f, t, 0, 8).removeO()
d1 = sp.Rational(sp.nsimplify(sp.expand(h).coeff(t, 1)))
x = sp.symbols('x')
hhat = sp.expand(h.subs(t, x / d1))
Lam = sp.series(1 / hhat, x, 0, 6).removeO()
acoef = [sp.nsimplify(sp.expand(Lam).coeff(x, i)) for i in range(0, 5)]
for m in (1, 2, 3):
    H = sp.Matrix(m, m, lambda i, j: acoef[j - i] if j >= i else (1 if i == j + 1 else 0))
    got = sp.expand(sp.factor(( sp.eye(m) * p - H).det()))
    want = {1: Q1, 2: Q2, 3: Q3}[m]
    assert sp.simplify(got - want) == 0, (m, got, want)
    print(f"  m={m}: char poly of Hessenberg section == paper's Q_{m}   {sp.nsimplify(got)}")

# --- the first two Jacobi steps ----------------------------------------------------
sol = sp.solve([sp.Eq(c, 0) for c in sp.Poly(sp.expand(Q2 - ((p - a) * Q1 - b * Q0)), p).all_coeffs()], [a, b], dict=True)
assert sol == [{a: sp.Rational(5, 8), b: sp.Rational(3, 64)}], sol
print(f"  step 2 forces a_2 = 5/8, b_1^2 = 3/64          {sol[0]}")

# --- the residual after fixing a_3 = 5/8 by the X^2 coefficient --------------------
resid = sp.expand(Q3 - (p - sp.Rational(5, 8)) * Q2)
paper = sp.expand(-3 * (4 * p - 3) / sp.Integer(256))
assert sp.simplify(resid - paper) == 0, (resid, paper)
print(f"  residual Q_3 - (p-5/8) Q_2 = {sp.nsimplify(resid)} = -3(4p-3)/256   MATCHES PAPER")

# --- and it is NOT a scalar multiple of Q_1 ----------------------------------------
assert sp.solve([sp.Eq(c, 0) for c in sp.Poly(sp.expand(resid + b * Q1), p).all_coeffs()], [b]) == []
print("  no b makes residual = -b (p - 5/8)             -> no three-term recurrence")

# --- the three evaluation points the Lean proof will use ---------------------------
sys_ = sp.expand(Q3 - ((p - a) * Q2 - b * Q1))
for pt in (sp.Rational(5, 8), sp.Integer(0), sp.Integer(1)):
    print(f"  at p={pt}: {sp.nsimplify(sp.expand(sys_.subs(p, pt)))} = 0")
e1 = sp.expand(sys_.subs(p, sp.Rational(5, 8)))
e2 = sp.expand(sys_.subs(p, 0))
e3 = sp.expand(sys_.subs(p, 1))
assert sp.solve([e1, e2, e3], [a, b]) == [], "three evaluations must already be inconsistent"
print("  the three evaluations at p = 5/8, 0, 1 are ALREADY inconsistent in (a,b)")
print("\nall pre-formalization checks passed")
