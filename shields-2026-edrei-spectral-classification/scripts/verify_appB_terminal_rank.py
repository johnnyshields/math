r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

prop:app-terminal-factorization / thm:terminal-rank eq:terminal-general: at the
terminal rank k = R = max(a,b) the staircase determinant factors completely,

    cD_{n,R}(p) = K_{A,C} p^b ( (-1)^R ell(p) )^{n-b},

with ell(p) = [t^R] H_p the leading pencil coefficient and K_{A,C} the resultant
eq:terminal-resultant, K_{A,C} = prod_j beta_j^R A(-1/beta_j).  Checked over
a>b, b>a and a=b symbols of both parities.

Also the sign of cor:app-terminal-cases(2) / thm:terminal-rank(2): on a b>a
stratum the terminal determinant carries (-1)^{b(n-b)}.

cD_{n,R} is rebuilt from its generating definition -- F_p = C/H_p divided out as
an exact power series, then the dual Jacobi-Trudi determinant eq:dualJT-main --
and compared against the closed form symbolically.  sympy exact rationals.
"""
import sympy as sp
p = sp.symbols('p')

def build_Bseries(alphas, betas, order):
    t = sp.symbols('t')
    A = sp.prod([1 - a*t for a in alphas]) if alphas else sp.Integer(1)
    C = sp.prod([1 + b*t for b in betas]) if betas else sp.Integer(1)
    Hp = sp.expand((1-p)*C + p*A)
    Cpoly = sp.Poly(sp.expand(C), t); Hpoly = sp.Poly(Hp, t)
    cc = [Cpoly.coeff_monomial(t**i) for i in range(order+1)]
    hh = [Hpoly.coeff_monomial(t**i) for i in range(order+1)]
    B = [sp.Integer(0)]*(order+1)
    for m in range(order+1):
        s = cc[m]
        for i in range(1, m+1):
            s -= hh[i]*B[m-i]
        B[m] = sp.expand(s/hh[0])
    return B

def staircase(alphas, betas, n, k):
    order = n + k
    B = build_Bseries(alphas, betas, order)
    Bm = lambda m: B[m] if 0<=m<=order else sp.Integer(0)
    M = sp.Matrix(k,k, lambda i,j: Bm(n-(i+1)+(j+1)))
    return sp.expand(M.det())

def terminal_formula(alphas, betas, n):
    """RHS of eq:terminal-general: R_{A,C} p^b ((-1)^R ell(p))^{n-b}."""
    a=len(alphas); b=len(betas); R=max(a,b)
    t=sp.symbols('t')
    A = sp.prod([1 - ai*t for ai in alphas]) if alphas else sp.Integer(1)
    C = sp.prod([1 + bj*t for bj in betas]) if betas else sp.Integer(1)
    Hp = sp.expand((1-p)*C + p*A)
    ell = sp.Poly(Hp, t).coeff_monomial(t**R)              # [t^R] H_p
    # R_{A,C} = prod_j beta_j^R * A(-1/beta_j)
    RAC = sp.Integer(1)
    for bj in betas:
        RAC *= bj**R * A.subs(t, -1/bj)
    RAC = sp.expand(RAC)
    return sp.expand(RAC * p**b * ((-1)**R * ell)**(n-b)), sp.nsimplify(RAC), sp.expand(ell)

print("="*70)
print("PART (b): terminal formula  D_{n,R}(p) == R_{A,C} p^b ((-1)^R ell)^{n-b}")
print("="*70)
cases = [
    ("a<b (a=1,b=2,R=2)", [sp.Rational(2)], [sp.Rational(3),sp.Rational(5)]),
    ("a<b (a=1,b=3,R=3)", [sp.Rational(2)], [sp.Rational(3),sp.Rational(5),sp.Rational(7)]),
    ("a<b (a=0,b=1,R=1)", [], [sp.Rational(3)]),
    ("a>b (a=2,b=1,R=2)", [sp.Rational(2),sp.Rational(5)], [sp.Rational(3)]),
    ("a>b (a=3,b=1,R=3)", [sp.Rational(2),sp.Rational(5),sp.Rational(7)], [sp.Rational(3)]),
    ("a=b=1 odd",         [sp.Rational(2)], [sp.Rational(3)]),
    ("a=b=3 odd",         [sp.Rational(2),sp.Rational(5),sp.Rational(7)], [sp.Rational(3),sp.Rational(11),sp.Rational(13)]),
    ("a=b=2 even",        [sp.Rational(2),sp.Rational(5)], [sp.Rational(3),sp.Rational(7)]),
]
tested = 0
for name, alphas, betas in cases:
    a=len(alphas); b=len(betas); R=max(a,b)
    print(f"\n--- {name}: a={a} b={b} R={R}")
    for n in range(R, R+4):
        D = staircase(alphas, betas, n, R)
        RHS, RAC, ell = terminal_formula(alphas, betas, n)
        # eq:terminal-general, as an exact polynomial identity in p.
        assert sp.simplify(D - RHS) == 0, (name, n, sp.expand(D - RHS))
        # eq:terminal-resultant: K_{A,C} > 0, since every alpha_i, beta_j > 0
        # makes A(-1/beta_j) = prod_i (1 + alpha_i/beta_j) > 0.
        assert RAC > 0, (name, n, RAC)
        tested += 1
        print(f"  n={n}: D == RHS  OK   (K_AC={RAC}, ell={ell})")
assert tested > 0, "no terminal-rank configuration was exercised"
print(f"\neq:terminal-general holds in all {tested} configurations, "
      f"with K_(A,C) > 0 throughout: OK")

print("\n"+"="*70)
print("cor:app-terminal-cases(2): on b>a the terminal determinant carries")
print("the sign (-1)^{b(n-b)}, i.e. D/(p^b (1-p)^{n-b}) has that sign.")
print("="*70)
# pick b>a with b odd so (-1)^{b(n-b)} can be -1
sign_cases=[
    ("a=1,b=3 (R=3)", [sp.Rational(2)], [sp.Rational(3),sp.Rational(5),sp.Rational(7)]),
    ("a=0,b=1 (R=1)", [], [sp.Rational(3)]),
    ("a=1,b=2 (R=2)", [sp.Rational(2)], [sp.Rational(3),sp.Rational(5)]),
]
tested_sign = 0
saw_negative = False
for name,alphas,betas in sign_cases:
    a=len(alphas); b=len(betas)
    print(f"\n--- {name}")
    for n in range(b, b+5):
        D = staircase(alphas,betas,n,b)  # terminal rank = b since b>a
        # D should be C * p^b (1-p)^{n-b}. Extract constant C by dividing.
        expr = sp.expand(D)
        quotient = sp.simplify(expr / (p**b*(1-p)**(n-b)))
        signfac = (-1)**(b*(n-b))
        # the quotient must be a nonzero constant with exactly that sign
        assert quotient.free_symbols == set(), (name, n, quotient)
        assert quotient != 0, (name, n)
        assert sp.sign(quotient) == signfac, (name, n, quotient, signfac)
        if signfac == -1:
            saw_negative = True
        tested_sign += 1
        print(f"  n={n}: D/(p^b (1-p)^(n-b)) = {quotient}   "
              f"(-1)^(b(n-b))={signfac}  OK")
assert tested_sign > 0, "no b>a sign configuration was exercised"
assert saw_negative, "the (-1)^{b(n-b)} = -1 branch was never reached"
print(f"\ncor:app-terminal-cases(2) sign holds in all {tested_sign} "
      f"configurations, both branches of (-1)^(b(n-b)) reached: OK")
print()
print("ALL CHECKS PASSED")
