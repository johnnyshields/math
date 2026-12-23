r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

prop:app-cutoff / eq:rational-cutoff, forward direction on the staircase domain
n >= k: for a finite rational symbol with R = max(a,b), the staircase
determinant vanishes identically above the hook, cD_{n,k} == 0 for k > R.

Checked on one a>b and one b>a symbol.  cD_{n,k} is rebuilt from its generating
definition -- F_p = C/H_p divided out as an exact power series in t, then the
k x k dual Jacobi-Trudi determinant eq:dualJT-main.

The sharp form of the statement, with its second hypothesis n > b and the
converse direction, is verified in verify_appB_cutoff_sharp.py; this file covers
only the n >= k half.  sympy exact rationals.
"""
import sympy as sp
p=sp.symbols('p'); t=sp.symbols('t')
def Bser(al,be,order):
    A=sp.prod([1-a*t for a in al]) if al else sp.Integer(1)
    C=sp.prod([1+b*t for b in be]) if be else sp.Integer(1)
    Hp=sp.expand((1-p)*C+p*A); Cp=sp.Poly(sp.expand(C),t); Hpp=sp.Poly(Hp,t)
    cc=[Cp.coeff_monomial(t**i) for i in range(order+1)]; hh=[Hpp.coeff_monomial(t**i) for i in range(order+1)]
    B=[sp.Integer(0)]*(order+1)
    for m in range(order+1):
        s=cc[m]
        for i in range(1,m+1): s-=hh[i]*B[m-i]
        B[m]=sp.expand(s/hh[0])
    return B
def D(al,be,n,k):
    o=n+k; B=Bser(al,be,o); Bm=lambda m:B[m] if 0<=m<=o else sp.Integer(0)
    return sp.expand(sp.Matrix(k,k,lambda i,j:Bm(n-(i+1)+(j+1))).det())
tested = 0
for al,be in [([sp.Rational(2),sp.Rational(5)],[sp.Rational(3)]),          # R=2
              ([sp.Rational(2)],[sp.Rational(3),sp.Rational(5),sp.Rational(7)])]: # R=3
    a=len(al); b=len(be); R=max(a,b)
    for k in range(R+1,R+3):
        for n in range(k,k+3):
            val = D(al,be,n,k)          # computed once, not twice
            assert val == 0, (a, b, R, n, k, val)
            tested += 1
            print(f"a={a} b={b} R={R} k={k}>R n={n}: D == 0  OK")
assert tested > 0, "no above-the-hook configuration was exercised"
print(f"\neq:rational-cutoff (k > R, n >= k): cD_(n,k) vanishes identically in "
      f"all {tested} configurations: OK")
print()
print("ALL CHECKS PASSED")
