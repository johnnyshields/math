r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

Three checks on Appendix B.

(i)   The n x n form eq:candD and the k x k dual Jacobi-Trudi form
      eq:dualJT-main of cD_{n,k} agree, with no compensating sign.  eq:candD is
      read in the SYMBOL coefficients d_m of D(z) = prod(1+alpha z)/prod(1-beta z),
      which are nonnegative; the alternating coefficients of f(t) = D(-t) = A/C
      satisfy f_m = (-1)^m d_m and do NOT reproduce eq:dualJT-main.
(ii)  eq:balanced-collapse: at a = b = R with R odd, cD_{n,R}/(p^R (p-p_*)^{n-R})
      is a positive constant with p_* = B_*/(A_*+B_*) in (0,1).  At R even,
      thm:terminal-rank(3): the surviving affine factor of
      eq:balanced-terminal-full is positive on [0,1], checked against cD_{n,R}
      itself rather than against the affine expression alone.
(iii) prop:app-order-one / eq:app-order-one: ord_{p=1} cD_{n,k} = delta1(n,k) of
      eq:delta1, on b > a symbols.

sympy exact rationals; the ceilings of eq:delta1 are integer arithmetic, the
ceiling sum being the statement under test.
"""
import sympy as sp
p = sp.symbols('p'); t=sp.symbols('t')

def ceil_div(x, r):
    """Exact ceil(x/r) for integers, r > 0 -- no float division."""
    return -((-x) // r)

def series_dn(alphas,betas,order):
    """d_m = [z^m] D, the SYMBOL D(z) = prod(1+alpha z)/prod(1-beta z).

    eq:candD is written in these nonnegative coefficients, not in the
    alternating coefficients of f(t) = D(-t) = A/C.
    """
    z = sp.symbols('z')
    A = sp.prod([1+a*z for a in alphas]) if alphas else sp.Integer(1)
    C = sp.prod([1-b*z for b in betas]) if betas else sp.Integer(1)
    s = sp.series(sp.expand(A)/sp.expand(C), z, 0, order+1).removeO()
    P = sp.Poly(sp.expand(s), z)
    return [P.coeff_monomial(z**i) for i in range(order+1)]

def build_Bseries(alphas,betas,order):
    A = sp.prod([1-a*t for a in alphas]) if alphas else sp.Integer(1)
    C = sp.prod([1+b*t for b in betas]) if betas else sp.Integer(1)
    Hp=sp.expand((1-p)*C+p*A)
    Cp=sp.Poly(sp.expand(C),t); Hp_=sp.Poly(Hp,t)
    cc=[Cp.coeff_monomial(t**i) for i in range(order+1)]
    hh=[Hp_.coeff_monomial(t**i) for i in range(order+1)]
    B=[sp.Integer(0)]*(order+1)
    for m in range(order+1):
        s=cc[m]
        for i in range(1,m+1): s-=hh[i]*B[m-i]
        B[m]=sp.expand(s/hh[0])
    return B

def D_kkform(alphas,betas,n,k):
    order=n+k; B=build_Bseries(alphas,betas,order)
    Bm=lambda m: B[m] if 0<=m<=order else sp.Integer(0)
    return sp.expand(sp.Matrix(k,k,lambda i,j: Bm(n-(i+1)+(j+1))).det())

def D_nnform(alphas,betas,n,k):
    """eq:candD: c_0=1, c_m=p d_m; D = det[c_{k+j-i}]_{i,j=0}^{n-1}."""
    order=n+k+2; d=series_dn(alphas,betas,order)
    def c(m):
        if m<0: return sp.Integer(0)
        if m==0: return sp.Integer(1)
        return p*d[m]
    return sp.expand(sp.Matrix(n,n,lambda i,j: c(k+j-i)).det())

print("=== (i) n x n (eq:candD) vs k x k (eq:dualJT-main) sign consistency ===")
n_i = 0
for alphas,betas in [([sp.Rational(2)],[sp.Rational(3),sp.Rational(5),sp.Rational(7)]),
                     ([sp.Rational(2),sp.Rational(5)],[sp.Rational(3)]),
                     ([sp.Rational(2),sp.Rational(5),sp.Rational(7)],[sp.Rational(3),sp.Rational(11),sp.Rational(13)])]:
    a=len(alphas); b=len(betas)
    for n in range(max(a,b),max(a,b)+3):
        for k in range(1,max(a,b)+1):
            d1=D_kkform(alphas,betas,n,k); d2=D_nnform(alphas,betas,n,k)
            assert sp.simplify(d1-d2)==0, (a,b,n,k,sp.expand(d1-d2))
            n_i += 1
            print(f"a={a} b={b} n={n} k={k}: eq:candD == eq:dualJT-main  OK")
assert n_i > 0, "no (i) configuration was exercised"
print(f"(i): the two forms agree in all {n_i} configurations: OK")

print("\n=== (ii) balanced odd: p_* and K>0 ; even: affine factor sign on [0,1] ===")
# odd R=3 balanced
alphas=[sp.Rational(2),sp.Rational(5),sp.Rational(7)]; betas=[sp.Rational(3),sp.Rational(11),sp.Rational(13)]
Astar=sp.prod(alphas); Bstar=sp.prod(betas); R=3
pstar=Bstar/(Astar+Bstar)
print(f"odd R=3: A*={Astar} B*={Bstar} p_*={pstar}={float(pstar):.4f} in(0,1)? {0<pstar<1}")
# eq:balanced-collapse: p_* is the single interior collapse point
assert 0 < pstar < 1, pstar
for n in range(R,R+3):
    D=D_kkform(alphas,betas,n,R)
    K=sp.simplify(D/(p**R*(p-pstar)**(n-R)))
    # the quotient must be a positive constant -- no residual p-dependence
    assert K.free_symbols == set(), (n, K)
    assert K > 0, (n, K)
    print(f"  n={n}: D/(p^R (p-p_*)^(n-R)) = {K}  > 0  OK")
# even R=2 balanced: thm:terminal-rank(3).  Test cD_{n,R} itself, not just the
# affine expression -- evaluating p*A_* + (1-p)*B_* at the endpoints is a
# tautology about a positive convex combination and says nothing about cD.
alphas=[sp.Rational(2),sp.Rational(5)]; betas=[sp.Rational(3),sp.Rational(7)]
Astar=sp.prod(alphas); Bstar=sp.prod(betas); R=2
aff=p*Astar+(-1)**R*(1-p)*Bstar
print(f"even R=2: affine = {sp.expand(aff)}")
for n in range(R,R+3):
    D=D_kkform(alphas,betas,n,R)
    quo=sp.simplify(D/(p**R*aff**(n-R)))
    assert quo.free_symbols == set(), (n, quo)
    assert quo > 0, (n, quo)
    # eq:balanced-terminal-full: no zero of the affine factor lies in [0,1]
    roots=[r for r in sp.solve(sp.Eq(aff,0), p) if r.is_real]
    assert all(not (0 <= r <= 1) for r in roots), (n, roots)
    print(f"  n={n}: D/(p^R affine^(n-R)) = {quo} > 0, affine roots {roots} "
          f"outside [0,1]  OK")

print("\n=== (iii) ord_{p=1} == delta1 (prop:app-order-one), b>a regime ===")
def ord_at_1(poly):
    u=sp.symbols('u'); q=sp.Poly(sp.expand(poly.subs(p,1-u)),u)
    return None if q.is_zero else min(m for (m,),c in q.terms())
def delta1(n,k,a,b):
    if b>a and k>a: return sum(ceil_div(n-b-j+1, b-a) for j in range(1,k-a+1))
    return 0
n_iii = 0
saw_nonzero = False
for alphas,betas in [([sp.Rational(2)],[sp.Rational(3),sp.Rational(5),sp.Rational(7)]),   # a=1,b=3
                     ([sp.Rational(2),sp.Rational(5)],[sp.Rational(3),sp.Rational(7),sp.Rational(11),sp.Rational(13)])]: # a=2,b=4
    a=len(alphas); b=len(betas)
    for n in range(b,b+4):
        for k in range(1,b+1):
            D=D_kkform(alphas,betas,n,k)
            o1=ord_at_1(D); pred=delta1(n,k,a,b)
            assert o1 == pred, (a,b,n,k,o1,pred)
            if pred > 0:
                saw_nonzero = True
            n_iii += 1
            print(f"a={a} b={b} n={n} k={k}: ord1={o1} delta1={pred} OK")
assert n_iii > 0, "no (iii) configuration was exercised"
assert saw_nonzero, "delta1 was zero in every configuration -- test not discriminating"
print(f"(iii): eq:app-order-one holds in all {n_iii} configurations: OK")
print()
print("ALL CHECKS PASSED")
