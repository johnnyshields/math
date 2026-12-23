r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

Fixes the index convention of eq:candD against eq:dualJT-main.

The n x n staircase layout c_{k+j-i} of eq:candD, read in the SYMBOL
coefficients d_m of D(z), reproduces the k x k dual Jacobi-Trudi determinant
eq:dualJT-main exactly, with no compensating sign.  Four layouts are tabulated
-- c_{k+j-i}, c_{k+i-j}, and the row-reversed and row-and-column-reversed forms
-- and the eq:candD layout is asserted to match at every (n,k).

The coefficient sequence is the load-bearing detail.  eq:candD uses the
nonnegative d_m of D(z) = prod(1+alpha z)/prod(1-beta z); the alternating
coefficients of f(t) = D(-t) = A/C satisfy f_m = (-1)^m d_m and make the n x n
determinant disagree with eq:dualJT-main at roughly a third of the (n,k),
by parity.  See the note in series_dn.

Both determinants are rebuilt from the symbol: the n x n form from the d_m, the
k x k form from the pencil coefficients B_m of F_p = C/H_p.  sympy exact
rationals.
"""
import sympy as sp
p=sp.symbols('p'); t=sp.symbols('t')

def series_dn(alphas,betas,order):
    """Coefficients d_m of the SYMBOL D(z) = prod(1+alpha z)/prod(1-beta z).

    eq:candD is written in the symbol coefficients d_m, which are nonnegative
    (D is a Polya-frequency generating function).  They are NOT the coefficients
    of f(t) = D(-t) = A/C, which alternate in sign: f_m = (-1)^m d_m.  Feeding
    f's coefficients here makes the n x n determinant disagree with
    eq:dualJT-main at every (n,k) of the wrong parity.
    """
    z=sp.symbols('z')
    A=sp.prod([1+a*z for a in alphas]) if alphas else sp.Integer(1)
    C=sp.prod([1-b*z for b in betas]) if betas else sp.Integer(1)
    s=sp.series(sp.expand(A)/sp.expand(C), z, 0, order+1).removeO()
    P=sp.Poly(sp.expand(s), z)
    return [P.coeff_monomial(z**i) for i in range(order+1)]

def build_Bseries(alphas,betas,order):
    A=sp.prod([1-a*t for a in alphas]) if alphas else sp.Integer(1)
    C=sp.prod([1+b*t for b in betas]) if betas else sp.Integer(1)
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

def D_kk(alphas,betas,n,k):
    order=n+k; B=build_Bseries(alphas,betas,order)
    Bm=lambda m:B[m] if 0<=m<=order else sp.Integer(0)
    return sp.expand(sp.Matrix(k,k,lambda i,j:Bm(n-(i+1)+(j+1))).det())

def c_of(d,m):
    if m<0: return sp.Integer(0)
    if m==0: return sp.Integer(1)
    return p*d[m]

def D_nn_variant(alphas,betas,n,k,variant):
    order=n+k+2; d=series_dn(alphas,betas,order)
    if variant=='kji':   f=lambda i,j: c_of(d,k+j-i)
    if variant=='kij':   f=lambda i,j: c_of(d,k+i-j)
    if variant=='rev_row': f=lambda i,j: c_of(d,k+j-(n-1-i))
    if variant=='rev_both': f=lambda i,j: c_of(d,k+(n-1-j)-(n-1-i))
    return sp.expand(sp.Matrix(n,n,f).det())

print("check which n x n convention equals k x k B-form (no sign):")
tested = 0
wrong_ever_agreed = {v: False for v in ['kij','rev_row','rev_both']}
for alphas,betas in [([sp.Rational(2)],[sp.Rational(3),sp.Rational(5),sp.Rational(7)]),
                     ([sp.Rational(2),sp.Rational(5),sp.Rational(7)],[sp.Rational(3),sp.Rational(11),sp.Rational(13)])]:
    a=len(alphas); b=len(betas)
    for n in range(max(a,b),max(a,b)+3):
        for k in range(1,max(a,b)+1):
            dkk=D_kk(alphas,betas,n,k)
            agree={}
            for v in ['kji','kij','rev_row','rev_both']:
                agree[v] = sp.simplify(D_nn_variant(alphas,betas,n,k,v)-dkk)==0
            # eq:candD's own layout must reproduce eq:dualJT-main exactly.
            assert agree['kji'], (a, b, n, k, "c_{k+j-i} failed to match")
            for v in wrong_ever_agreed:
                if agree[v]:
                    wrong_ever_agreed[v] = True
            tested += 1
            row=[f"{v}:{agree[v]}" for v in ['kji','kij','rev_row','rev_both']]
            print(f"a={a} b={b} n={n} k={k}  "+"  ".join(row))
assert tested > 0, "no configuration was exercised"
print(f"\neq:candD's layout c_(k+j-i), in the symbol coefficients d_m, "
      f"reproduces eq:dualJT-main in all {tested} configurations: OK")
print(f"variants that also agreed somewhere: "
      f"{[v for v,x in wrong_ever_agreed.items() if x] or 'none'}")

# Anti-vacuity: the f-coefficient sequence must NOT work, or the check is not
# discriminating the convention it exists to pin.
def f_coeffs(al, be, order):
    A=sp.prod([1-a*t for a in al]) if al else sp.Integer(1)
    C=sp.prod([1+b*t for b in be]) if be else sp.Integer(1)
    s=sp.series(sp.expand(A)/sp.expand(C), t, 0, order+1).removeO()
    P=sp.Poly(sp.expand(s), t)
    return [P.coeff_monomial(t**i) for i in range(order+1)]

al, be = [sp.Rational(2)], [sp.Rational(3),sp.Rational(5),sp.Rational(7)]
n, k = 3, 1
dkk = D_kk(al, be, n, k)
fc = f_coeffs(al, be, n+k+2)
d_wrong = sp.expand(sp.Matrix(n, n,
    lambda i, j: c_of(fc, k+j-i)).det())
assert sp.simplify(d_wrong - dkk) != 0, \
    "the alternating f-coefficients must NOT reproduce eq:dualJT-main"
print("anti-vacuity: f's alternating coefficients disagree at (a,b,n,k)="
      f"(1,3,{n},{k}), as they must: OK")
print()
print("ALL CHECKS PASSED")
