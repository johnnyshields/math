r"""Paper appendix C (Operator identities, nonlinearity, and counterexamples) -- app:operators.
"""
import sympy as sp
p=sp.symbols('p'); H=sp.Rational; q=H(1,2)
def qp(n):
    r=sp.Integer(1)
    for i in range(1,n+1): r*=(1-q**i)
    return r
dl=[sp.Rational(sum(q**H(j*(j-1),2)/(qp(j)*qp(N-j)) for j in range(N+1))) for N in range(15)]
print("d_1..d_5:", [str(dl[i]) for i in range(1,6)]); import sys; sys.stdout.flush()
def Dpoly(n,k):
    def dd(i): return dl[i] if 0<=i<len(dl) else sp.Integer(0)
    M=sp.zeros(n,n)
    for i in range(n):
        for j in range(n):
            idx=k+j-i
            if idx==0: M[i,j]=sp.Integer(1)
            elif idx>0: M[i,j]=p*dd(idx)
    return sp.Poly(sp.expand(M.det()), p)
n=10
for k in (1,3):
    Pk=Dpoly(n,k); print(f"k={k} raw deg={Pk.degree()}"); sys.stdout.flush()
    co=Pk.all_coeffs()           # highest .. lowest
    assert all(c==0 for c in co[len(co)-k:]), "p^k does not divide"
    co=co[:len(co)-k]
    den=sp.ilcm(*[sp.Rational(c).q for c in co])
    ico=[sp.Integer(sp.Rational(c)*den) for c in co]
    Q=sp.Poly(ico, p)
    print(f"   P_(10,{k}): deg={Q.degree()} integer coeffs, #roots in (0,1)="
          f"{sp.polys.polytools.count_roots(Q,0,1)}"); sys.stdout.flush()
    globals()[f"Q{k}"]=Q
print("\nexact rational windows:")
for lo,hi in [(H(82,100),H(94,100)),(H(96,100),H(99,100)),(H(81,100),H(95,100))]:
    print(f"  ({lo},{hi}): #P1={sp.polys.polytools.count_roots(Q1,lo,hi)}"
          f"  #P3={sp.polys.polytools.count_roots(Q3,lo,hi)}")
print("\nsigns of P3 at exact rationals:", [(str(s), int(sp.sign(Q3.eval(s))))
      for s in [H(80,100),H(82,100),H(94,100),H(96,100),H(99,100)]])
