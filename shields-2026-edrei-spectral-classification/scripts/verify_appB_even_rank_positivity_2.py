r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

prop:app-even-positive at the ranks an R = 3 symbol cannot reach: a = 5, b = 2,
R = 5, even m in {2,4} with m < R.  This is the only place an even rank above 2
is genuinely exercised -- on an R = 3 symbol, m = 4 lies above the hook and
cD_{n,4} vanishes identically.

Same construction as verify_appB_even_rank_positivity.py: cD_{n,m} is rebuilt
from eq:candD out of the symbol coefficients d_j of D(z), the structural
endpoint factors of eq:app-full-factor are divided out, and positivity on the
open (0,1) is decided by an exact Sturm root count on the residual plus one
rational sample.  sympy exact rationals.
"""
import sympy as sp
p,x=sp.symbols('p x'); H=sp.Rational
def dlist(al,be,N):
    Dz=sp.prod([(1+a*x) for a in al])/sp.prod([(1-b*x) for b in be])
    P=sp.Poly(sp.expand(sp.series(Dz,x,0,N+1).removeO()),x)
    return [sp.expand(P.coeff_monomial(x**i)) for i in range(N+1)]
def Dfromd(dl,n,k):
    def dd(i): return dl[i] if 0<=i<len(dl) else sp.Integer(0)
    M=sp.zeros(n,n)
    for i in range(n):
        for j in range(n):
            idx=k+j-i
            if idx==0: M[i,j]=sp.Integer(1)
            elif idx>0: M[i,j]=p*dd(idx)
    return sp.expand(M.det())
# R=5 so even m=4 <= R is exercised
al=[1,2,3,4,5]; be=[H(1,2),H(1,3)]; R=5
dl=dlist(al,be,14)
tested = 0
saw_m4 = False
for m in [2,4]:
    for n in [6,7]:
        D=Dfromd(dl,n,m)
        assert D != 0, (m, n, "cD vanished at m <= R")
        Pp=sp.Poly(D,p)
        # eq:app-full-factor: strip the structural endpoint zeros before the
        # count, since count_roots is inclusive of [0,1].
        res = Pp; e0 = 0; e1 = 0
        while res.eval(H(0)) == 0:
            res = res.quo(sp.Poly(p, p)); e0 += 1
        while res.eval(H(1)) == 0:
            res = res.quo(sp.Poly(1-p, p)); e1 += 1
        nin=sp.polys.polytools.count_roots(res,H(0),H(1))
        assert nin == 0, (m, n, f"{nin} residual roots in [0,1]")
        assert res.eval(H(1,2)) > 0, (m, n, res.eval(H(1,2)))
        pos=all(Pp.eval(H(j,13))>0 for j in range(1,13))
        assert pos, (m, n)
        if m == 4:
            saw_m4 = True
        tested += 1
        print(f"a=5,b=2,R=5: m={m},n={n}: structural p^{e0}(1-p)^{e1} divided out, "
              f"residual roots in [0,1]={nin}, positive on (0,1)  OK")
assert tested > 0, "no configuration was exercised"
assert saw_m4, "the m=4 <= R case this file exists for was not reached"
print(f"\nprop:app-even-positive holds in all {tested} configurations, "
      f"including even rank m=4 < R=5: OK")
print()
print("ALL CHECKS PASSED")
