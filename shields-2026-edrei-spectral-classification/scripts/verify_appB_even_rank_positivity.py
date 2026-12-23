r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

prop:app-even-positive: for even m <= R and n >= m, cD_{n,m}(p) > 0 throughout
(0,1).

cD_{n,m} is rebuilt from eq:candD out of the Taylor coefficients d_j of the
symbol D(z) = prod(1+alpha z)/prod(1-beta z) -- the nonnegative sequence
eq:candD is written in, not the alternating coefficients of f(t) = D(-t).
Positivity is decided by an exact Sturm root count on the open interval
together with one rational sample point: a zero count of 0 plus a single
positive value is a proof of positivity on (0,1), where a grid of samples alone
would not be.

The hook minors Delta_{n,m}, Delta_{m,n} of thm:classification(1) are reported
alongside, since it is a strictly positive one of those that makes the Laplace
sum eq:app-Laplace strictly positive.

Ranks m = 4 on an R = 3 symbol vanish identically (m > R) and are recorded as
such; verify_appB_even_rank_positivity_2.py carries an R = 5 symbol where
m = 4 <= R is genuinely reached.  sympy exact rationals.
"""
import sympy as sp
p, x = sp.symbols('p x')
def dlist(al, be, N):
    Dz = sp.prod([(1+a*x) for a in al])/sp.prod([(1-b*x) for b in be])
    P = sp.Poly(sp.expand(sp.series(Dz, x, 0, N+1).removeO()), x)
    return [sp.expand(P.coeff_monomial(x**i)) for i in range(N+1)]
def Dfromd(dl, n, k):
    def dd(i): return dl[i] if 0 <= i < len(dl) else sp.Integer(0)
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k+j-i
            if idx == 0: M[i,j] = sp.Integer(1)
            elif idx > 0: M[i,j] = p*dd(idx)
    return sp.expand(M.det())
def Delt(dl, nn, kk):
    def dd(i): return dl[i] if 0 <= i < len(dl) else sp.Integer(0)
    return sp.expand(sp.Matrix(nn, nn, lambda i,j: dd(kk+j-i)).det())
H = sp.Rational
cases = [([1,2,3],[H(1,2),H(1,3)],"a=3,b=2,R=3"),
         ([1,2],[H(1,2),H(1,3),1],"a=2,b=3,R=3"),
         ([1,2,3],[H(1,2),H(1,3),1],"a=b=3,R=3")]
tested = 0
for al,be,tag in cases:
    R=max(len(al),len(be)); dl=dlist(al,be,14)
    print(f"\n-- {tag} --")
    for m in [2,4]:
        for n in [5,6]:
            if m>n: continue
            D=Dfromd(dl,n,m)
            if D==0:
                # eq:rational-cutoff: identical vanishing is expected exactly
                # above the hook, so a zero here must come with m > R.
                assert m > R, (tag, m, n, "cD vanished at m <= R")
                print(f"   m={m},n={n}: D==0, and m>R={R} as eq:rational-cutoff requires  OK")
                continue
            Pp=sp.Poly(D,p)
            # eq:app-full-factor: divide out the structural endpoint factors
            # p^{...} and (1-p)^{...} before counting.  count_roots is
            # inclusive of the endpoints, and cD carries a zero of order
            # k+delta0 at p=0, so counting on [0,1] without this would report
            # the structural zero and say nothing about the open interval.
            res = Pp
            e0 = 0
            while res.eval(H(0)) == 0:
                res = res.quo(sp.Poly(p, p)); e0 += 1
            e1 = 0
            while res.eval(H(1)) == 0:
                res = res.quo(sp.Poly(1-p, p)); e1 += 1
            # Exact: the residual has no root in the CLOSED [0,1] ...
            nin=sp.polys.polytools.count_roots(res,H(0),H(1))
            assert nin == 0, (tag, m, n, f"{nin} residual roots in [0,1]")
            # ... and one positive value, so its sign is + throughout, and
            # p^e0 (1-p)^e1 > 0 on the open interval carries cD with it.
            assert res.eval(H(1,2)) > 0, (tag, m, n, res.eval(H(1,2)))
            pos=all(Pp.eval(H(j,13))>0 for j in range(1,13))
            assert pos, (tag, m, n)
            w1,w2=Delt(dl,n,m),Delt(dl,m,n)
            # thm:classification(1): at least one hook minor is a strict witness
            assert (w1>0) or (w2>0), (tag, m, n, w1, w2)
            tested += 1
            print(f"   m={m},n={n} (m<=R={R}): structural p^{e0}(1-p)^{e1} divided out, "
                  f"residual roots in [0,1]={nin}, positive on (0,1)"
                  f"  Delta_(n,m)={w1} Delta_(m,n)={w2}  witness>0=True  OK")
assert tested > 0, "no even rank m <= R was exercised"
print(f"\nprop:app-even-positive holds in all {tested} configurations "
      f"with m <= R: OK")
print()
print("ALL CHECKS PASSED")
