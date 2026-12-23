r"""Paper section 11 (Cross-rank increments and ordered subclasses) -- sec:increments,
and paper appendix C (Operator identities, nonlinearity, and counterexamples) -- app:operators.

Two independent cross-checks, on code paths distinct from the per-section
scripts:

  prop:app-cross-rank  q=1/2, n=10 rank-1 and rank-3 roots, and the failure of
                       cross-rank interlacing                          [mpmath]
  thm:q-rank-order     the rate eq:q-rate,
                       p_q - p_{q,k} ~ 2 M_q/((1-q)(1+M_q)^2) q^(k+1/2) [mpmath]

The q-rate route here is genuinely independent of verify_qmodel.py: the
band endpoint M_{q,k} is located by a coarse grid followed by golden-section
maximization, rather than by findroot on L_k'.

The pencil coefficients are rebuilt from the q-Pochhammer product rather than
transcribed, and the rank-3 staircase determinant is expanded by hand from the
3x3 cofactor formula on polynomial coefficient lists.
"""
import mpmath as mp
mp.mp.dps = 60

# ---------- prop:app-cross-rank ----------
print("=== q=1/2, n=10 cross-rank roots + interlacing failure "
      "(prop:app-cross-rank) ===")
q = mp.mpf(1)/2; N=14
def dq(q,nf,N):
    c=[mp.mpf(1)]+[mp.mpf(0)]*N
    def mul(c,fac):
        o=[mp.mpf(0)]*(N+1)
        for i in range(N+1):
            if c[i]==0: continue
            for j in range(N+1-i): o[i+j]+=c[i]*fac[j]
        return o
    for m in range(nf):
        qm=q**m; num=[mp.mpf(0)]*(N+1); num[0]=mp.mpf(1); num[1]=qm
        c=mul(c,num); c=mul(c,[qm**j for j in range(N+1)])
    return c
d=dq(q,60,N); fc=[d[m]*(-1)**m for m in range(N+1)]
def Bp(fc,n):
    B=[[mp.mpf(1)]]
    for k in range(1,n+1):
        acc=[mp.mpf(0)]*(k+1)
        for m in range(1,k+1):
            for i,cc in enumerate(B[k-m]): acc[i]-=fc[m]*cc
        B.append(([mp.mpf(0)]+acc[:k])[:k+1])
    return B
B=Bp(fc,12)
def pm(a,b):
    o=[mp.mpf(0)]*(len(a)+len(b)-1)
    for i,ai in enumerate(a):
        for j,bj in enumerate(b): o[i+j]+=ai*bj
    return o
def ps(a,b):
    L=max(len(a),len(b)); o=[mp.mpf(0)]*L
    for i in range(L):
        if i<len(a): o[i]+=a[i]
        if i<len(b): o[i]-=b[i]
    return o
def roots_upper(coeffs):
    r=mp.polyroots([c for c in reversed(coeffs)],maxsteps=600,extraprec=400)
    r=sorted([x.real for x in r if abs(x.imag)<1e-18])
    return r,[x for x in r if x>mp.mpf('0.5000001')]
_,u1=roots_upper(B[10][1:])              # rank1: P_{10,1}=B_10/p
M=[[B[10-i+j] for j in range(1,4)] for i in range(1,4)]
a,b,c=M[0]; d_,e,f_=M[1]; g,h,ii=M[2]
D103=ps(pm(a,ps(pm(e,ii),pm(f_,h))), ps(pm(b,ps(pm(d_,ii),pm(f_,g))), pm(c,ps(pm(d_,h),pm(e,g)))))
P103=D103[3:]
while len(P103)>1 and abs(P103[-1])<mp.mpf(10)**-40: P103.pop()
_,u3=roots_upper(P103)
print("  rank-1 upper:", [mp.nstr(x,8) for x in u1])
print("  rank-3 upper:", [mp.nstr(x,8) for x in u3])
# Pin the root COUNTS before comparing values: zip() truncates silently, so a
# short or long list would otherwise slip past the tolerance check.
assert len(u1)==4, f"expected 4 rank-1 roots above 1/2, got {len(u1)}"
assert len(u3)==3, f"expected 3 rank-3 roots above 1/2, got {len(u3)}"
assert max(abs(g_-pv) for g_,pv in zip(u1,[0.6861306,0.8383229,0.9363030,0.9816236]))<5e-6
assert max(abs(g_-pv) for g_,pv in zip(u3,[0.8092651,0.9509697,0.9906524]))<5e-6
found=any(len([x for x in u1 if u3[j]<x<u3[j+1]])>=2 for j in range(len(u3)-1))
assert found; print("  interlacing failure witnessed  CONFIRMED")

# ---------- eq:q-rate ----------
print("=== q-rate constant (thm:q-rank-order, eq:q-rate) ===")
def qp(a,q,n=mp.inf): return mp.qp(a,q,n) if n is not mp.inf else mp.qp(a,q)
def Phi(qv,k,s): return (qp(qv/s,qv,k)/qp(-qv/s,qv,k))*(qp(s,qv)/qp(-s,qv))
def Mqk(qv,k):
    f=lambda s:-Phi(qv,k,s); Ns=400; bs,bv=None,mp.inf
    for ii in range(1,Ns):
        s=qv+(1-qv)*mp.mpf(ii)/Ns; v=f(s)
        if v<bv: bv,bs=v,s
    lo,hi=max(qv,bs-(1-qv)/Ns),min(1,bs+(1-qv)/Ns)
    for _ in range(120):
        m1=lo+(hi-lo)*mp.mpf('0.382'); m2=lo+(hi-lo)*mp.mpf('0.618')
        if f(m1)<f(m2): hi=m2
        else: lo=m1
    return Phi(qv,k,(lo+hi)/2)
for qv in [mp.mpf('0.3'),mp.mpf('0.5'),mp.mpf('0.7')]:
    Mq=(qp(mp.sqrt(qv),qv)/qp(-mp.sqrt(qv),qv))**2; Pq=1/(1+Mq)
    C=2*Mq/((1-qv)*(1+Mq)**2); prev=None
    for k in [5,9,13,17]:
        ratio=(Pq-1/(1+Mqk(qv,k)))*qv**(-(k+mp.mpf(1)/2)); rel=abs(ratio-C)/abs(C)
        if prev is not None: assert rel<prev
        prev=rel
    print(f"  q={mp.nstr(qv,2)}: C={mp.nstr(C,7)}  rel_err(k=17)={mp.nstr(rel,3)}  converging  CONFIRMED")

print("\nALL CHECKS PASSED")
