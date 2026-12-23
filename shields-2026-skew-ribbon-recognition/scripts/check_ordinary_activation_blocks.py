"""Exact check of the ordinary-activation identity on random ordinary block data.

Paper section: Finite comparisons on actual composition charts, ph:ordinary-activation.

For random lists B+, C+, B-, C- (with the interlacing and mark-containment conditions), a width w,
period r, and phases s, t, builds the sorted Jacobi-Trudi matrices of the source E, of the
two-copy diagram Z = Row_2 o E and of the mark W with exact integer letters and the symbol x for
h_w, and asserts  B G_Q = W s_Z + (d_x B) s_E^2  as a polynomial identity in x, where
B = (-1)^(alpha+beta) det JT(B+, C+), W = B dA - A dB, and G_Q = (adj A K adj A)_{zeta=0, xi=S}.
Requires sympy; run with `python -I`.
"""
import random, itertools, sys
import sympy as sp
x = sp.Symbol('x')
def sgn_sort(vals): return sorted(vals, reverse=True)
def run(seed):
    rnd = random.Random(seed)
    w = rnd.randint(2,5); r = w+rnd.randint(1,4)
    s = rnd.randint(1,w); t = rnd.randint(0,w-1)
    p = rnd.randint(0,2); m = rnd.randint(0,2)
    candB = [k for k in range(1,w+1) if k!=s]; candC=[k for k in range(0,w+1) if k!=t]
    if p>len(candB) or p>len(candC) or m>r-w-1: return None
    Bp = sgn_sort(rnd.sample(candB,p));
    if s<w and w not in Bp: return None
    Cp = sgn_sort(rnd.sample(candC,p))
    if any(b<c for b,c in zip(Bp,Cp)): return None
    Bm = sgn_sort(rnd.sample(range(w+1,r),m)); Cm = sgn_sort(rnd.sample(range(w+1,r),m))
    if any(b<c for b,c in zip(Bm,Cm)): return None
    hv = {k: sp.Integer(rnd.randint(2,9)) for k in range(-1,3*r+3)}
    for k in range(-1,3*r+3):
        if k<0: hv[k]=0
        elif k==0: hv[k]=1
    hv[w]=x
    h=lambda k: hv.get(k,0) if k>=0 else 0
    JT=lambda X,Y: sp.Matrix(len(X),len(Y),lambda i,j:h(X[i]-Y[j]))
    XE=sgn_sort(Bp+Bm+[r+b for b in Bp]+[r+s]); YE=sgn_sort([r+c for c in Cp]+Cm+Cp+[t])
    if len(set(XE))<len(XE) or len(set(YE))<len(YE): return None
    A_=JT(XE,YE); sE=sp.expand(A_.det())
    if sE==0: return None
    Q=r
    K=sp.Matrix(len(XE),len(YE),lambda i,j:h(Q+XE[i]-YE[j]))
    adj=A_.adjugate()
    jz=YE.index(0) if 0 in YE else None
    iS=XE.index(r+w)
    if jz is None: return None
    G=sp.expand((adj*K*adj)[jz,iS])
    XW=sgn_sort(Bp+[s]); YW=sgn_sort(Cp+[t])
    A=sp.expand(JT(XW,YW).det())
    XB=[k for k in XW if k!=s]; YB=[k for k in YW if k!=t]
    sign=(-1)**(XW.index(s)+YW.index(t))
    B=sp.expand(sign*JT(XB,YB).det()) if XB else sp.Integer(sign)
    if XB==[]: B=sp.Integer(sign)
    XZ=sgn_sort(Bp+Bm+[r+b for b in Bp+Bm]+[2*r+b for b in Bp]+[2*r+s])
    YZ=sgn_sort(Cp+Cm+[r+c for c in Cp+Cm]+[2*r+c for c in Cp]+[t])
    if len(set(XZ))<len(XZ) or len(set(YZ))<len(YZ): return None
    sZ=sp.expand(JT(XZ,YZ).det())
    dA=sp.diff(A,x); dB=sp.diff(B,x); Wr=B*dA-A*dB
    lhs=sp.expand(B*G); rhs=sp.expand(Wr*sZ+dB*sE**2)
    PO=JT(sgn_sort(Bm),sgn_sort(Cm)).det() if Bm else 1
    C_=sp.expand(PO)
    print('  sE/(ABC):',sp.cancel(sE/(A*B*C_)),' sZ/(B^3C^2*?)',sp.cancel(sZ/(B**3*C_**2)))
    return (sp.expand(lhs-rhs)==0, sp.expand(lhs+rhs)==0 and lhs!=0, (w,r,s,t,Bp,Cp,Bm,Cm), B, Wr)
ok=bad=0
for seed in range(int(sys.argv[1]) if len(sys.argv)>1 else 40):
    res=run(seed)
    if res is None: continue
    print(seed,res[0],res[2], 'B=',res[3])
    ok+=res[0]; bad+=not res[0]
print("ok",ok,"bad",bad)
assert bad==0 and ok>0
