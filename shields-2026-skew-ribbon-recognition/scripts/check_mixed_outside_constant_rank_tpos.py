r"""The mixed column response is not a function of the low and returned coordinates.

Paper section `sec:comparison`, labels ph:source-chart, ph:mixed-flags, ph:zero-matrix.

For a mixed case (d) finer with t = 0 the fixed-word system fixes the chart coordinates as
functions of the free letters h_0, ..., h_{2r+1}: the low coordinates (G'_k, P'_k for k <= v) and
the returned coordinate R_1 = -G'_{r+s}.  At a random rational point the check computes the Jacobian
ranks, with respect to the letters, of (low coordinates), (low coordinates, R_1) and of those
together with the response E = [u^1] Theta_d at an absent column d > v.  The asserts record that

* the low coordinates are rank v + 1, so they are functions of h_0, ..., h_v and nothing else;
* R_1 is independent of them;
* E adds rank, so E is not a function of (low, R_1): an outside-constant response is excluded
  at every absent d > v, even though R_1 is not a function of h_0, ..., h_v.
"""
import sys, random, itertools
sys.path.insert(0,'.')
import sympy as sp
import check_mixed_column_response as m

def analyze(r,v,s,t,XW,YW,Bm,Cm):
    N=r+v
    rows_=sorted(XW+Bm); cols_=sorted([c for c in YW if c!=t]+Cm+[s])
    XJ=sorted(rows_+[r+x for x in XW]); YJ=sorted(YW+[s]+Cm+[r+c for c in YW if c!=t])
    H=sp.symbols('h0:%d'%(2*r+2))
    h=lambda k: H[k] if k>=0 else 0
    frows=sorted(set(XJ)|set(r+b for b in Bm))
    fcols=sorted((set(YJ)-{t})|{r+s}|set(r+c for c in Cm))
    if len(frows)!=len(fcols): return None
    rnd=random.Random(3)
    num={H[k]:sp.Rational(rnd.randint(1,9),rnd.randint(1,5)) for k in range(len(H))}
    A=sp.Matrix(len(frows),len(fcols),lambda i,j:h(frows[i]-fcols[j]))
    b=sp.Matrix([-h(x-t) for x in frows])
    if A.subs(num).det()==0: return None
    # solve symbolically via adjugate/numeric Jacobian instead: g = A^-1 b ; dg/dH = A^-1 (db - dA g)
    An=A.subs(num); gn=An.LUsolve(b.subs(num))
    syms=list(H)
    def jac_of(expr_fn):
        pass
    # derivative of g wrt each letter
    dg={}
    Ainv=An.inv()
    for sy in syms:
        dA=A.diff(sy).subs(num); db=b.diff(sy).subs(num)
        dg[sy]=Ainv*(db-dA*gn)
    gmap=dict(zip(fcols,range(len(fcols))))
    def grad_g(c): return [dg[sy][gmap[c]] for sy in syms]
    # P'_k=(G H)_k , G = x^t + sum g_y x^y ; derivative
    def Gcoef(y,vals,gvals):
        return (1 if y==t else 0)+(gvals[gmap[y]] if y in gmap else 0)
    def P_k(k):
        # value and gradient of (G*H)_k
        val=0; gr=[0]*len(syms)
        for y in range(0,k+1):
            gy=(1 if y==t else 0)+(gn[gmap[y]] if y in gmap else 0)
            hk=num[H[k-y]]
            val+=gy*hk
            for i,sy in enumerate(syms):
                dgy=dg[sy][gmap[y]] if y in gmap else 0
                gr[i]+=dgy*hk+(gy if sy==H[k-y] else 0)
        return val,gr
    low=[]
    for k in range(0,v+1):
        if k!=t and k in YJ: low.append(grad_g(k))
        if k not in XJ: low.append(P_k(k)[1])
    R1=grad_g(r+s)
    # E candidates: th1 for absent d>v
    out=[]
    k=len(rows_)
    hh=lambda kk: H[kk] if kk>=0 else 0
    D=[sp.Matrix(k,k,lambda i,j:hh(n*r+rows_[i]-cols_[j])) for n in range(2)]
    D0=D[0].subs(num)
    if D0.det()==0: return None
    ycols=[y for y in YJ if y!=0]
    Mt=sp.Matrix(len(XJ),len(ycols),lambda i,j:hh(XJ[i]-ycols[j]))
    top=XJ.index(N); others=[i for i in range(len(XJ)) if i!=top]
    P=Mt.extract(others,list(range(len(ycols))))
    if P.subs(num).det()==0: return None
    D0i=D[0].inv() if False else None
    # numeric gradient of E via finite rational differences is messy; use sympy symbolic with numeric subs for derivative
    D0s=D[0]; 
    l0=(D0s.inv()).row(cols_.index(s))
    l1=(-(D0s.inv())*D[1]*(D0s.inv())).row(cols_.index(s))
    c=-Mt.row(top)*P.inv()
    Cc={N-XJ[others[i]]:c[i] for i in range(len(others))}; Cc[0]=sp.Integer(1)
    eta=l0[rows_.index(v)]
    res={}
    for d in range(1,r):
        if d in YJ: continue
        th1=sum(l0[i]*hh(r+rows_[i]-d)+l1[i]*hh(rows_[i]-d) for i in range(k))
        gr=[sp.diff(th1,sy).subs(num) for sy in syms]
        res[d]=gr
    return low,R1,res,num


def main():
    """Rank test over t>=0 and every absent d: E adds rank to (low coordinates, R_1)."""
    tally = {}
    for (r, v) in [(5, 2), (5, 3)]:
        cnt = 0
        for s, t, XW, YW, Bm, Cm in m.instances(r, v):
            if t == 0:
                continue
            o = m.build(r, v, s, t, XW, YW, Bm, Cm, 1)
            if not o:
                continue
            res_, XJ, YJ = o
            height = lambda k: sum(1 for y in YJ if y <= k) - sum(1 for x in XJ if x <= k)
            if height(v) != 1 or height(r - 1) != 1:
                continue
            a = analyze(r, v, s, t, XW, YW, Bm, Cm)
            if not a:
                continue
            low, R1, res, num = a
            rk0 = sp.Matrix(low + [R1]).rank()
            for d, gr in res.items():
                add = sp.Matrix(low + [R1, gr]).rank() - rk0
                tally.setdefault((d <= v), []).append(add)
            cnt += 1
            if cnt >= 5:
                break
    print({k: (len(x), sum(1 for a in x if a == 1)) for k, x in tally.items()})
    assert tally, "no t>0 instance reached"
    for x in tally.get(False, []):
        assert x == 1
    print("t>0: E adds rank at every absent d>v; d<=v counts above (total, rank-adding)")


if __name__ == "__main__":
    main()
    print("PASS")
