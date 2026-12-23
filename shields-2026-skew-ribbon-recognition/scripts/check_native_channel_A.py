"""Native-right channel: monomials of det T * adj T_{y0,x} with no f_0 factor.

For ports x_1 < ... < x_m in [0, 5] and y_1 = 0 < ... < y_m, disjoint, with T_{ab} = f_{x_a - y_b}
(f_0 = 1, f_k = 0 for k < 0), the script counts the monomials of det T * cof_{(x,y_0)} T, x != max,
with all 2m - 1 factors nonconstant.  Such monomials exist for m = 2 (30 over 20 cases) and m = 3 (34
over 8 cases) and not for m = 1; the question whether the flag conditions of the paper exclude these
port sets is open, so this settles only that the degree count alone does not exclude them.
"""
import itertools, sympy as sp
R=5
fv={k:sp.Symbol('f%d'%k) for k in range(1,2*R+2)}
def f(k): return 1 if k==0 else (0 if k<0 else fv[k])
def run(m):
    bad=[];tot=0
    for xs in itertools.combinations(range(0,R+1),m):
        for ys in itertools.combinations(range(0,R+1),m):
            if ys[0]!=0 or set(xs)&set(ys): continue
            M=max(xs)
            T=sp.Matrix(m,m,lambda a,b:f(xs[a]-ys[b]))
            d_=sp.expand(T.det())
            if d_==0: continue
            for x in xs:
                if x>=M: continue
                a=xs.index(x); b=0
                cof=sp.expand(T.cofactor(a,b))
                P=sp.Poly(sp.expand(d_*cof),*fv.values()) if cof!=0 else None
                if P is None: continue
                tot+=1
                for mon,c in P.terms():
                    if sum(mon)==2*m-1:
                        bad.append((xs,ys,x,M-x,mon,c))
    return tot,bad
EXPECTED = {1: (0, 0), 2: (20, 30), 3: (8, 34)}
for m in (1,2,3):
    tot,bad=run(m)
    print(m,"cases",tot,"nonconstant-only monomials",len(bad))
    for b in bad[:8]: print(b)
    assert (tot, len(bad)) == EXPECTED[m], (m, tot, len(bad))
