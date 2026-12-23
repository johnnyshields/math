"""Resummation of the whole baseline into the J_b form (ph:gradient, ph:ordinary-baseline).

Paper section `app:physical`, ph:gradient.  The keyed form of the whole baseline has, for the
coefficient of T_n, the sum over j >= n, j - k <= n - tau of dA(j, k) R_{j-k+M+tau-n}; the paper's
form is J_{M-n+1+tau} = sum_D C(b, D) R_{D+b-1} with C(b, D) = -sum_{k >= b} dA(k+D, k).  The two
differ for individual pairs (V, V') of coequal diagrams.  For each ordered coequal pair at span M,
every tau and the listed n, the check asserts, by exact rank over the rationals, that their
difference (as a linear form in the symbols dA(j, k, l) = A_V(j,k) R_l - A_V'(j,k) R_l) lies in the
span of the actual relations: the duplicate column and row determinant relations, the equal
determinant relations, and, when V' is the half-turn rotation of V, the transposition symmetry
A_V'(j,k) = A_V(M-k, M-j).  Without the rotation relations the assertion fails.
Usage: check_landing_resum.py M n1,n2,...
"""
import sys, itertools
import sympy as sp
hs = sp.symbols('h1:20')


def profiles(M):
    out = []
    for n1 in range(1, M + 1):
        for r in itertools.product(range(1, M + 1), repeat=n1):
            n = n1 - 1
            for g in itertools.product(*[range(0, min(r[i], r[i + 1])) for i in range(n)]):
                zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
                xi = [zeta[i] + r[i] for i in range(n + 1)]
                if xi[0] == M:
                    out.append((tuple(xi), tuple(zeta)))
    return out


def schur(p):
    h = lambda k: 0 if k < 0 else (1 if k == 0 else hs[k - 1])
    xi, ze = p
    return sp.expand(sp.Matrix(len(xi), len(xi), lambda i, j: h(xi[i] - ze[j])).det())
M = int(sys.argv[1]) if len(sys.argv) > 1 else 4
NS = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [0, 3]
groups={}
for p in profiles(M): groups.setdefault(schur(p),[]).append(p)
def atoms_idx():
    pass
res={}
for grp in groups.values():
  for V,W in itertools.permutations(grp,2):
    for tau in (0,1):
      for n in NS:
        idx={}
        def a(side,j,k,l):
            key=(side,j,k,l)
            if key not in idx: idx[key]=len(idx)
            return idx[key]
        rels=[]
        sides=[(0,V),(1,W)]
        # target
        tgt={}
        for s,(xi,ze) in ((0,V),(1,W)):
            sg=1 if s==0 else -1
            for j in xi:
                for k in ze:
                    # lean
                    l=j+M+tau-k-n
                    if 1<=l<=M and 0<=k+l-M-tau<=j: tgt[a(s,j,k,l)]=tgt.get(a(s,j,k,l),0)+sg   # sign common -1 ignored
                    b=M-n+1+tau
                    if k>=b and 0<=j-k+b-1: 
                        l2=j-k+b-1
                        tgt[a(s,j,k,l2)]=tgt.get(a(s,j,k,l2),0)-sg
        for s,(xi,ze) in sides:
            for k in ze:
                for kp in ze:
                    if k!=kp:
                        rels.append({a(s,j,k,j-kp):1 for j in xi if j-kp>=0})
            for j in xi:
                for jp in xi:
                    if j!=jp:
                        rels.append({a(s,j,k,jp-k):1 for k in ze if jp-k>=0})
        # det equalities
        def colrel(s,xi,k): return {a(s,j,k,j-k):1 for j in xi if j-k>=0}
        base=colrel(0,V[0],V[1][0])
        for s,(xi,ze) in sides:
            for k in ze:
                if (s,k)==(0,V[1][0]): continue
                d=dict(colrel(s,xi,k))
                for kk,v in base.items(): d[kk]=d.get(kk,0)-v
                rels.append(d)
            for j in xi:
                d={a(s,j,k,j-k):1 for k in ze if j-k>=0}
                for kk,v in base.items(): d[kk]=d.get(kk,0)-v
                rels.append(d)
        for D in range(0,M+1):
            for l in range(0,2*M+1):
                d={}
                for s,(xi,ze) in sides:
                    sg=1 if s==0 else -1
                    for k in ze:
                        if k+D in xi: d[a(s,k+D,k,l)]=sg
                rels.append(d)
        # rotation relation
        def rot(p):
            xi,ze=p
            return (tuple(sorted(M-z for z in ze)[::-1]),tuple(sorted(M-x for x in xi)[::-1]))
        isrot = rot(V)==W
        if isrot:
            for j in W[0]:
                for k in W[1]:
                    for l in range(0,2*M+1):
                        if (M-k) in V[0] and (M-j) in V[1]:
                            rels.append({a(1,j,k,l):1,a(0,M-k,M-j,l):-1})
        N=len(idx)
        # all atoms may be created lazily; rebuild matrices
        Mx=sp.zeros(len(rels),N)
        for i,r in enumerate(rels):
            for kk,v in r.items(): Mx[i,kk]=v
        t=sp.zeros(1,N)
        for kk,v in tgt.items(): t[0,kk]=v
        r1=Mx.rank(); r2=Mx.col_join(t).rank()
        res[(tau,n)]=res.get((tau,n),[0,0]); res[(tau,n)][0]+=1; res[(tau,n)][1]+=(r1==r2)
        assert r1 == r2, ("not in the relation span", tau, n, V, W, isrot)
    print('done pair',V,W,flush=True) if False else None
for k in sorted(res): print(k,res[k])
print('check_landing_resum: PASS')
