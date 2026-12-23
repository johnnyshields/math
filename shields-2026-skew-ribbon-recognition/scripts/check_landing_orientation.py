"""Orientation check for the resummation of the whole baseline (app:first-responses, ph:gradient).

For each ordered coequal pair (V, V') at span M, every tau and each listed n, with
dA(j, k, l) = A_V(j,k) R_l - A_V'(j,k) R_l, B_n the single-orientation baseline form
(j >= n, j - k <= n - tau, l = j - k + M + tau - n in [1, M]) and B'_n the baseline of the
half-turn rotated landing written in the original indices (k <= M - n in place of j >= n), the
check asserts, by exact rank over the rationals, that B_n - B'_n + J_{M-n+1+tau} lies in the span
of the duplicate row and column determinant relations and the equal-determinant and
equal-diagonal-sum relations alone, with no half-turn symmetry A_V'(j,k) = A_V(M-k,M-j) used.
The single orientation alone is also reported.  Usage: check_landing_orientation.py [M n1,n2,...]; defaults 4 and 1,2.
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
groups={}
for p in profiles(M): groups.setdefault(schur(p),[]).append(p)
def atoms_idx():
    pass

res={}
nd=0
def rotp(p):
    xi,ze=p
    return (tuple(sorted(M-z for z in ze)[::-1]),tuple(sorted(M-x for x in xi)[::-1]))
def run(M,NS):
  global nd
  for grp in groups.values():
   for V,W in itertools.permutations(grp,2):
    for tau in (0,1):
      for n in NS:
        idx={}
        def a(side,j,k,l):
            key=(side,j,k,l)
            if key not in idx: idx[key]=len(idx)
            return idx[key]
        sides=[(0,V),(1,W)]
        def add(d,k,v): d[k]=d.get(k,0)+v
        base={};rotb={};Jf={}
        b=M-n+1+tau
        for s,(xi,ze) in sides:
            sg=1 if s==0 else -1
            for j in xi:
                for k in ze:
                    D=j-k
                    l=D+M+tau-n
                    if 1<=l<=M and j>=n and D<=n-tau: add(base,a(s,j,k,l),sg)
                    # rotated landing: DeltaA'(j',k')=DeltaA(M-k',M-j'), original index (j,k)=(M-k',M-j')
                    if 1<=l<=M and k<=M-n and D<=n-tau: add(rotb,a(s,j,k,l),sg)
                    l2=D+b-1
                    c=(1 if k<b else 0)-(1 if j>M-b else 0)
                    if c and l2>=0: add(Jf,a(s,j,k,l2),(sg if VARIANT=='delta' else (1 if s==0 else 0))*c)
        rels=[]
        for s,(xi,ze) in sides:
            for k in ze:
                for kp in ze:
                    if k!=kp: rels.append({a(s,j,k,j-kp):1 for j in xi if j-kp>=0})
            for j in xi:
                for jp in xi:
                    if j!=jp: rels.append({a(s,j,k,jp-k):1 for k in ze if jp-k>=0})
        def colrel(s,xi,k): return {a(s,j,k,j-k):1 for j in xi if j-k>=0}
        b0=colrel(0,V[0],V[1][0])
        for s,(xi,ze) in sides:
            for k in ze:
                if (s,k)==(0,V[1][0]): continue
                d=dict(colrel(s,xi,k))
                for kk,v in b0.items(): d[kk]=d.get(kk,0)-v
                rels.append(d)
            for j in xi:
                d={a(s,j,k,j-k):1 for k in ze if j-k>=0}
                for kk,v in b0.items(): d[kk]=d.get(kk,0)-v
                rels.append(d)
        for D in range(0,M+1):
            for l in range(0,2*M+1):
                d={}
                for s,(xi,ze) in sides:
                    sg=1 if s==0 else -1
                    for k in ze:
                        if k+D in xi: d[a(s,k+D,k,l)]=sg
                rels.append(d)
        if USEROT and rotp(V)==W:
            for j in W[0]:
                for k in W[1]:
                    for l in range(0,2*M+1):
                        if (M-k) in V[0] and (M-j) in V[1]:
                            rels.append({a(1,j,k,l):1,a(0,M-k,M-j,l):-1})
        N=len(idx)
        def mat(rows):
            m=sp.zeros(len(rows),N)
            for i,r in enumerate(rows):
                for kk,v in r.items(): m[i,kk]=v
            return m
        R0=mat(rels).rank()
        rJ=mat(rels+[Jf]).rank()
        out=[]
        for name,vec in (('base',base),('rot',rotb),('diff',{k:base.get(k,0)-rotb.get(k,0) for k in set(base)|set(rotb)})):
            out.append(mat(rels+[Jf,vec]).rank()==rJ)
        isrot=rotp(V)==W
        cs={}
        for name,vec in (('base',base),('diff',{k:base.get(k,0)-rotb.get(k,0) for k in set(base)|set(rotb)})):
            for c in (1,-1,2,-2,sp.Rational(1,2),sp.Rational(-1,2),0):
                v={k:vec.get(k,0)-c*Jf.get(k,0) for k in set(vec)|set(Jf)}
                if R0==mat(rels+[v]).rank(): cs.setdefault(name,[]).append(c)
        spn=(R0==mat(rels+[base,rotb]).rank()) , mat(rels+[Jf]).rank()==mat(rels+[Jf,base,rotb]).rank() - 0
        inspan = mat(rels+[base,rotb]).rank()==mat(rels+[base,rotb,Jf]).rank()
        assert sp.Rational(-1) in cs.get('diff',[]), ('orientation difference is not -J', tau, n, V, W)
        nd+=1
        key=(tau,n,isrot); res.setdefault(key,[0,0,0,0,0]); r=res[key]; r[0]+=1
        for i,o in enumerate(out): r[1+i]+=o
        r[4]+= (rJ==R0)
VARIANT='delta'; USEROT=0; M=int(sys.argv[1]) if len(sys.argv) > 1 else 4; NS=[int(x) for x in (sys.argv[2] if len(sys.argv) > 2 else "1,2").split(",")]
run(M,NS)
print("pairs checked",nd)
print("(tau,n): [pairs, base in span(rels,J), rot, sum, J in span(rels)]")
for k in sorted(res): print(k,res[k])
print('check_landing_orientation: PASS')
