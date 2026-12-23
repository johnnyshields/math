r"""Is the BANK-37 candidate (J of 9 cells, case-(a) mark of period 5 and width 3, (s,t) = (2,0),
w = 1, terminal active entry (P5, G4) with s + t != v) realized by an actual landing?

The first matrix depends on (J, mu, w) only, so realizability turns on the outer pair.  For every
Schur-equal pair (V, V') of connected outers with span >= 3, equal span and at most OUT cells
(argv[1], default 5), compose E = V o_mu J and U = V' o_mu J, take every legal width-1 mark on each,
and test the two landing conditions that can be tested: equal whole parents s(Row_2 o_omega E) =
s(Row_2 o_omega' U) (Jacobi-Trudi determinants at three random integer letter sets) and the raised
current T_Q(E) = T_Q(U).  Source-minimality of (V, mu) is not imposed.  Prints, per pair, whether
both hold; a landing needs both."""
import sys, time

from _gluing_common import compose, empty_mark, intersection_mark, legal, schur, span
from check_two_copy_flags import diagrams, phases
J=frozenset([(-5, 2), (-4, 2), (-3, 1), (-3, 2), (-2, 0), (-2, 1), (-1, 0), (-1, 1), (0, 0)])
mu=intersection_mark(J,(-3,2)); assert mu.case=='a' and legal(mu) and mu.period==5 and mu.width==3
def marks(E):
    yield empty_mark(E)
    for c in E:
        try: yield intersection_mark(E,c)
        except AssertionError: pass
OUT=int(sys.argv[1]) if len(sys.argv)>1 else 5
classes={}
for V in diagrams(OUT):
    if span(V)>=3: classes.setdefault(schur(V),[]).append(V)
pairs=[(vs[i],vs[j]) for vs in classes.values() for i in range(len(vs)) for j in range(i+1,len(vs)) if span(vs[i])==span(vs[j])]
print('pairs',len(pairs),flush=True)
found=0; t0=time.time()
for V,V2 in pairs:
    E=compose(V,mu); U=compose(V2,mu)
    mE=[om for om in marks(E) if legal(om) and om.width==1 and om.period>=1]
    mU=[om for om in marks(U) if legal(om) and om.width==1]
    print(sorted(V),sorted(V2),'|E|',len(E),'marksE w=1:',len(mE),'marksU w=1:',len(mU),flush=True)
    if mE and mU: found+=1
print('pairs with legal width-1 marks on both E and U (whole-parent Schur equality NOT checked):',found, time.time()-t0)


import random
from fractions import Fraction
import check_activation_current as ca
ROW2=frozenset({(0,0),(0,1)})
rng=random.Random(3)
def jt_det(D,h):
    X,Y=betas(D); n=len(X)
    M=[[Fraction(ca.hval(h,x-y)) for y in Y] for x in X]
    det=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return Fraction(0)
        if p!=c: M[c],M[p]=M[p],M[c]; det=-det
        det*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            if f: M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return det
from check_two_copy_flags import betas
print('--- whole-parent Schur equality (JT det at 3 random letter sets) and current equality')
for V,V2 in pairs:
    E=compose(V,mu); U=compose(V2,mu)
    for om in [o for o in marks(E) if legal(o) and o.width==1]:
        for om2 in [o for o in marks(U) if legal(o) and o.width==1]:
            S=span(E); Q=S-1
            eqs=[];tq=[]
            for _ in range(3):
                h={k:rng.randint(2,9) for k in range(1,6*S+8)}
                eqs.append(jt_det(compose(ROW2,om),h)==jt_det(compose(ROW2,om2),h))
                tq.append(ca.raised_trace(E,Q,h)==ca.raised_trace(U,Q,h))
            print(sorted(V),sorted(V2),'whole-parent Schur equal:',all(eqs),'T_Q equal:',all(tq),flush=True)
