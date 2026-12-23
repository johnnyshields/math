r"""Is an active empty-finer entry realized by an actual landing?  Usage:
check_empty_landing.py OUT 'J cells list' w.  For the empty mark of J, every Schur-equal pair (V, V')
of connected outers (span >= 3, equal span, at most OUT cells), E = V o_mu J, U = V' o_mu J, every
legal width-w mark on each, tests the whole-parent equality and the raised current (Jacobi-Trudi
determinants at three random integer letter sets).  A landing needs both."""
import sys, time

from _gluing_common import compose, empty_mark, intersection_mark, legal, schur, span
from check_two_copy_flags import diagrams, phases
J=frozenset(eval(sys.argv[2])); WID=int(sys.argv[3])
mu=empty_mark(J); assert legal(mu)
print('mark period',mu.period,'width',mu.width)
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
    mE=[om for om in marks(E) if legal(om) and om.width==WID]
    mU=[om for om in marks(U) if legal(om) and om.width==WID]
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
    for om in [o for o in marks(E) if legal(o) and o.width==WID]:
        for om2 in [o for o in marks(U) if legal(o) and o.width==WID]:
            S=span(E); Q=S-WID
            eqs=[];tq=[]
            for _ in range(3):
                h={k:rng.randint(2,9) for k in range(1,6*S+8)}
                eqs.append(jt_det(compose(ROW2,om),h)==jt_det(compose(ROW2,om2),h))
                tq.append(ca.raised_trace(E,Q,h)==ca.raised_trace(U,Q,h))
            print(sorted(V),sorted(V2),'whole-parent Schur equal:',all(eqs),'T_Q equal:',all(tq),flush=True)
