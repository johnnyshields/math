"""Independent finite counts for unsigned one-box growth of padded outers."""
from collections import Counter
from functools import cache
from .gap import L, put, star, profile, slots, single_jump, step_word, desc


def paths(y,x):
    if y==x:
        yield ()
        return
    for i,a in enumerate(y):
        if a<x[i] and (i+1==len(y) or y[i+1]>a+1):
            for w in paths(y[:i]+(a+1,)+y[i+1:],x):
                yield (a,)+w


def tally(e,p):
    f=put(L,e,p)
    y,x=profile(f)
    h,b=profile(L)
    (a,t),(c,z)=slots(e,p)
    results=Counter(); mass=Counter(); edges=Counter()
    gates={}
    for side,token,tag,domain in (('A',t,a,set(h)), ('B',z,c,set(range(4))-set(b))):
        for i in domain:
            if i+1 in domain or i==3:
                continue
            q=p*i+tag
            bottom=token==1
            v=tuple(sorted((set(y)-{q})|{q+p})) if bottom else y
            w=x if bottom else tuple(sorted((set(x)-{q+p})|{q}))
            if all(l<=r for l,r in zip(v,w)):
                gates[q,bottom]=(side,i,v,w)
    for (q,bottom),(side,i,v,w) in gates.items():
        for word in paths(v,w):
            d,j,out=single_jump(y,x,p,q,0 if bottom else len(word)+1,word)
            s,k,u,r=gates[d,j==0]
            assert desc(out)==desc(word)
            results[side,i]+=1
            mass[side]+=1
            edges[side+i*'_',s+k*'_']+=1
    print('p',p,'types',t,z,'gate counts',dict(results),'sums',dict(mass),'transitions',dict(edges))
    assert (mass['A']==mass['B']) == (t!=z)
