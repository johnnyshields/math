"""Consecutive jump transfers on ordinary templates, tested for coarse descents."""
from .gap import *
from itertools import combinations
from collections import Counter


def outer(diag,side):
    step = set(diag)
    return tuple(u for u in diag if u+side not in step)


def anchored(h,b,e,p):
    (a,ca),(s,cs)=slots(e,p)
    assert (ca,cs)==(1,2)
    def insert(y,x):
        return profile(put(tuple(int(i in y)+2*int(i not in x) for i in range(h+b)),e,p))
    return insert,a,s


def compare(e,p,d):
    y,x=profile(d)
    h,b=len(y),len(d)-len(y)
    insert,a,s=anchored(h,b,e,p)
    def step(y,x,u,c):
        w,z=insert(y-{u}|{u-1},x)
        r,t,c=single_jump(w,z,p,(u-1)*p+a,0,c)
        assert t==len(c)+1 and r%p==s
        v=(r-s)//p+1
        assert v in x and v-1 not in x
        return y-{u}|{u-1}, x-{v}|{v-1},v,c
    f=put(d,e,p)
    y,x=set(y),set(x)
    moves=[]
    for u in sorted(y):
        if u==0 or u-1 in y:
            continue
        a1=y-{u}|{u-1}
        for v in sorted(a1):
            if v==0 or v-1 in a1:
                continue
            moves.append((u,v))
    counts=Counter()
    if not moves:
        return counts,None
    bad=None
    for w in sample(f,12):
        c=step_word(profile(f)[0],w)
        for u,v in moves:
            y1,x1,o,c1=step(y,x,u,c)
            _,_,r,c2=step(y1,x1,v,c1)
            counts['pairs']+=1
            if (u<v)!=(o<r):
                counts['lost']+=1
                bad=(d,e,p,w,(u,v),(o,r))
    return counts,bad
