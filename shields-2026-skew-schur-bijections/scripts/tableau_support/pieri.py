"""Commutation of a simultaneous p-horizontal strip and one ordinary step."""
from collections import Counter

from .gap import L, star, put, profile, desc, step_word, slots
from .long_jumps import throughout
from .compose import anchored


def shift(s,x,d):
    return ((s-{x})|{x+d}) if x in s and x+d not in s else None


def between(s,t,p):
    # Find the unique increasing p-strip with these endpoints, if any.
    if s is None or t is None:
        return None
    f=[]
    active=set(s)
    for x in range(min(s|t),max(s|t)+1):
        if x in active and x not in t:
            if x+p in active:
                return None
            f.append(x)
            active.remove(x)
            active.add(x+p)
    return tuple(f) if active==t else None


def apply(s,f,p):
    for x in f:
        s=shift(s,x,p)
        assert s is not None
    return s


def choices(s,t,a,p):
    out=[]
    for k in range(a%p,max(t),p):
        u=between(s,shift(t,k+1,-1),p)
        if u is not None:
            out.append((True,k,u))
        v=between(shift(s,k,1),t,p)
        if v is not None:
            out.append((False,k,v))
    return out


def trace(y,x,p,f,word,up=True,limit=500):
    w=list(word)
    cut=0 if up else len(w)
    before=set(y) if up else set(apply(set(x),tuple(v+p for v in reversed(f)),-p))
    for _ in range(limit):
        yield (up,cut,f,tuple(w))
        if cut==(len(w) if up else 0):
            return
        i=cut if up else cut-1
        if up:
            a=before
            b=shift(apply(a,f,p),w[i],1)
        else:
            a=shift(before,w[i]+1,-1)
            b=apply(before,f,p)
        z=choices(a,b,w[i],p)
        if len(z)!=2:
            raise AssertionError((a,b,p,f,up,w[i],z))
        z.remove((up,w[i],f))
        down,w[i],f=z[0]
        up=not down
        before=shift(a,w[i],1) if up else a
        cut=i+int(up)


def starts(e,p,d,k):
    y,x=map(set,profile(d))
    insert,a,b=anchored(len(y),len(d)-len(y),e,p)
    from itertools import combinations
    for moves in combinations(range(len(d)-1),k):
        z=y
        for v in moves:
            z=shift(z,v,1)
            if z is None:
                break
        if z is None or any(i>j for i,j in zip(sorted(z),sorted(x))):
            continue
        f=put(tuple(int(i in z)+2*int(i not in x) for i in range(len(d))),e,p)
        for w in throughout(f,3):
            yield (*insert(y,x),p,tuple(a+p*v for v in moves),step_word(profile(f)[0],w))
