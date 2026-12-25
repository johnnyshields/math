"""Partial RSK recording evacuation on palindromic runs of identical ribbon blocks."""
from .pieri import *
from .tableau import rsk, unrsk, turn_p
from functools import cache
from random import Random
from itertools import product


@cache
def ev(w):
    P,Q=rsk(w)
    return unrsk(P,turn_p(Q,len(w)+2))


def ribbon_cuts(c,p):
    return tuple(i*p for i,t in enumerate(c,1) if t)


def segmentations(c,p):
    m=len(c)+1
    def add(i):
        if i==m:
            yield ()
            return
        for j in reversed(range(i+1,m+1)):
            if c[i:j-1]==c[i:j-1][::-1]:
                for q in add(j):
                    yield (j*p,)+q
    yield from add(0)


def flip(w,q):
    return sum((ev(w[i:j]) for i,j in zip((0,)+q,q)),())


def valid(c,p,w):
    for q in segmentations(c,p):
        z=flip(w,q)
        if all((z[j-1]>z[j])==c[j//p-1] for j in q[:-1]):
            yield q,z


def sample(pattern,n,seed):
    count=len(pattern)+1
    rng=Random(seed)
    for _ in range(n):
        indeg=Counter()
        adj=[[] for i in range(count)]
        for i,color in enumerate(pattern):
            x,y=(i+1,i) if color else (i,i+1)
            indeg[y]+=1; adj[x].append(y)
        ready=[i for i in range(count) if not indeg[i]]
        t=[None]*count
        for k in range(1,count+1):
            a=ready.pop(rng.randrange(len(ready)))
            t[a]=k
            for b in adj[a]:
                indeg[b]-=1
                if not indeg[b]:
                    ready.append(b)
        yield tuple(t)


def pattern(c,e):
    return e+sum(((b,)+e for b in c),())
