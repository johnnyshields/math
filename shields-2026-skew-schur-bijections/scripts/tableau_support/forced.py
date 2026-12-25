"""Coarse outputs for a row cut off a box, allowing a movable unary tie rule."""
from .pieri import *
from .gap import single_jump
from .weak_counts import paths
from itertools import product


def trials(e,p,h,b,k,runs=30):
    ins,a,s=anchored(h,b,e,p)
    y,x=set(range(h)),set(range(b,b+h))
    z=shift(y,h-1,k)
    f=put(tuple(int(i in z)+2*int(i not in x) for i in range(h+b)),e,p)
    st,fi=profile(f)
    feed=paths(st,fi) if runs is None else (step_word(st,w) for w in throughout(f,runs))
    for w in feed:
        u,t=z,x
        ans=[]
        for i in reversed(range(k)):
            u=shift(u,h+i,-1)
            d,j,w=single_jump(*ins(u,t),p,(h-1+i)*p+a,0,w)
            assert j==len(w)+1
            r=(d-s)//p
            t=shift(t,r+1,-1)
            ans.append(r)
        yield tuple(ans)
