from .compose import *
from .gap import step_word
from random import Random


def throughout(f,k):
    y,x=profile(f)
    n=sum(x)-sum(y)
    rng=Random(92137)
    for _ in range(k):
        u=list(y)
        word=[]
        for _ in range(n):
            i=rng.choice([i for i,j in enumerate(u) if j<x[i] and (i+1==len(u) or j+1<u[i+1])])
            word.append(i)
            u[i]+=1
        yield tuple(word)


def hook_profiles(h,b,e,p,wanted):
    insert,a,s=anchored(h,b,e,p)
    y,x=set(range(h)),set(range(b,b+h))
    y0,x0=insert(y,x)
    c=Counter()
    for t in range(0,min(wanted,h)):
        u=h-t-1
        if u+wanted>=h+b:
            continue
        y1=y-{u}|{u+wanted}
        coarse=tuple(int(i in y1)+2*int(i not in x) for i in range(h+b))
        f=put(coarse,e,p)
        for w in throughout(f,15):
            v,j,other=single_jump(y0,x0,p*wanted,p*u+a,0,step_word(profile(f)[0],w))
            side=(j==0)
            u2=(v-(a if side else s))//p
            t2=h-u2-1 if side else u2+wanted-b
            assert (t2-t)%2==side
            c[t,'same' if side else 'opposite',t2]+=1
    return c
