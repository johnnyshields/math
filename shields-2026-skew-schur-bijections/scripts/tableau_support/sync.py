from .pieri import *
from .gap import relocate


def at(y,x,p,f,w,t):
    z=y
    for i in range(len(w)+1):
        if i==t:
            for a in f:
                z=shift(z,a,p)
                if z is None:
                    return False
        if i!=len(w):
            z=shift(z,w[i],1)
            if z is None:
                return False
    return z==x


def onestep(y,x,p,f,w,cut=0,up=True):
    i=cut if up else cut-1
    a=y
    for v in w[:i]:
        a=shift(a,v,1)
    if up:
        b=shift(apply(a,f,p),w[i],1)
    else:
        b=apply(shift(a,w[i],1),f,p)
    z=choices(a,b,w[i],p)
    z.remove((up,w[i],f))
    right,u,g=z[0]
    if u==w[i]:
        return i+int(not right),not right,g,w
    q,j=relocate(w,i,u-w[i])
    good=[(j+i,bool(i),g,q) for i in (0,1) if at(y,x,p,g,q,j+i)]
    if len(good)!=1:
        return (None,i,a,b,(up,w[i],f),(right,u,g),q,j,good)
    return good[0]


def trysync(y,x,p,f,w):
    t=0; up=True
    y,x=set(y),set(x)
    seen=set()
    for _ in range(800):
        if (t,up,tuple(w),f) in seen:
            return ('loop',)
        seen.add((t,up,tuple(w),f))
        if (t==len(w) and up) or (t==0 and not up):
            return ('pass' if up else 'wrong end',len(seen))
        step=onestep(y,x,p,f,w,t,up)
        if step[0] is None:
            return ('bad',y,x,w,step)
        t,up,f,w=step
    return ('long',)
