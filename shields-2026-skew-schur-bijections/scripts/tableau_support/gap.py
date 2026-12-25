"""Local clock form of the length-p jump: a hole of width p, with a time interval."""
from .shuttle import *
from .residues import letters


def intervals(y,x,p,c,w):
    low = [0] if c in y else []
    high = []
    for t,v in enumerate(w,1):
        if v == c-1:
            low.append(t)
        if v == c+p:
            high.append(t)
    if c+p in x:
        high.append(len(w)+1)
    a = [t for t,v in enumerate(w,1) if v==c]
    if c in x:
        a.append(len(w)+1)
    b = [0] if c+p in y else []
    b += [t for t,v in enumerate(w,1) if v==c+p-1]
    assert len(low)==len(a)+1 and len(high)==len(b)+1
    # lower: two consecutive arrivals (or one final arrival); upper: the reverse
    j = next((j for j,v in enumerate(a) if low[j+1]<v),len(a))
    k = next((j for j in reversed(range(len(b))) if high[j]>b[j]),-1)
    bot = low[j],low[j+1] if j<len(a) else len(w)+1
    top = high[k] if k>=0 else 0,high[k+1]
    l = max(bot[0],top[0]); r=min(bot[1],top[1])
    assert l<r,(c,w,low,a,b,high,bot,top)
    return l,r, bot, top


def relocate(w, i, p):
    # All events in the open content interval pass the marked event in key order.
    # A neighboring time slot passes only when its values are not adjacent.
    old=w[i]
    new=old+p
    low,high=min(old,new),max(old,new)
    bins=[[] for _ in range(high-low-1)]
    for j,letter in enumerate(w):
        if low < letter < high:
            bins[letter-low-1].append(j)
    v=list(w)
    for bucket in bins if p>0 else reversed(bins):
        for j in bucket if p>0 else reversed(bucket):
            if abs(i-j)==1:
                v[i]=v[j]
                i=j
    v[i]=new
    assert desc(w)==desc(v)
    return v,i


def start(e,p,w,inverse=False):
    (y,x),pair=board(e,p)
    f,g=pair[::-1] if inverse else pair
    u,v = profile(f)
    d=next(iter(set(y)-set(u))) if x==v else next(iter(set(x)-set(v)))-p
    return y,x,d,0 if x==v else len(w)+1,list(letters(f,w)),g


def traverse(y,x,p,d,t,w,check=False):
    while True:
        lo,hi,bottom,top = intervals(y,x,p,d,w)
        assert t in (lo,hi),(d,t,w,lo,hi)
        s=hi if t==lo else lo
        yield d,t,s,tuple(w),bottom,top
        if s in (0,len(w)+1):
            break
        delta=1 if w[s-1]==d+p else -1
        if delta<0:
            assert w[s-1]==d-1
        old=w
        w,j = relocate(w,s-1,-delta*p)
        if check:
            assert relocate(w,j,delta*p)==(list(old),s-1)
        d+=delta
        t=j+1


def single_jump(y,x,p,d,t,w):
    """One reversible signed endpoint match. No path, orbit or count cache."""
    for d,t,s,v,_,_ in traverse(y,x,p,d,t,w):
        if s in (0,len(w)+1):
            return d,s,v


def step_word(u,w):
    loc=list(u)
    out=[]
    for i in w:
        out.append(loc[i])
        loc[i]+=1
    return out


def row_word(u,v,events):
    loc=list(u)
    out=[]
    for e in events:
        i=loc.index(e)
        out.append(i)
        loc[i]+=1
        assert i+1==len(loc) or loc[i]<loc[i+1]
    assert tuple(loc)==tuple(v)
    return tuple(out)


def between(y,x,p,f,g,w):
    """Use when deleting a length-p strip from the two ends has just two exits."""
    u,v=profile(f)
    y1,x1=profile(g)
    if tuple(x)==v:
        d=next(iter(set(y)-set(u)))
        t=0
    else:
        assert u==tuple(y)
        d=next(iter(set(x)-set(v)))-p
        t=len(w)+1
    d,s,events=single_jump(y,x,p,d,t,step_word(u,w))
    if s==0:
        assert tuple(sorted(set(y)-{d}|{d+p}))==y1 and tuple(x)==x1
    else:
        assert s==len(w)+1 and tuple(sorted(set(x)-{d+p}|{d}))==x1 and tuple(y)==y1
    return row_word(y1,x1,events)


def rectangle(h,b,e,p):
    """Return the enlarged board lists and the two punctures in the sorted gauge."""
    n=h+b
    def fill(y,z):
        return put(tuple(int(i in y)+2*int(i in z) for i in range(n)),e,p)
    y,z=set(range(h)),set(range(b))
    master=fill(y,z)
    a=fill(y-{h-1}|{h},z)
    t=fill(y,z-{b-1}|{b})
    return profile(master),a,t


def run(e,p,w,inverse=False,check=False):
    y,x,d,t,v,g=start(e,p,w,inverse)
    path=list(traverse(y,x,p,d,t,v,check))
    last=path[-1][3]
    loc=list(profile(g)[0]); labels=[]
    for a in last:
        j=loc.index(a)
        labels.append(j)
        loc[j]+=1
        assert j+1==len(loc) or loc[j]<loc[j+1]
    assert tuple(loc)==profile(g)[1] and desc(labels)==desc(w)
    return tuple(labels),path


def probe(e,p,w):
    z,path=run(e,p,w,check=True)
    assert run(e,p,z,True,True)==(w,[(d,s,t,a,b,c) for d,t,s,a,b,c in reversed(path)])
    q,n,_=transport(e,p,w)
    assert q==z,(e,p,w,z,q)
    return path
