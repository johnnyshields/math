"""Induced involutions of triples of empty-mark ribbon blocks."""
from .segments import *
from .gap import run
from .weak_counts import paths
from .gap import row_word


def ribbon(steps):
    return (3,)+tuple(1 if j else 2 for j in steps)+(0,)


def unroll(rows):
    return tuple(sorted(range(1,len(rows)+1),key=lambda i:rows[i-1]))


def rows(f,order):
    y,x=profile(f)
    at=[None]*len(order)
    i=0
    for r,(a,b) in enumerate(zip(y,x)):
        for _ in range(a,b):
            at[order[i]-1]=r
            i+=1
    return tuple(at)


def step(e,w):
    p=len(e)-1
    inverse=w[p-1]<w[p]
    assert inverse!=(w[2*p-1]<w[2*p])
    f=put(star(L) if inverse else L,e,p)
    trial=tuple(sorted(w))
    order=tuple(trial.index(v)+1 for v in w)
    u=unroll(run(e,p,rows(f,order),inverse)[0])
    return tuple(trial[i-1] for i in u)


def act(e,w,i):
    p=len(e)-1
    return w[:p*i]+step(e,w[p*i:p*(i+3)])+w[p*(i+3):]


def colors(p,w):
    return tuple(int(w[i-1]>w[i]) for i in range(p,len(w),p))


def graph(e,w):
    p=len(e)-1
    states={w}
    stack=[w]
    while stack:
        z=stack.pop()
        c=colors(p,z)
        for i in range(len(c)-1):
            if c[i]==c[i+1]:
                continue
            u=act(e,z,i)
            if u not in states:
                states.add(u); stack.append(u)
        if len(states)>100:
            break
    return states


def check(e):
    p=len(e)-1
    f=put(star(L),e,p)
    y,x=profile(f)
    st=Counter(); example=None
    for events in paths(y,x):
        w=unroll(row_word(y,x,events)); z=step(e,w)
        assert colors(p,w)==(0,1) and colors(p,z)==(1,0) and step(e,z)==w
        st['trials']+=1
        if w[0]>z[0] or w[-1]>z[-1]:
            st['nonmonotone']+=1
            if example is None:
                example=(w,z)
    print('ends',e,dict(st),example,flush=True)
    for n in (4,5):
        dist=Counter()
        for c in product((0,1),repeat=n-1):
            for w in sample(pattern(c,tuple(t==1 for t in e[1:-1])),12,111):
                dist[len(graph(e,w))]+=1
        print('components',n,dict(dist),flush=True)
