"""Sweep a virtual positive length-p jump through a standard graph trajectory."""
from collections import Counter
from .residues import desc, letters, L, enum, profile, put, star
from .tableau_controls import sample
from .geometry import slots


def jump(s,u,p):
    assert u in s and u+p not in s
    return (s-{u})|{u+p}


def sweep(start, end, p, right, u, word, traces=False):
    s = set(start if right else end)
    if not right:
        s = jump(s,u+p,-p)
    w = list(word)
    clock = 0 if right else len(word)
    steps = 0
    hits = Counter()
    while (clock<len(w) if right else clock>0):
        assert u in s and u+p not in s
        i = clock if right else clock-1
        v = w[i]
        hits[(i,u,right)] += 1
        steps += 1
        if traces:
            print('r' if right else 'l',u,i,v,'word',w)
        if not right:
            s = jump(s,v+1,-1)
        if v+1 == u:
            v,u = v+p,u-1
            right = v in s
        elif v == u+p:
            v,u = u,u+1
            right = u not in s
        w[i] = v
        if right:
            s = jump(s,v,1)
            clock = i+1
        else:
            clock = i
    assert jump(s,u,p)==set(end) if right else s==set(start)
    return right,u,tuple(w),steps,max(hits.values())


def parameters(e,p):
    f,g = put(L,e,p),put(star(L),e,p)
    y,x = [set(t) for t in profile(f)]
    yg,xg = [set(t) for t in profile(g)]
    (a,ca),(b,cb) = slots(f,p)
    if ca==1 and cb==2:
        return f,g,y,xg,False,p+b
    if ca==1 and cb==1:
        return f,g,jump(y,2*p+b,-p),x,True,p+b
    return None


def test(e,p,all=False):
    case = parameters(e,p)
    if not case:
        return
    f,g,y,x,d,u = case
    a = Counter()
    cnt=0
    for w in enum(f) if all else sample(f,30):
        c = letters(f,w)
        b,t,r,length,rep = sweep(y,x,p,d,u,c)
        particles=set(profile(g)[0])
        for move in r:
            particles=jump(particles,move,1)
        assert particles == set(profile(g)[1])
        assert [a%p for a in c] == [a%p for a in r]
        assert (not d,u,c) == sweep(y,x,p,not b,t,r)[:3]
        cnt+=1
        a['desc difference'] += desc(c)!=desc(r)
        a['longest'] = max(a['longest'],length)
        a['repeat'] = max(a['repeat'],rep)
    assert a['desc difference'] > 0
    print('tile',e,'pitch',p,'area',len(c),'cases',cnt,dict(a),flush=True)
