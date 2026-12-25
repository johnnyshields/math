"""A length-p marked displacement isolated as an independent increasing row."""
from .cyclic import L, profile, put, star, rsk, reading
from .tableau_controls import desc, enum, sample, filling
from .geometry import slots, physical, marks, words


def board(e,p):
    f,g = put(L,e,p),put(star(L),e,p)
    y,x = profile(f)
    a,b = profile(g)
    def joint(s,t,early):
        base = set(s)&set(t)
        diff = set(s)^set(t)
        return tuple(sorted(base|{i for i in diff if i+(p if early else -p) in diff}))
    return (joint(y,a,True),joint(x,b,False)),(f,g)


def detach(y,x,p,f,w):
    u,v = profile(f)
    left = v == x
    if left:
        i = y.index(next(iter(set(y)-set(u))))
        j = u.index(y[i]+p)
        special = j
    else:
        assert u == y
        j = x.index(next(iter(set(x)-set(v))))
        i = v.index(x[j]-p)
        special = i
    return left,i,j,tuple(a-(a>special) if a!=special else -1 for a in w)


def reattach(left,i,j,w):
    t=j if left else i
    return tuple(a+(a>=t) if a>=0 else t for a in w)


def records(y,x,p,left,i,j,w):
    sources = list(y[:i]+y[i+1:]) + [y[i]+(p if left else 0)]
    moves=[]
    hits=[]
    for k in range(len(w)+1):
        if sources[-1] in sources[:-1]:
            hits.append((k,sources.index(sources[-1])))
        if k<len(w):
            a=w[k]
            moves.append(sources[a])
            sources[a]+=1
    assert tuple(sources[:-1])==x[:j]+x[j+1:]
    assert sources[-1] == x[j]-(0 if left else p)
    return moves,hits


def sd(y,x,p,left,i,j,w,rules):
    moves,hits = records(y,x,p,left,i,j,w)
    eps = rules[int(not left)]
    return desc(tuple((v,eps if a<0 else 0) for v,a in zip(moves,w)))


def collision(y,x,p,left,i,j,w):
    # Latest overlap when the finishes are all distinct; earliest for starts.
    _,hits = records(y,x,p,left,i,j,w)
    if not hits:
        return None
    k,a = hits[-1 if left else 0]
    t=j if left else i
    assert a in (t-1,t)
    cut=range(k,len(w)) if left else range(k)
    word=list(w)
    for q in cut:
        if word[q] in (a,-1):
            word[q] = -1 if word[q]==a else a
    if left:
        j=2*a-j+1
    else:
        i=2*a-i+1
    return left,i,j,tuple(word)


def shuffle(y,x,p,left,i,j,w,rules):
    # Sort the distinct event keys of the new order by consecutive transpositions.
    # At each key exchange, exchange their *time* slots exactly if adjacent.
    moves,_ = records(y,x,p,left,i,j,w)
    def key(k,side):
        if w[k]>=0:
            return (moves[k],0,k)
        return (moves[k]+p*(int(side)-int(left)), rules[int(not side)],k)
    marked=[k for k,a in enumerate(w) if a<0]
    plain=sorted((k for k,a in enumerate(w) if a>=0),key=lambda z:key(z,left))
    pos=list(range(len(w)))
    word=list(w)
    for m in marked if left else reversed(marked):
        v, v1 = key(m,True),key(m,False)
        for h in reversed(plain) if left else plain:
            if v1<key(h,left)<v:
                a,b = pos[h],pos[m]
                if abs(a-b)==1:
                    word[a],word[b] = word[b],word[a]
                    pos[h],pos[m] = b,a
    return not left,i,j,tuple(word)


def transport(e,p,w,rules=(-1,1),inverse=False,verify=False,keep=False):
    (y,x),pair = board(e,p)
    f,g = pair[::-1] if inverse else pair
    state=detach(y,x,p,f,w)
    visits=[]
    target=desc(w)
    count=0
    while True:
        if keep:
            visits.append(state)
        count+=1
        other=shuffle(y,x,p,*state,rules)
        if verify:
            assert sd(y,x,p,*other,rules)==target
            assert shuffle(y,x,p,*other,rules)==state
        state=collision(y,x,p,*other)
        if state is None:
            out=reattach(*other)
            assert detach(y,x,p,g,out)==other
            if verify:
                filling(g,out)
                assert desc(out)==target
            return out,count,visits
        if verify:
            assert sd(y,x,p,*state,rules)==target
            assert collision(y,x,p,*state)==other
