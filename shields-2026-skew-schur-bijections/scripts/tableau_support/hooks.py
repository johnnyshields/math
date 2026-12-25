"""A p-hook packet crossing a tableau, for the three-cell corner outer."""
from .cyclic import L, put, star, profile, reading
from .geometry import physical


def model(e,p):
    f = put(L,e,p)
    g = put(star(L),e,p)
    y,x = map(set,profile(f))
    a,b = map(set,profile(g))
    # Bring the two variable receipts to the same precursor. For Y take
    # the earlier of the changed visits; for X the later one.
    def sort_shift(s,t,early):
        out=s&t
        for u in s^t:
            if (u+p if early else u-p) in s^t:
                out.add(u)
        return sorted(out)
    y0 = sort_shift(y,a,True)
    x0 = sort_shift(x,b,False)
    def shape(u,v):
        return {(-i,j-i) for i,(r,s) in enumerate(zip(u,v)) for j in range(r,s)}
    board = shape(y0,x0)
    assert len(board) == len(physical(f))+p
    result = []
    for a in (f,g):
        u,v = profile(a)
        assert (list(u)==y0) != (list(v)==x0)
        w = shape(u,v)
        k = board-w
        assert len(k)==p and w<=board
        result.append((w,k,list(v)==x0))
    return result


def tableau_word(cells,w):
    order = sorted(cells,key=lambda z:(-z[0],z[1]))
    a = [None]*len(w)
    for label,cell in zip(reading(w),order):
        a[label-1] = cell
    return a


def to_rows(w):
    return tuple(-i for i,j in w)


def packet(cells):
    order = sorted(cells,key=lambda z:z[1]-z[0])
    left,right=[],[]
    for i,u in enumerate(order):
        if i and u[0] < order[i-1][0]:
            left.append(u)
        else:
            right.append(u)
    return left[::-1]+right


def switch(block, after):
    n = len(after)
    entries = block+after
    for i in reversed(range(len(block))):
        for j in range(i,i+n):
            (a,b),(c,d) = entries[j:j+2]
            if a!=c and b!=d:
                entries[j],entries[j+1] = entries[j+1],entries[j]
    return entries[:n],entries[n:]


def toggle(a):
    x = [j-i for i,j in a]
    assert len(set(x))==len(x)
    h = x.index(min(x))
    assert x[:h]==sorted(x[:h],reverse=True) and x[h:]==sorted(x[h:])
    gaps = sorted(t for t in x if t!=min(x) and t-1 not in x)
    if not gaps:
        return None
    u = gaps[0]
    v = x.index(u)
    if v<h:
        stop = max(k for k,t in enumerate(x) if t<u)
    else:
        stop = min(k for k,t in enumerate(x) if t<u)
    b = list(a)
    b.insert(stop,b.pop(v))
    return b


def transport(model,w,trace=None):
    (f,b,left),(g,c,endleft) = model
    t,u = tableau_word(f,w),packet(b)
    steps = 0
    while True:
        if trace is not None:
            key = (left,tuple(j-i for i,j in u))
            rows = to_rows(t)
        if left:
            t,u = switch(u,t)
        else:
            u,t = switch(t,u)
        if trace is not None:
            trace.append((key,tuple(j-i for i,j in u),rows))
        left = not left
        steps += 1
        v = toggle(u)
        if v is None:
            assert left == endleft and u == packet(c) and set(t)==g
            return to_rows(t),steps
        u = v
