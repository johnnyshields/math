"""Closed words, physical marked products, and small exact Jacobi–Trudi controls."""
from collections import Counter
from functools import cache


# Masks 3, 1, 2, 0 stand for the pairs +, a, b, - in (Y, 1-X).
L = (3, 1, 2, 0)


def swap(f):
    return tuple((0, 2, 1, 3)[v] for v in f)


def star(f):
    return tuple((3, 1, 2, 0)[v] for v in reversed(f))


def words(n):
    def add(prefix, h):
        if len(prefix) == n:
            assert h == 1
            yield prefix + (0,)
            return
        for v in range(4):
            t = h + v.bit_count() - 1
            if 1 <= t <= n-len(prefix):
                yield from add(prefix+(v,), t)
    yield from add((3,), 1)


def profile(f):
    return tuple(i for i, v in enumerate(f) if v & 1), tuple(i for i,v in enumerate(f) if not v & 2)


def physical(f):
    y = x = 0
    pts = {(0,0)}
    for j,v in enumerate(f[1:-1],1):
        y -= v & 1
        x -= 1 - (v >> 1)
        assert y <= x
        pts.update((i,i+j) for i in range(y,x+1))
    assert y == x and f[0] == 3 and f[-1] == 0
    return pts


def bands(pts):
    a = {}
    for i,k in pts:
        a.setdefault(k-i, []).append(i)
    return {j:(min(r),max(r)) for j,r in a.items()}


def connected(pts):
    if not pts:
        return False
    rows = {}
    for i,k in pts:
        rows.setdefault(i, []).append(k)
    if len(rows) != max(rows)-min(rows)+1:
        return False
    prev = None
    for i in sorted(rows):
        a,b = min(rows[i]),max(rows[i])
        if len(rows[i]) != b-a+1 or (prev and not a <= prev[0] <= b <= prev[1]):
            return False
        prev = a,b
    return True


def encode(pts):
    assert connected(pts)
    t = sorted(bands(pts).items())
    f = (3,)+tuple(a-u+2*(1-b+v) for (_, (a,b)), (_, (u,v)) in zip(t,t[1:]))+(0,)
    assert physical(f) == pts
    return f


def slots(f,p):
    return tuple(sorted({(i%p,b) for i in range(len(f)-p) for b in (1,2) if (f[i]^f[i+p]) & b}))


def pitches(f):
    n = len(f)-1
    return sorted((q for q in range(2,n//2+1) if len(slots(f,q))==2), key=lambda q:(n%q,q))


def decode(f,p):
    m = (len(f)-1)//p
    t = slots(f,p)
    assert len(t) == 2
    o = tuple(sum((1<<l) for l,(u,b) in enumerate(t) if f[p*j+u]&b) for j in range(m+1))
    return o, f[:p]+f[m*p:]


def put(d,e,p):
    out = list(e[:p]*(len(d)-1) + e[p:])
    for l,(u,b) in enumerate(slots(e,p)):
        for j,v in enumerate(d):
            out[j*p+u] = (out[j*p+u] & ~b) | (b if (v>>l)&1 else 0)
    return tuple(out)


def record(f):
    rev = []
    while (q := pitches(f)):
        f,e = decode(f,q[0])
        rev.append((q[0],e))
    return ((0,f), *reversed(rev))


def key(f):
    return tuple((p,min(e,star(e))) for p,e in record(f))


def rank(f):
    return sum(e!=star(e) for p,e in record(f))


def move(pts,v):
    i,j = v
    return {(x+i,y+j) for x,y in pts}


@cache
def marks(e,p):
    """Enumerate actual end intersections, checking the complements and hats."""
    cells = physical(e)
    ne = max(cells,key=lambda z:z[1]-z[0])
    if len(e)==p+1:
        return {'HH':((ne[0],ne[1]+1),set())}
    out = {}
    for i,j in cells:
        if j-i != p:
            continue
        prev = move(cells,(-i,-j))
        wl = cells & prev
        wh = move(wl,(i,j))
        o = cells - (wl|wh)
        if ne not in wh or not all(connected(s) for s in (wl,wh,o,cells-wl,cells-wh)):
            continue
        hat = o & move(o,(-1,-1))
        hw = ((cells|prev) & move(wl,(-1,-1))) | (wl & move(cells|prev,(-1,-1)))
        if any((hw|move(hw,(i,j))) & move(hat,v) for v in ((0,1),(0,-1),(1,0),(-1,0))):
            continue
        a,b = min(o,key=lambda z:z[1]-z[0])
        u,v = max(o,key=lambda z:z[1]-z[0])
        assert ((a,b-1) in wl) != ((a+1,b) in wl)
        assert ((u,v+1) in wh) != ((u-1,v) in wh)
        tag = ('H' if (a,b-1) in wl else 'V') + ('H' if (u,v+1) in wh else 'V')
        assert tag not in out
        out[tag] = ((i,j),wh)
    return out


def place(d,e,p,tag):
    """Use cell origins and the supplementary copies, not the word formula."""
    (u,v),wh = marks(e,p)[tag]
    inp = physical(d)
    tile = physical(e)
    end = bands(inp)
    out = set()
    for i,k in inp:
        j = k-i
        a,b = end[j]
        offset = {'HH':i,'VV':-i,'HV':i-a,'VH':i-b}[tag]
        s,t = j*u+offset,j*v+offset
        out.update(move(tile,(s,t)))
        if tag in ('HV','VH') and (i-1,k) in inp:
            r = 0 if tag=='HV' else 1
            if end[j][r] == end[j+1][r]+1:
                z = 1 if tag=='HV' else -1
                out.update(move(wh,(s+z,t+z)))
    return encode(out)


def jt(f):
    """Complete monomial coefficients via sparse Laplace expansion."""
    y,x = profile(f)
    @cache
    def det(cols):
        if not cols:
            return {():1}
        row = x[len(x)-len(cols)]
        total = Counter()
        for j,c in enumerate(cols):
            if row<c:
                break
            for mon,v in det(cols[:j]+cols[j+1:]).items():
                m = tuple(sorted(mon+(row-c,))) if row>c else mon
                total[m] += (-1)**j*v
        return {k:v for k,v in total.items() if v}
    return tuple(sorted(det(y).items()))
