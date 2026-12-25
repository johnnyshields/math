"""Area and dimensions (`subsec:weighted-templates`): verify the area-48 rank census."""
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, combinations, product
from math import comb


PAIRS = tuple(product((0,1),repeat=2))


def catalan(n):
    return comb(2*n, n)//(n+1)


def fixed(n):
    return comb(n, n//2)


def head(w):
    return ((w+1)*comb(2*w,w) + 4**w)//2


def fixed_head(w):
    return ((w+1)*fixed(w)+2**w)//2


@cache
def bridge(length,symmetric,cap):
    """Return (first-label total, area above unit height, count)."""
    states = {(0,0,0):1}
    steps = length//2 if symmetric else length
    for j in range(steps):
        nxt = defaultdict(int)
        for (h,y,m),v in states.items():
            for a,b in PAIRS:
                g = h+a+b-1
                if g<0 or (not symmetric and g>steps-j-1):
                    continue
                cost = m+g+(h if symmetric else 0)
                if cost<=cap:
                    nxt[g,y+a+(1-b if symmetric else 0),cost] += v
        states = nxt
    ans = Counter()
    for (h,y,m),v in states.items():
        if symmetric and length%2:
            if m+h<=cap:
                ans[y,m+h] += v
                ans[y+1,m+h] += v
        else:
            ans[y,m] += v
    return tuple((*k,v) for k,v in ans.items())


@cache
def head_states(w,symmetric):
    """Full one-copy head: marked slots, first-label count after drops, excess area."""
    n = w+1
    out = []
    if symmetric:
        for k in range(n):
            # k and 2*n-1-k are the two marked up steps. Reflect the first half.
            states = {(0,0,0):1}
            for j in range(n):
                nxt = defaultdict(int)
                for (h,y,m),v in states.items():
                    for bit in ((1,) if k==j else (0,1)):
                        g = h+2*bit-1
                        if g<=0:
                            continue
                        z = m
                        if j%2:
                            z += g//2-1
                            if j+1<n:
                                z += g//2-1+(j<k)
                        nxt[g,y+(j!=k and bit!=(j%2)),z] += v
                states = nxt
            hist = Counter()
            for (h,y,m),v in states.items():
                hist[y,m] += v
            for (y,m),v in hist.items():
                out.append((k//2,w-k//2,1-k%2,k%2,y,m,v))
    else:
        for i,j in combinations(range(2*n),2):
            states = {(0,0,0):1}
            for k in range(n):
                u = 2*k in (i,j)
                v = 2*k+1 in (i,j)
                losses = (2*k>=i-1)+(2*k>=j-1)
                nxt = defaultdict(int)
                for (h,y,m),ways in states.items():
                    for a,b in PAIRS:
                        if a<u or b<v:
                            continue
                        g = h+a+b-1
                        if not 1<=g<=n-k or (k<w and 1+g<=losses):
                            continue
                        nxt[g,y+a-u,m+g-1] += ways
                states = nxt
            for (h,y,m),v in states.items():
                assert h==1
                out.append((i//2,j//2,1-i%2,1-j%2,y,m,v))
    assert sum(z[-1] for z in out)==(fixed_head(w) if symmetric else head(w))
    return tuple(out)


@cache
def transfer(p,w,M,h,cap):
    """Joint distribution of height and added area for a given outer span and height."""
    result = [Counter(),Counter()]
    b = M+1-h
    for symmetric, row in enumerate(result):
        steps = bridge(p-w-1,symmetric,cap//M)
        for t,s,a,c,y,e,v in head_states(w,symmetric):
            delta = (M+1)*e+t*b+s*h
            if delta>cap:
                continue
            base = (M+1)*y+a*h+c*b
            for z,f,u in steps:
                cost = delta+M*f
                if cost<=cap:
                    row[base+M*z,cost] += u*v
    all_tiles,fix = result
    assert all(fix[k]<=all_tiles[k] for k in fix)
    return tuple((i,d,v,fix[i,d]) for (i,d),v in all_tiles.items())


def inventory(n,symmetric):
    return Counter({(m,y+1,m+d):v for m in range(1,n+1)
                    for y,d,v in bridge(m-1,symmetric,n-m)})


def apply_first(vec,n):
    """Apply the active-template operator (I-I*) I^(-1)."""
    src = [Counter() for i in range(n+1)]
    for (m,h,a),v in vec.items():
        src[a][m,h] += v
    out = Counter()
    for a in range(2,n//2+1):
        for (m,h),v in src[a].items():
            if not v:
                continue
            for p in range(2,n//a+1):
                for w in range(p):
                    for k,d,tot,sym in transfer(p,w,m,h,n-p*a):
                        b = p*a+d
                        size = p*m+w
                        src[b][size,k] -= v*tot
                        count = tot-sym
                        if count:
                            out[size,k,b] += v*count
    assert all(v>=0 for v in out.values())
    return +out


def joint(n):
    all_diagrams = inventory(n,False)
    current = inventory(n,True)
    yield current
    current = all_diagrams-current
    r = 1
    while current:
        higher = apply_first(current,n)
        assert all(current[k]>=v for k,v in higher.items())
        exact = current-higher
        assert all(v%(1<<r)==0 for v in exact.values())
        assert min(k[2] for k in exact)==((r+2)<<r)//2
        yield Counter({k:v>>r for k,v in exact.items()})
        r += 1
        current = higher


def check_area_48():
    got = tuple(sum(count for (_, _, a), count in row.items() if a == 48)
                for row in joint(48))
    assert got == (534298628, 41494361432926763, 1269811, 126, 1), got


def check_pure_minima():
    def turn(word):
        return word[::-1].translate(str.maketrans('+-','-+'))
    def heights(word):
        return tuple(accumulate(1 if c=='+' else -1 for c in word))
    for n in (0,2,4,6):
        selection = set()
        for middle in product('+-',repeat=n):
            word = '+'+''.join(middle)+'-'
            h = heights(word)
            if min(h[:-1])>0 and h[-1]==0 and word!=turn(word):
                selection.add((word[1:-1],sum(h)))
        assert selection == (set() if n<6 else {('++--+-',12),('+-++--',12)})
    drops = {}
    for entries in product('+-',repeat=5):
        head = ''.join(entries)
        h = heights(head)
        if min(h)<=0 or h[-1]!=1:
            continue
        for t,c in enumerate(head):
            if c!='+':
                continue
            tail = head[:t]+'-'+head[t+1:]
            heights_at_tail = heights('+'+tail)[1:]
            if min(heights_at_tail[:-1])>0 and heights_at_tail[-1]==0:
                full = head+tail
                drops[head,tail] = (sum(h)-5,t,full!=turn(full))
    assert drops == {
        ('++-+-','++---'):(2,3,True), ('+++--','+-+--'):(4,1,True),
        ('+++--','++---'):(4,2,False),
    }


if __name__=='__main__':
    check_pure_minima()
    for k in range(1,14):
        assert sum(x[-1] for x in bridge(k-1,False,k*k))==catalan(k)
        assert sum(x[-1] for x in bridge(k-1,True,k*k))==fixed(k)
    check_area_48()
    print('ALL PASS')
