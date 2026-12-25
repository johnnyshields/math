"""Cyclic descent transport on the ordinary recording tableau of a ribbon.

Use Huang's southeast rotation and promotion on straight nonhooks. On a hook
the recording tableau is determined by its descent set. All addresses are
zero-based except tableau labels and the descent positions.
"""
from .tableau import rsk, unrsk
from .geometry import L, put, star, profile


def desc_pair(r):
    pos = [None]*(sum(map(len,r))+1)
    for i,line in enumerate(r):
        for x in line:
            pos[x] = i
    return frozenset(i for i in range(1,len(pos)-1) if pos[i] < pos[i+1])


def positions(r):
    loc = [None]*(sum(map(len,r))+1)
    for i, row in enumerate(r):
        for j, x in enumerate(row):
            loc[x] = (i,j)
    return loc


def standard(r):
    return all(all(a<b for a,b in zip(row,row[1:])) for row in r) and all(
        all(a<b for a,b in zip(upper,lower)) for upper,lower in zip(r,r[1:]))


def coords(r,z):
    i,j = z
    return r[i][j]


def cycle(r, path):
    if len(path) <= 1:
        return r
    s = list(map(list,r))
    for (i,j),u in zip(path,path[1:]+path[:1]):
        s[i][j] = coords(r,u)
    return tuple(map(tuple,s))


def southeast(r):
    loc = positions(r)
    n = len(loc)-1
    lo = hi = None
    k = n
    for t in reversed(range(1,n)):
        a,b = loc[t]
        if a+1<len(r) and b+1<len(r[a+1]):
            break
        c = b-a
        if (lo is not None and c < lo) or (hi is not None and c > hi):
            break
        # Insert the next new minimum between the two neighbors of the old minimum.
        y,x = loc[k]
        if c < x-y:
            hi = x-y
        else:
            lo = x-y
        k = t
    i,j = loc[k]
    v,w = loc[n]
    if j+1 == len(r[i]) or (i+1 < len(r) and j < len(r[i+1]) and w-v < j-i):
        while i+1<len(r) and j<len(r[i+1]):
            i+=1
    else:
        j = len(r[i])-1
    if (i,j)==(v,w):
        return r
    indices = [None]*(n*2)
    for a,b in loc[k:]:
        indices[n+b-a] = (a,b)
    step = 1 if w-v < j-i else -1
    path = [indices[z] for z in range(n+w-v, n+j-i+step, step) if indices[z] is not None]
    return cycle(r,path)


def inverse_se(r):
    # Try the largest-label sets in order. The former maximum had to be at
    # one of the two extremes. The first candidate that replays is the inverse.
    loc = positions(r)
    i,j = loc[-1]
    n = len(loc)-1
    cand = [None]*(n*2)
    for k in reversed(range(1,n+1)):
        a,b = loc[k]
        if a+1 < len(r) and b+1<len(r[a+1]):
            break
        cand[n+b-a] = (a,b)
        for seq in (cand[n+j-i:],cand[n+j-i::-1]):
            test = cycle(r,[z for z in seq if z is not None])
            if standard(test) and southeast(test)==r:
                return test
    raise AssertionError('no inverse southeast rotation')


def promote(r, backward=False):
    n = sum(map(len,r))
    i,j = (0,0) if backward else positions(r)[-1]
    step = 1 if backward else -1
    s = [[x-step for x in row] for row in r]
    while True:
        valid = [(a,b) for a,b in ((i+step,j),(i,j+step)) if 0<=a<len(r) and 0<=b<len(r[a])]
        if not valid:
            break
        a,b = min(valid,key=lambda z:step*coords(r,z))
        s[i][j] = s[a][b]
        i,j = a,b
    s[i][j] = n if backward else 1
    return tuple(map(tuple,s))


def phi(r):
    return promote(southeast(r))


def phi_inv(r):
    return inverse_se(promote(r,True))


def cyclic_bit(r):
    return int(1 in desc_pair(phi(r)))


def rotate(r,count):
    for _ in range(abs(count)):
        r = phi(r) if count>=0 else phi_inv(r)
    return r


def shifts(d):
    """Return the two right rotations realizing reflection, or None."""
    m = len(d)-1
    shifts = []
    for z in (0,1):
        a = (z,)+tuple(int(v==1) for v in d[1:-1])
        b = a[:1]+a[:0:-1]
        for k in range(m):
            if a[-k:]+a[:-k] == b:
                shifts.append(k)
                break
        else:
            return None
    return tuple(shifts)


def recording_move(r, d, m, backward=False):
    if len(r)==1 or len(r[1])==1:
        des = {i for i in desc_pair(r) if i % m}
        outer = d if backward else star(d)
        des.update(m*i for i,a in enumerate(outer) if a==1)
        size = sum(map(len,r))
        return (tuple(i for i in range(1,size+1) if i-1 not in des),) + tuple((k+1,) for k in sorted(des))
    k = shifts(d)[cyclic_bit(r)]
    return rotate(r,m*k*(-1 if backward else 1))


def rows_of_reading(f, perm):
    y,x = profile(f)
    out = [None]*len(perm)
    j = 0
    for i,(u,v) in enumerate(zip(y,x)):
        for label in perm[j:j+v-u]:
            out[label-1] = i
        j += v-u
    assert j == len(perm)
    return tuple(out)


def reading(w):
    return tuple(sorted(range(1,len(w)+1),key=lambda x:w[x-1]))


def move(w,d,e,backward=False):
    m = len(e)-1
    p,r = rsk(reading(w))
    t = recording_move(r,d,m,backward)
    u = unrsk(p,t)
    g = put(d if backward else star(d),e,m)
    result = rows_of_reading(g,u)
    assert reading(result)==u
    return result
