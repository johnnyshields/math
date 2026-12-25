"""Projected step-word counts, with exact descent refinements."""
from collections import Counter

from .tableau_controls import desc, enum
from .geometry import L, decode, profile, put, star


def letters(f, w):
    y = list(profile(f)[0])
    out = []
    for a in w:
        out.append(y[a])
        y[a] += 1
    c = tuple(out)
    assert desc(c) == desc(w)
    return c


def compute(f,p):
    a,b = decode(f,p)
    g = put(star(a),b,p)
    maps=[]
    for shape in (f,g):
        counts=Counter()
        for w in enum(shape):
            u=letters(shape,w)
            counts[(tuple(x%p for x in u),desc(u))] += 1
        maps.append(counts)
    print('outer',a,'p',p,'inputs',sum(maps[0].values()),'buckets',len(maps[0]),'maximum',max(maps[0].values()))
    def group(d, projection):
        result = Counter()
        for (res, des), size in d.items():
            result[projection(res,des)] += size
        return result
    for projection in (lambda r,s:r,lambda r,s:s,lambda r,s:(r, tuple(i for i in s if r[i-1]==r[i]))):
        assert group(maps[0],projection)==group(maps[1],projection)
    assert maps[0]!=maps[1]
    v=min(maps[0]-maps[1])
    print('joint failure',v,[m[v] for m in maps])
    if p==2 and a==L:
        assert [m[v] for m in maps]==[1,0]
        for shape in (f,g):
            candidates = [letters(shape,w) for w in enum(shape) if tuple(x%p for x in letters(shape,w))==v[0]]
            print('eligible lifts',len(candidates),'one lift',candidates[0], 'descent counts',dict(Counter(map(desc,candidates))))
    return maps
