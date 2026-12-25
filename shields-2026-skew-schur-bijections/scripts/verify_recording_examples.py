r"""Simultaneous turns and components (`sec:coherence`) and Changes of
recording on special families (`sec:recording-maps`).

Finite recording, cofactor and signed routing witnesses.
"""
import itertools
from collections import Counter


def additions(t, remaining):
    if not remaining:
        yield t
        return
    for i, row in enumerate(t + ((),)):
        if i and len(t[i-1]) == len(row):
            continue
        nxt = t[:i] + (row + (10-remaining,),) + t[i+1:]
        yield from additions(nxt, remaining-1)


def q(t,k):
    active = {(i,j):v for i,row in enumerate(t) for j,v in enumerate(row) if v<=k}
    result = [list(row) for row in t]
    for out in range(k,0,-1):
        i=j=0
        del active[i,j]
        while (i+1,j) in active or (i,j+1) in active:
            a,b = min((x for x in ((i+1,j),(i,j+1)) if x in active), key=active.get)
            active[i,j] = active.pop((a,b))
            i,j = a,b
        result[i][j] = out
    return tuple(map(tuple,result))


def desc(t):
    row = {v:i for i,r in enumerate(t) for v in r}
    return frozenset(j for j in range(1,len(row)) if row[j+1]>row[j])


def first_return():
    longest = []
    for t in additions((),9):
        if desc(t) != {1,3,4,7}:
            continue
        chain = [t]
        while True:
            nxt = q(q(q(chain[-1],3),9),6)
            assert q(q(q(nxt,6),9),3) == chain[-1]
            assert nxt not in chain
            chain.append(nxt)
            if 6 in desc(nxt):
                assert desc(nxt) == {1,4,6,7}
                break
            assert desc(nxt) == {1,4,7}
        if len(chain)>len(longest):
            longest=chain
    assert len(longest)==5
    print('four steps',longest)


def dual(w,i):
    at = list(map(w.index,(i-1,i,i+1)))
    if min(at)<at[1]<max(at):
        return w
    v = list(w)
    j = max(at,key=lambda j:abs(j-at[1]))
    v[at[1]],v[j] = v[j],v[at[1]]
    return tuple(v)


def quartics():
    pairs = [(1243,1423),(1342,1324),(4132,1432),(2143,2413),
             (3241,3421),(4231,2431),(2341,2314),(3142,3412)]
    ids = {frozenset(tuple(map(int,str(v))) for v in pair):i for i,pair in enumerate(pairs,1)}
    got = [tuple(ids[frozenset(dual(w,i) for w in pair)] for i in (2,3)) for pair in ids]
    assert got == [(1,2),(7,1),(6,3),(8,8),(5,6),(3,5),(2,7),(4,4)]
    print('quartics',got)


def routes(y):
    return [z for z in itertools.permutations((1,3,5,7)) if sorted(i-j for i,j in zip(z,y)) == [0,1,2,5]]


def det_terms(rows):
    n = len(rows)
    terms = Counter()
    for p in itertools.permutations(range(n)):
        a = [rows[i][1]-rows[j][0]-i+j for i,j in enumerate(p)]
        if min(a)>=0:
            terms[tuple(sorted(v for v in a if v))] += (-1)**sum(j<i and p[j]>p[i] for i in range(n) for j in range(n))
    return terms


def controls():
    a,b = routes((0,1,2,5)),routes((0,1,3,4))
    assert a == [(1,3,7,5),(5,1,3,7)] and not b
    print('routing',a,b)
    p = det_terms(((2,4),(2,4),(0,3)))
    q0 = det_terms(((1,4),(1,3),(0,2)))
    assert (p[2,5],q0[2,5])==(-1,0)
    print('root counterexample at 2,5',p[2,5],q0[2,5])


def rotations():
    from tableau_support import cyclic as c
    t = ((1,3,6,9,10,12,15,16,18),(2,4,7,11,13,17),(5,8,14))
    d = (3,1,1,2,1,2,0)
    a,b = (c.put(o,c.L,3) for o in (d,c.star(d)))
    def north(w):
        return {i for i,v in enumerate(w) if v==1}
    assert desc(t)==north(a) and c.cyclic_bit(t)==0
    assert not any({(i+r)%18 for i in desc(t)}==north(b) for r in range(18))
    print('chiral 0',sorted(desc(t)),sorted(north(b)))
    w = tuple(map(int,'101032132343434'))
    p,r = c.rsk(c.reading(w))
    new = c.unrsk(p,c.recording_move(r,c.L,5))
    assert new == (2,7,1,4,6,9,10,3,5,12,8,14,11,13,15)
    print('thick',c.cyclic_bit(r), c.shifts(c.L)[c.cyclic_bit(r)]*5,new)


def noncommutation():
    from tableau_support.geometry import profile, star
    from tableau_support.ports import bridge
    from tableau_support.tableau import Cube, across, rsk, turn_p, unrsk
    from tableau_support.tableau_controls import desc as row_desc, filling
    def written(s):
        return tuple(int(d)-1 for d in s)
    source = tuple((0,2,1,3)[int(d)] for d in '3212211210')
    cube = Cube(source)
    assert cube.rank == 2 and cube.cuts[1] == 3
    vertices = tuple(cube.shape(v) for v in range(4))
    assert vertices[0] == source and vertices[3] == star(source)
    assert vertices[2] == star(vertices[1])
    h = len(profile(source)[0])
    w = written('243154254')
    filling(source,w)
    p,q = rsk(w)
    a = turn_p(across(bridge(source,3),p),h)
    b = across(bridge(vertices[3],3),turn_p(p,h))
    one,two = unrsk(a,q),unrsk(b,q)
    assert (one,two) == (written('342143154'),written('342154143'))
    filling(vertices[2],one)
    filling(vertices[2],two)
    assert row_desc(one) == row_desc(two) == row_desc(w)
    assert across(bridge(vertices[1],3),turn_p(a,h)) == p
    assert turn_p(across(bridge(vertices[2],3),b),h) == p


if __name__=='__main__':
    noncommutation()
    first_return()
    quartics()
    controls()
    rotations()
    print("ALL PASS")
