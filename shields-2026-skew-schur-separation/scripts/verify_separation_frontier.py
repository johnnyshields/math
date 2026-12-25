"""A limitation of greedy strip data (`sec:inserted`): recompute the
pitch-two/8/20 scans and one-cell frontier counts for the supplied witnesses.
"""
from collections import defaultdict
from functools import cache


def padded(part):
    word = bytearray([3]*6+[1]*7)
    for i,n in enumerate(part,1):
        word[n+6-i] ^= 1
    return word


def composed(word, p_block, q_block):
    depth = len(p_block)
    prefix = bytearray(p_block+q_block+q_block+p_block)
    suffix = prefix[:3*depth]
    prefix[0] |= 2
    suffix[2*depth] &= 1
    p = len(prefix)
    parent = prefix*(len(word)-1)+suffix
    for j,d in enumerate(word):
        a,b = j*p, j*p+2*depth
        parent[a] = (parent[a]&1)|(d&2)
        parent[b] = (parent[b]&1)|((d&1)<<1)
    return parent


def pitches(word):
    return {p for p in range(2,(len(word)-1)//2+1)
            if len({(i%p,b) for i in range(len(word)-p) for b in (1,2)
                    if (word[i]^word[i+p])&b}) == 2}


def rows(word):
    starts = [i for i,d in enumerate(word) if d&2]
    ends = [i for i,d in enumerate(word) if not d&1]
    assert len(starts) == len(ends)
    pairs = [(a+i,b+i) for i,(a,b) in enumerate(zip(reversed(starts),reversed(ends))) if a < b]
    used = sorted({c for a,b in pairs for c in range(a,b)})
    idx = {c:i for i,c in enumerate(used)}
    return tuple((idx[a],idx[b-1]+1) for a,b in pairs)


def initial_states(pair, h, v, budget):
    all_rows = []
    for shape in pair:
        low = tuple(a for a,_ in shape)
        top = tuple(b if i<h else min(b,shape[i-h][0]+v) for i,(_,b) in enumerate(shape))
        size = sum(top)-sum(low)
        drops = [top[:i]+(t-1,)+top[i+1:] for i,t in enumerate(top)
                 if t>low[i] and (i+1==len(top) or t>top[i+1])]
        all_rows.append((low,top,size,drops))
    cutoff = max(row[2] for row in all_rows)-budget
    return tuple((side,state,size-d) for side,(_,top,size,drops) in enumerate(all_rows)
                 for d,states in enumerate(((top,),drops)) if size-d>=cutoff for state in states)


def reaches(parent, child, sign):
    if sign=='+':
        return all(x<=y and (i==0 or y<=parent[i-1]) for i,(x,y) in enumerate(zip(parent,child)))
    return all(x<=y<=x+1 for x,y in zip(parent,child))


def largest_gap(pair, budget):
    signs = '+-'*6
    area = sum(b-a for a,b in pair[0])
    previous = initial_states(pair,0,0,budget)
    edges = []
    h = v = 0
    for sign in signs:
        h += sign=='+'
        v += sign=='-'
        nxt = initial_states(pair,h,v,budget)
        layer = defaultdict(list)
        for i,(s,parent,size) in enumerate(previous):
            for j,(t,child,end) in enumerate(nxt):
                if s==t and end>=size and reaches(parent,child,sign):
                    layer[end-size].append((i,j))
        edges.append((sorted(layer.items(),reverse=True),len(nxt)))
        previous = nxt
    complete = tuple(size==area for _,_,size in previous)

    @cache
    def search(i, counts):
        if i==len(signs):
            difference = sum(c for c,done in zip(counts,complete) if done)
            return ((),difference) if difference else None
        choices,n = edges[i]
        for size,transitions in choices:
            onward = [0]*n
            for a,b in transitions:
                onward[b] += counts[a]
            if any(onward):
                answer = search(i+1,tuple(onward))
                if answer is not None:
                    suffix,difference = answer
                    return ((size,*suffix),difference)
        return None

    return search(0,(1,-1))


def check_frontiers():
    subjects = ((7,5,4,2,2,1),(7,6,5,1,1,1))
    for neutral,excursion,area,allowed,greedy,expected in (
        ((1,2),(3,0),218,{2,8},(51,50,41,32,23,13,7,1),(51,50,41,32,23,13,7,1)),
        ((1,1,2,1,2),(3,3,0,1,0),610,{20},(153,101,124,73,78,37,30,7,7),
         (153,101,124,73,78,36,30,8,7)),
    ):
        pair = []
        for subject in subjects:
            w = composed(padded(subject),neutral,excursion)
            assert pitches(w) == allowed
            shape = rows(w)
            assert sum(b-a for a,b in shape)==area
            remaining = [z[2] for h,v in zip((i//2+i%2 for i in range(13)),(i//2 for i in range(13)))
                         for z in initial_states((shape,),h,v,0)]
            sizes = tuple(b-a for a,b in zip(remaining,remaining[1:]))
            if area==610:
                assert sizes == greedy+(0,)*(12-len(greedy))
            pair.append(shape)
        pair = tuple(pair)
        assert largest_gap(pair,0) is None
        assert largest_gap(pair,1) == (expected+(0,)*(12-len(expected)),-1)


if __name__ == '__main__':
    check_frontiers()
    print('ALL PASS')
