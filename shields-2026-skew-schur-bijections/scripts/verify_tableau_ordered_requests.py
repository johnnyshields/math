"""Straightening on padded boards (`sec:padded-straightening`): check all
free-arm choices on the two successive ordered requests.
"""
from collections import deque

from tableau_support.hooks import packet, switch, tableau_word


def insert_sites(coarse):
    return sorted([3*x for x in coarse]+[1,4,7,10])


def board(starts,ends):
    return {(-i,j-i) for i,(a,b) in enumerate(zip(insert_sites(starts),insert_sites(ends)))
            for j in range(a,b)}


def replace(values, a, b):
    assert a in values and b not in values
    return tuple(sorted((set(values)-{a})|{b}))


def flips(hook):
    cells = {j-i:(i,j) for i,j in hook}
    keys = list(cells)
    smallest = min(keys)
    left = set(keys[:keys.index(smallest)])
    gap = sorted(k for k in keys if k != smallest and k-1 not in cells)
    for k in gap:
        side = left^{k}
        yield tuple(cells[a] for a in (*sorted(side,reverse=True),smallest,
                                      *sorted(cells.keys()-side-{smallest})))


def solve(starts,ends,remainder,a):
    new_starts = replace(starts,a+1,a)
    enlarged = board(new_starts,ends)
    tiling = enlarged-set(remainder)
    assert len(tiling)==3
    seen = set()
    queue = deque([(True,tuple(packet(tiling)),remainder)])
    exits = set()
    forks = 0
    while queue:
        left,hook,ordinary = state = queue.popleft()
        if state in seen:
            continue
        seen.add(state)
        if left:
            image,body = switch(list(hook),list(ordinary))
        else:
            body,image = switch(list(ordinary),list(hook))
        options = tuple(flips(body))
        forks += len(options)==2
        if options:
            queue.extend((not left,v,tuple(image)) for v in options)
        else:
            assert left
            for b in ends:
                if b-1 in ends or b==0:
                    continue
                new_ends = replace(ends,b,b-1)
                if set(image)==board(new_starts,new_ends):
                    exits.add((b-1,new_ends,tuple(image)))
    return new_starts, len(seen), forks, exits


if __name__ == '__main__':
    starts,ends = (0,3),(3,4)
    input_rows = (2,1,5,0,4,3,5,3,2,2,1,1)
    word = tuple(tableau_word(board(starts,ends),input_rows))
    returned = []
    for a,want_starts,state_count,fork_count,want_a,want_ends in (
        (2,(0,2),5,0,2,(2,4)), (1,(0,1),21,6,3,(2,3)),
    ):
        starts,n,forks,exits = solve(starts,ends,word,a)
        assert (starts,n,forks,len(exits)) == (want_starts,state_count,fork_count,1), (starts,n,forks,exits)
        b,ends,word = exits.pop()
        assert (b,ends)==(want_a,want_ends)
        returned.insert(0,b)
    assert returned == [3,2]
    print('ALL PASS')
