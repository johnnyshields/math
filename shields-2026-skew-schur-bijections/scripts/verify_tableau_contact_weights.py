"""Ribbon outers and the middle tableaux (`sec:middle`): verify the
coefficient vectors of `prop:contact-weight` by advancing the particles.
"""
from functools import cache


EXPECTED_COMMON = (433160,4502680,8453900,8623160,7729540,3490760)
DESCENTS = (1,3,4,6,7,9,10,12,13)
EXPECTED_DESCENTS = ((54,25,-262,4837,4744,830), (128,296,-116,4526,4582,812))


def contact_polynomial(initial, final, descents=None):
    n = sum(final)-sum(initial)
    assert n%3 == 0
    degree = n//3
    cuts = frozenset(descents or ())
    blocks = final[-1]//3
    initial_occupancy = tuple(sum(3*j < x < 3*j+3 for x in initial) for j in range(blocks))

    @cache
    def count(positions, last, saved, depth):
        if positions == final:
            return (1,)+(0,)*degree
        result = [0]*(degree+1)
        for i,a in enumerate(positions):
            if a == final[i] or (i+1 < len(positions) and positions[i+1] == a+1):
                continue
            if descents is not None and depth and (last>a) != (depth in cuts):
                continue
            block,residue = divmod(a,3)
            tags = saved
            linear = None
            if residue == 1:
                value = depth if last==a-1 else -depth if last==a+1 else 0
                tags = saved[:block]+(value,)+saved[block+1:]
            elif sum(3*block < x < 3*block+3 for x in positions) == initial_occupancy[block]:
                b = saved[block]
                tags = saved[:block]+(0,)+saved[block+1:]
                correction = b if (residue==2 and b>0) or (residue==0 and b<0) else 0
                linear = (int(residue==0)-correction, int(residue==2)+correction)
            child = count(positions[:i]+(a+1,)+positions[i+1:],a,tags,depth+1)
            if linear is None:
                for k,c in enumerate(child):
                    result[k] += c
            else:
                cy,cx = linear
                assert child[-1]==0
                for k in range(degree):
                    result[k] += cy*child[k]
                    result[k+1] += cx*child[k]
        return tuple(result)

    result = count(initial,-1,(0,)*blocks,0)[::-1]
    count.cache_clear()
    return result


def main():
    cases = (
        ((0,1,3,4,7,9,10),(1,4,6,7,9,10,12)),
        ((0,1,3,4,6,7,10),(1,3,4,7,9,10,12)),
    )
    for shape, controlled in zip(cases, EXPECTED_DESCENTS):
        whole = contact_polynomial(*shape)
        restricted = contact_polynomial(*shape, descents=DESCENTS)
        assert whole == EXPECTED_COMMON, whole
        assert restricted == controlled, restricted
        assert sum(whole) == 33233200


def check_recording_refinement():
    from tableau_support.gap import L, put, star, rsk, letters
    from tableau_support.tableau_controls import enum
    target = ((1,3,6,7,8), (2,4,9), (5,))
    counts = []
    for corner in (L,star(L)):
        fine = put(corner,L,3)
        count = 0
        for word in enum(fine):
            if rsk(word)[1] != target:
                continue
            events = letters(fine,word)
            hits = [[i for i,a in enumerate(events) if a==u] for u in range(max(events)+1)]
            good = sum(y<x for j in range(0,len(hits),3) for x,y in zip(hits[j],hits[j+2]))
            count += good==1
        counts.append(count)
    assert counts == [1,0]


if __name__ == '__main__':
    main()
    check_recording_refinement()
    print('ALL PASS')
