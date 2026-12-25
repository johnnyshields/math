"""Descent-preserving ribbon-outer transport by body standardizations.

This is a constrained shuffle algorithm.  It never counts all tableaux of a
shape, of a straight rectification, or of a descent set.  The sorted bag of
standardized middle tableaux is part of the fiber key.
"""
from collections import Counter
from functools import cache
from .pieri import L, star, put, profile


def assigned(bag):
    """Distinct permutations of a sorted bag, in lexicographic order."""
    count=Counter(bag)
    def fill(left):
        if not left:
            yield ()
            return
        for a in count:
            if count[a]:
                count[a]-=1
                for tail in fill(left-1):
                    yield (a,)+tail
                count[a]+=1
    yield from fill(len(bag))


def drops(w):
    return tuple(x>y for x,y in zip(w,w[1:]))


class Board:
    def __init__(self,d,e,p):
        assert d[0]==3 and d[-1]==0 and set(d[1:-1])<={1,2}
        self.d,self.e,self.p=d,e,p
        self.f=put(d,e,p)
        y,x=profile(self.f)
        self.cell=tuple((i,j-i) for i,(a,b) in enumerate(zip(y,x)) for j in range(a,b))
        self.n=len(self.cell)
        self.row=tuple(i for i,j in self.cell)
        self.first=tuple(sum(b-a for a,b in zip(y[:i],x[:i])) for i in range(len(y)))
        loc={c:k for k,c in enumerate(self.cell)}
        self.need=tuple(sum(1<<loc[v] for v in ((i,j-1),(i+1,j)) if v in loc) for i,j in self.cell)
        w=len(e)-1-p
        bins=[[] for _ in d[:-1]]
        for k,(i,j) in enumerate(self.cell):
            if (i+j)%p>=w:
                bins[(i+j)//p].append(k)
        self.bodies=tuple(tuple(sorted(group,key=lambda k:(sum(self.cell[k]),self.row[k]))) for group in bins)
        assert len({len(body) for body in self.bodies})==1

    def events(self,word):
        taken=list(self.first)
        order=[]; used=0
        for i in word:
            k=taken[i]; taken[i]+=1
            assert self.row[k]==i and not used>>k&1 and self.need[k]&used==self.need[k]
            order.append(k); used|=1<<k
        assert used==(1<<self.n)-1
        return tuple(order)

    def types(self,order):
        rank=[0]*self.n
        for i,k in enumerate(order):
            rank[k]=i
        return tuple(tuple(sorted(range(len(body)),key=lambda j:rank[body[j]])) for body in self.bodies)

    def fiber(self,packet,des):
        """For one ordered assignment, count from ideals and the previous row."""
        need=list(self.need)
        for body,perm in zip(self.bodies,packet):
            for a,b in zip(perm,perm[1:]):
                need[body[b]]|=1<<body[a]
        full=(1<<self.n)-1
        def available(used,prev):
            t=used.bit_count()
            remaining=full^used
            while remaining:
                bit=remaining&-remaining
                k=bit.bit_length()-1
                if need[k]&used==need[k] and (not t or (prev>self.row[k])==des[t-1]):
                    yield k
                remaining^=bit
        @cache
        def count(used,prev):
            if used==full:
                return 1
            return sum(count(used|(1<<k),self.row[k]) for k in available(used,prev))
        return count,available

    def index(self,w,stats):
        order=self.events(w)
        assignment=self.types(order); bag=tuple(sorted(assignment)); des=drops(w)
        rank=0
        for packet in assigned(bag):
            count,available=self.fiber(packet,des)
            if packet!=assignment:
                rank+=count(0,-1)
            else:
                used=0; prev=-1
                for target in order:
                    for k in available(used,prev):
                        if k==target:
                            break
                        rank+=count(used|(1<<k),self.row[k])
                    else:
                        raise AssertionError('input not in fiber')
                    used|=1<<target; prev=self.row[target]
            stats['assignments']+=1; stats['states']+=count.cache_info().currsize
            count.cache_clear()
            if packet==assignment:
                return bag,des,rank
        raise AssertionError('unknown assignment')

    def select(self,bag,des,rank,stats):
        for packet in assigned(bag):
            count,available=self.fiber(packet,des)
            total=count(0,-1)
            stats['assignments']+=1; stats['states']+=count.cache_info().currsize
            if total<=rank:
                rank-=total; count.cache_clear()
                continue
            used=0; prev=-1; word=[]
            for _ in range(self.n):
                for k in available(used,prev):
                    size=count(used|(1<<k),self.row[k])
                    if rank<size:
                        break
                    rank-=size
                else:
                    raise AssertionError('bad rank')
                used|=1<<k; prev=self.row[k]; word.append(prev)
            count.cache_clear()
            assert rank==0
            return tuple(word)
        raise AssertionError('rank too large')

    def mass(self,bag,des):
        total=0
        for packet in assigned(bag):
            count,_=self.fiber(packet,des)
            total+=count(0,-1)
            count.cache_clear()
        return total


def transport(src,dst,w,stats=None):
    assert src.d==star(dst.d) and src.e==dst.e and src.p==dst.p
    stats=Counter() if stats is None else stats
    return dst.select(*src.index(w,stats),stats)
