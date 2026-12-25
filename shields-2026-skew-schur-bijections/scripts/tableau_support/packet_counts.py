"""Count standard histories by comparison inside each three-cell packet."""
from .pieri import *
from functools import cache


def by_packet(d,e=L,exact=None):
    p=3
    y,x=profile(put(d,e,p))
    n=sum(x)-sum(y)
    @cache
    def solve(loc,last=-1):
        if loc==x:
            return Counter({0:1})
        hist=Counter()
        for i,a in enumerate(loc):
            if a>=x[i] or i+1<len(loc) and loc[i+1]<=a+1:
                continue
            if exact is not None and last!=-1 and ((last>a)!=(sum(loc)-sum(y) in exact)):
                continue
            choose=0
            if a%p==0:
                first=sum(u<=a<v for u,v in zip(y,loc))
                third=sum(u<=a+2<v for u,v in zip(y,loc))
                choose=int(first>=third)
            nx=loc[:i]+(a+1,)+loc[i+1:]
            h=solve(nx,a if exact is not None else -1)
            for k,z in h.items():
                hist[k+choose]+=z
        return hist
    result=solve(y)
    solve.cache_clear()
    return n,result
