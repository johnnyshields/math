"""Checked obstructions to the two-packet, triple-switch and rigid-cycle shortcuts."""
from functools import cache
from itertools import product
from .pieri import *
from .packet_counts import by_packet
from .duality import graph, colors, step
from .segments import valid
from .forced import trials
from .sync import trysync
from .port_cycle import band,realize,shifts
from .queue_mix import move_queue
from .geometry import physical
from .tableau_controls import enum
from .packets import drops


def constrained(d):
    """Independently count topological sorts with every third event before its first."""
    cells=sorted(physical(put(d,L,3)))
    loc={v:i for i,v in enumerate(cells)}
    need=[sum(1<<loc[c] for c in ((r-1,s),(r,s-1)) if c in loc) for r,s in cells]
    for j in range(len(d)-1):
        first=[i for i,(r,s) in enumerate(cells) if s-r==3*j]
        third=[i for i,(r,s) in enumerate(cells) if s-r==3*j+2]
        assert len(first)==len(third)
        for i,k in zip(first,third):
            need[i]|=1<<k
    @cache
    def count(mask):
        if mask==(1<<len(cells))-1:
            return 1
        return sum(count(mask|1<<i) for i,x in enumerate(need) if x&mask==x and not (mask>>i)&1)
    return count(0)


def run():
    d=(3,3,0,1,0)
    h=by_packet(d)[1]; g=by_packet(star(d))[1]
    assert h[0]==constrained(d)==173204 and g[0]==constrained(star(d))==203030
    assert sum(h.values())==sum(g.values())==33233200
    print('thick obstruction',d,'total',sum(h.values()),'all third first',h[0],g[0])
    z=(3,1,3,0,3,1,0,0)
    u=Counter(trials(z,4,2,3,2))
    assert u[2,1] and u[2,3]
    print('aligned two-pulse row',dict(u))
    a=next(starts(L,3,(3,3,2,0,0),2))
    tr=list(trace(*a)); u,cut,f,w=tr[-1]
    assert u and cut==len(w) and desc(w)!=desc(a[-1])
    s=trysync(*a); assert s[0]=='bad' and s[-1][-1]==[]
    print('strip raw loss',a[-1],w,'impossible repaired contact',s[-1][4:])
    w=(4,3,10,13,12,14,15,7,11,8,6,9,5,1,2)
    comp=graph(L,w); hist=Counter(colors(3,v) for v in comp)
    c=colors(3,w)
    assert len(comp)<100 and hist[c]==3 and hist[c[::-1]]==4
    print('triple closure',len(comp),c,hist[c],c[::-1],hist[c[::-1]])
    witness=(6,3,7,9,1,8,5,2,4)
    assert not list(valid((0,1),3,witness))
    print('palindromic segmentation has no image',witness)
    d=L; e=L; p=3
    w=next(enum(put(d,e,p)))
    assert band(realize(d,e,p,w),3) is None
    z=move_queue(d,e,p,w,labels=range(len(w)))
    assert drops(w)!=drops(z)
    print('rigid raw failure',w,z)
