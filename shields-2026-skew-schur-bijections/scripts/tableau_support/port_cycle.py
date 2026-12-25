"""Polynomial cyclic opening/reopening via a two-color path switch.

For an ordinary mark and a ribbon outer with a rotation in both completions,
use on the stratum with at least one body whose time-chain order allows a
break.  No count, multiplicity or alternating-path oracle is used.
"""
from collections import Counter,defaultdict
from .pieri import put,star,profile,slots,step_word
from .gap import row_word


# Tokens: (block, color, local phase, ordinal).  Each block has head then body.
RED,BLUE,BODY=0,1,2


def tokens(parts):
    used=Counter()
    out=[]
    for event in parts:
        out.append((*event,used[event]))
        used[event]+=1
    return out


def realize(d,e,p,word):
    u,v=profile(put(d,e,p))
    m=len(d)-1; w=len(e)-1-p
    def part(a):
        j,r=divmod(a,p)
        if j==m:
            return 0,RED,r
        return j,(BODY if r>=w else BLUE),r
    return tokens(map(part,step_word(u,word)))


def straight(a,m):
    j,c,r,k=a
    return (j if c!=RED else m,r,k)


def conventional(seq,m):
    return sorted(seq,key=lambda a:straight(a,m))


def band(seq,m):
    # Insert dummy seam-band nodes even if a band has no interior events.
    heads=[[] for i in range(m)]
    groups=[[] for i in range(m)]
    for a in seq:
        (groups if a[1]==BODY else heads)[a[0]].append(a)
    H=[(j,-1,-1,-1) for j in range(m)]
    succ={a:[] for g in [H]+groups for a in g}
    degree={a:0 for a in succ}
    def arrow(a,b):
        succ[a].append(b); degree[b]+=1
    for j,g in enumerate(groups):
        arrow(H[j],min(g)); arrow(max(g),H[(j+1)%m])
        for a,b in zip(g,g[1:]):
            arrow(min(a,b),max(a,b))
    available=[a for a in succ if not degree[a]]
    answer=[]
    while available:
        a=min(available); available.remove(a)
        if a[1]==-1:
            answer.extend(sorted(heads[a[0]],key=lambda v:(v[2],v[1],v[3])))
        else:
            answer.append(a)
        for b in succ[a]:
            degree[b]-=1
            if degree[b]==0:
                available.append(b)
    return answer if len(answer)==len(seq) else None


def rekey(seq,source,target,back=False):
    """Extract the target from the source left to right, or undo those extractions."""
    pos={v:i for i,v in enumerate(seq)}
    order=list(target if back else source)
    prev={v:i for i,v in enumerate(source)}
    def swap(i,j):
        x,y=order[i],order[j]
        if abs(pos[x]-pos[y])==1:
            seq[pos[x]],seq[pos[y]]=y,x
            pos[x],pos[y]=pos[y],pos[x]
        order[i],order[j]=y,x
    if back:
        for i in reversed(range(len(seq))):
            j=i
            while j+1<len(seq) and prev[order[j+1]]<prev[order[j]]:
                swap(j,j+1); j+=1
    else:
        for i,x in enumerate(target):
            j=order.index(x,i)
            while j>i:
                swap(j,j-1); j-=1
    assert order==(source if back else target)


def turn(seq,m,k):
    return [((j+k)%m if c!=RED else 0,c,r,a) for j,c,r,a in seq]


def seam(seq,e,p,m,bit=None):
    """Switch red IC / blue AB with the appropriate red scalar / blue join."""
    w=len(e)-1-p
    A,B=slots(e,p)
    assert A[1]!=B[1]
    neutral=[(r,c) for r in range(w+1) for c in (1,2) if e[r]&c and (r,c) not in (A,B)]
    I,C=(-1,1),(w+1,2)
    cols=((I,C),(A,B)) if bit is None else ((C,(A,B)[bit]),(I,(B,A)[bit]))
    def boundaries(s):
        z=neutral+list(s)
        return {r for r,c in z if c==1},set(range(0,w+2))-{r for r,c in z if c==2}
    (r0,r1),(b0,b1)=map(boundaries,cols)
    occ=[set(r0),set(b0)]
    # Single strands connect stubs and interior moves. Labels of nodes are
    # unique move times or stub names. Doubled edges need no record.
    edges=defaultdict(list)
    def link(a,b):
        edges[a].append(b); edges[b].append(a)
    def stub(r,c):
        return {I:'I',C:'C',A:'A',B:'B'}[r,c]
    live={r:stub(r,1) for r in r0^b0}
    def action(i):
        j,c,r,_=seq[i]
        if c==BODY:
            if j==m-1 and r==p-1:
                return (RED if bit is None else BLUE),-1
            if j==0 and r==w:
                return BLUE,w
        elif j==0:
            return c,r
        return None
    i=0
    while i<len(seq):
        a=action(i)
        if a is None:
            i+=1
            continue
        c,r=a; other=1-c
        assert r in occ[c] and r+1 not in occ[c]
        if 0<=r<w and i+1<len(seq) and action(i+1)==(other,r):
            assert r in occ[other] and r+1 not in occ[other]
            for s in occ:
                s.remove(r); s.add(r+1)
            i+=2
            continue
        if r in occ[other]:
            live[r]=i
        else:
            link(live.pop(r),i)
        if r+1 in occ[other]:
            link(live.pop(r+1),i)
        else:
            live[r+1]=i
        occ[c].remove(r); occ[c].add(r+1)
        i+=1
    assert occ==[r1,b1]
    for r,v in live.items():
        link(v,stub(r,2))
    path={'I'}; old=None; a='I'
    while True:
        b=next(v for v in edges[a] if v!=old)
        if type(b) is str:
            break
        assert b not in path
        path.add(b); old,a=a,b
    assert b in ('A','B')
    # The partner of I is the dropped column of the live join.
    z=int(b=='B')
    if bit is not None:
        assert z==bit
    out=tokens((j,1-c if i in path and c!=BODY else c,r) for i,(j,c,r,_) in enumerate(seq))
    return out,z


def shifts(d):
    m=len(d)-1
    out=[]
    for z in (0,1):
        mask=(z,)+tuple(int(u==1) for u in d[1:-1])
        other=(z,)+mask[:0:-1]
        k=next((k for k in range(m) if mask[-k:]+mask[:-k]==other),None)
        if k is None:
            return None
        out.append(k)
    return out


def move(d,e,p,word,back=False,stats=None):
    m=len(d)-1
    src,dst=(star(d),d) if back else (d,star(d))
    if slots(e,p)[0][1]==slots(e,p)[1][1]:
        raise ValueError('ordinary marks only')
    off=shifts(d)
    if off is None:
        raise ValueError('no two-completion shifts')
    seq=realize(src,e,p,word)
    opened=band(seq,m)
    if opened is None:
        raise ValueError('all body orders force the cycle')
    rekey(seq,conventional(seq,m),opened)
    cyclic,z=seam(seq,e,p,m)
    k=off[z]
    if stats is not None:
        stats[z]+=1
    if back:
        earlier=turn(cyclic,m,-k)
        source=turn(band(earlier,m),m,k)
        rekey(cyclic,source,band(cyclic,m),True)
        out=turn(cyclic,m,-k)
    else:
        out=turn(cyclic,m,k)
        rekey(out,turn(band(cyclic,m),m,k),band(out,m))
    val,_=seam(out,e,p,m,z)
    rekey(val,conventional(val,m),band(val,m),True)
    events=[(j if c!=RED else m)*p+r for j,c,r,_ in val]
    return row_word(*profile(put(dst,e,p)),events)
