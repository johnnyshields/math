"""Thin mixed attachment: cyclic token queue, exact descents on the all-break stratum.

The raw version allows *all* tableaux and semistandard contents, not exact
standard descents.  The ordinary raw version has no restriction on the head.
"""
from math import gcd
from .port_cycle import *


def bridge(seq,m,with_groups=False):
    """Sort all heads together and all equal body descriptors together."""
    H=(-1,-1)
    bodies=[[] for j in range(m)]
    for j,c,r,k in seq:
        if c==BODY:
            bodies[j].append((r,k))
    types=list(map(tuple,bodies))
    distinct=sorted(set(types))
    index={v:i for i,v in enumerate(distinct)}
    succ={H:[]}
    for t,body in enumerate(distinct):
        for a in body:
            succ[t,a]=[]
    degree={a:0 for a in succ}
    def edge(a,b):
        succ[a].append(b); degree[b]+=1
    for t,body in enumerate(distinct):
        edge(H,(t,min(body))); edge((t,max(body)),H)
        for a,b in zip(body,body[1:]):
            edge((t,min(a,b)),(t,max(a,b)))
    ready=[x for x in degree if not degree[x]]
    rank={}
    while ready:
        u=min(ready); ready.remove(u)
        rank[u]=len(rank)
        for v in succ[u]:
            degree[v]-=1
            if degree[v]==0:
                ready.append(v)
    if len(rank)!=len(succ):
        return None
    group={(j,c,r,k):((rank[index[types[j]],(r,k)],r) if c==BODY else (rank[H],r)) for j,c,r,k in seq}
    out=sorted(seq,key=lambda a:(group[a],a[0],a[1],a[3]))
    return (out,group) if with_groups else out


class Head:
    def __init__(self,e,p):
        w=self.w=len(e)-1-p
        A,B=slots(e,p)
        self.mixed=A[1]==B[1]
        self.fixed=[(r,c) for r in range(w+1) for c in (1,2) if e[r]&c and (r,c) not in (A,B)]
        self.port={'I':(-1,1),'C':(w+1,2),'A':A,'B':B}
        self.name={v:k for k,v in self.port.items()}
        self.plans={'O':('IC','AB'),0:('AC','IB'),1:('BC','IA')}
        self.walls={k:[self.boundary(side) for side in pair] for k,pair in self.plans.items()}
        if self.mixed and self.walls[1][0][0]!=self.walls[1][0][1]:
            raise ValueError('nonempty neutral board')

    def boundary(self,pair):
        cols=self.fixed+[self.port[k] for k in pair]
        return {r for r,c in cols if c==1},set(range(self.w+2))-{r for r,c in cols if c==2}

    def exchange(self,kind,red,blue,u,v):
        """Trace one open strand. Lists have (time,phase) pairs; equal pairs are doubled."""
        w=self.w
        (r0,r1),(b0,b1)=self.walls[kind]
        occ=[set(r0),set(b0)]
        net=defaultdict(list)
        def link(a,b):
            net[a].append(b); net[b].append(a)
        seen={r:self.name[r,1] for r in r0^b0}
        actions=sorted([(t,a,c) for c,group in enumerate((red,blue)) for t,a in group]+
                       [(u,-1,RED if kind=='O' else BLUE),(v,w,BLUE)])
        i=0
        while i<len(actions):
            t,a,c=actions[i]; other=1-c
            assert a in occ[c] and a+1 not in occ[c],(kind,u,v,red,blue,actions,i,occ)
            if i+1<len(actions) and actions[i+1]==(t,a,other):
                assert a in occ[other] and a+1 not in occ[other]
                for z in occ:
                    z.remove(a); z.add(a+1)
                i+=2
                continue
            if a in occ[other]:
                seen[a]=i
            else:
                link(seen.pop(a),i)
            if a+1 in occ[other]:
                link(seen.pop(a+1),i)
            else:
                seen[a+1]=i
            occ[c].remove(a); occ[c].add(a+1)
            i+=1
        assert occ==[r1,b1]
        for r,z in seen.items():
            link(z,self.name[r,2])
        start='A' if self.mixed else 'I'
        mark={start}; old=None; a=start
        while True:
            z=next(z for z in net[a] if z!=old)
            if isinstance(z,str):
                break
            assert z not in mark
            mark.add(z); old,a=a,z
        left=set(self.plans[kind][RED])^{start,z}
        result=next(k for k,pair in self.plans.items() if set(pair[RED])==left)
        new=[[],[]]
        for i,(t,a,c) in enumerate(actions):
            if 0<=a<w:
                new[c^(i in mark)].append((t,a))
        return result,*new


def qrule(d,back):
    m=len(d)-1
    off=shifts(d)
    if off is None:
        raise ValueError('not a two-completion rotation')
    delta=(off[1]-off[0])%m
    if not delta:
        raise ValueError('identity case needs no queue')
    step=-delta if back else delta
    source=star(d) if back else d
    t=m//gcd(m,step)
    orbit=[i*step%m for i in range(t)]
    k=sum(source[j]==1 for j in orbit)
    assert 0<k<t-1 and set(orbit[1:k+1])=={j for j in orbit if source[j]==1}
    for j in set(range(m))-set(orbit):
        assert source[j]==source[(j+step)%m]==source[m-j]
    return orbit,k


def relay(h,d,back,parts,term,init,stats):
    """Fixed absolute sites, no change of a time until the winning queue position."""
    m=len(d)-1
    src=star(d) if back else d
    def switch(j,kind,red,blue):
        return h.exchange(kind,red,blue,term[j-1],init[j])
    if not h.mixed:
        z,extra,parts[0,BLUE]=switch(0,'O',parts.pop((0,RED),[]),parts[0,BLUE])
        k=shifts(d)[z]
        cut=k%m if back else -k%m
        q,parts[cut,RED],parts[cut,BLUE]=switch(cut,z,extra,parts[cut,BLUE])
        assert q=='O'
        if stats is not None:
            stats['ordinary bit',z]+=1
        return cut
    orbit,k=qrule(d,back)
    size=len(orbit)
    passengers={}; neutral={}
    for j in orbit[:k+1]:
        result,passengers[j],neutral[j]=switch(j,'O' if not j else 1,parts.pop((j,RED),[]),parts[j,BLUE])
        assert result==0
    for j in orbit[k+1:]:
        neutral[j]=parts[j,BLUE]
    limit=(k+1)*size//gcd(size,k+1)
    for i in range(limit):
        a,b=orbit[i%size],orbit[(i+k+1)%size]
        passengers[b]=passengers.pop(a)
        result,r,z=switch(b,0,passengers[b],neutral[b])
        if result=='O':
            cut=b
            if stats is not None:
                stats['max steps']=max(stats['max steps'],i+1)
                stats['steps']+=i+1
                stats['full bound']+=int(i+1==limit)
                stats['tested']+=1
            break
        assert result==1 and not r
    else:
        raise AssertionError('initial forbidden passenger must return')
    for j in orbit:
        if j in passengers:
            z,r,parts[j,BLUE]=switch(j,0,passengers[j],neutral[j])
            if j==cut:
                assert z=='O'; parts[j,RED]=r
            else:
                assert z==1 and not r
        else:
            parts[j,BLUE]=neutral[j]
    return cut


def move_queue(d,e,p,word,back=False,stats=None,labels=None):
    """labels=None is the all-break standard algorithm; else a raw content transfer."""
    h=Head(e,p)
    src,dst=(star(d),d) if back else (d,star(d))
    m=len(d)-1
    seq=realize(src,e,p,word)
    actual=labels is None
    bundles={}
    if actual:
        pair=bridge(seq,m,True)
        if pair is None:
            raise ValueError('a body forces its key interval')
        canonical,group_id=pair
        rekey(seq,conventional(seq,m),canonical)
        when=list(range(len(seq)))
        rank={v:i for i,v in enumerate(canonical)}
        i=0
        while i<len(seq):
            j=i+1
            while j<len(seq) and group_id[seq[i]]==group_id[seq[j]]:
                when[j]=i; j+=1
            group=sorted(seq[i:j],key=rank.get)
            bundles[i]=[group.index(v) for v in seq[i:j]]
            i=j
    else:
        when=labels
    term=[None]*m; init=[None]*m
    parts=defaultdict(list)
    for (j,c,r,_),t in zip(seq,when):
        parts[j,c].append((t,r))
        if c==BODY:
            if r==p-1:
                term[j]=t
            if r==h.w:
                init[j]=t
    cut=relay(h,d,back,parts,term,init,stats)
    def key(a):
        t,j,c,r=a
        if not actual:
            return t,(j if c!=RED else m)*p+r
        return t,r,j,c
    data=sorted(((t,(j-cut)%m,c,r) for (j,c),body in parts.items() for t,r in body),key=key)
    assert [t for t,j,c,r in data]==list(when)
    res=tokens((j,c,r) for t,j,c,r in data)
    if actual:
        for i,perm in bundles.items():
            res[i:i+len(perm)]=[res[i+t] for t in perm]
        rekey(res,conventional(res,m),bridge(res,m),True)
    events=[(j if c!=RED else m)*p+r for j,c,r,_ in res]
    return row_word(*profile(put(dst,e,p)),events)
