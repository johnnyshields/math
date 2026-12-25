r"""Paper section `sec:translations` (Translated intersections and connectivity).

Exact controls for `prop:exterior-effect`, `subsec:budget-graph`, and
`thm:corner-graph`, using support words and integer cell displacements.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial

def star(w):return tuple(3 if c==0 else 0 if c==3 else c for c in reversed(w))
def J(w):return tuple((0,2,1,3)[i] for i in w)
def tr(w):return J(star(w))
def literal(s):return tuple(map(int,s))
def digits(w):return ''.join(map(str,w))
def bits(w):return tuple(a for q in w for a in divmod(q,2))

def heights(w):
    h=0;v=[]
    for q in w:
        h+=q.bit_count()-1;v.append(h)
    assert v and v[-1]==0 and min(v[:-1])>0
    return tuple(v)

def box(w):
    h=sum(q//2 for q in w);b=sum(q%2 for q in w)
    assert h+b==len(w)
    return h,b,sum(heights(w))

def rows(w):
    # Bottom-up order, arbitrary coordinate Y versus X=1-Z.
    starts=[j for j,q in enumerate(w) if q&2];ends=[j for j,q in enumerate(w) if not q&1]
    assert len(starts)==len(ends)
    a=tuple((u-i,v-i) for i,(u,v) in enumerate(zip(starts,ends)))
    assert a[0][0]==0 and all(x<=u<y<=v for (x,y),(u,v) in zip(a,a[1:]))
    return a

def cells(w):return frozenset((-i,j)for i,(a,b) in enumerate(rows(w)) for j in range(a,b))
def diagonal(w):
    a=0;b=0;out=[]
    for i,q in enumerate(w[:-1]):
        if i:a-=q//2;b-=1-q%2
        assert a<=b
        out.append((a,b))
    return tuple(out)

def directly(w):return frozenset((a,a+j)for j,(u,v) in enumerate(diagonal(w))for a in range(u,v+1))

def ordered_slots(w,p):
    return sorted({(i%p,-b) for i in range(len(w)-p)for b in (2,1) if (w[i]^w[i+p])&b})

def pitches(w):return tuple(p for p in range(2,(len(w)-1)//2+1) if len(ordered_slots(w,p))==2)

def ends(e,p):
    v=len(e)-p-1;assert 0<=v<p
    slots=[]
    for j in range(v+1):
        assert e[p+j]&~e[j]==0
        slots.extend((j,b)for b in (2,1) if (e[p+j]^e[j])&b)
    assert len(slots)==2
    return slots

def split(w,p):
    M,v=divmod(len(w)-1,p);e=w[:p]+w[M*p:]
    (x,r),(y,s)=ends(e,p)
    child=tuple(2*bool(w[p*j+x]&r)+bool(w[p*j+y]&s) for j in range(M+1))
    heights(e);heights(child)
    return child,e

def put(w,p,e):
    (x,r),(y,s)=ends(e,p);m=len(w)-1;v=len(e)-p-1
    z=list(e[:p]*m+e[p:]);assert z[-1]==0
    for j,d in enumerate(w):
        if not d&2:z[j*p+x]&=~r
        if not d&1:z[j*p+y]&=~s
    z=tuple(z)
    h=heights(z);hd=heights(w);he=heights(e)
    assert he[v]==he[p-1]==1
    assert all(h[p*j+i]==hd[j]+he[i]-1+(i<x)*(1-w[j]//2)+(i<y)*(1-w[j]%2)
               for j in range(m) for i in range(p))
    assert h[m*p:]==he[p:]
    H,B,A=box(w)
    assert sum(h)==p*A+m*sum(i-1 for i in he[:p])+x*(B-1)+y*(H-1)+sum(he[p:-1])
    if m>=2:assert split(z,p)==(w,e)
    return z

@lru_cache(None)
def record(w):
    ps=pitches(w)
    if not ps:return ((0,w),)
    p=min(ps,key=lambda j:((len(w)-1)%j,j));d,e=split(w,p)
    return record(d)+((p,e),)

def unor(w):return tuple((p,min(v,star(v)))for p,v in record(w))
def marked(e,p):
    (x,a),(y,b)=ends(e,p);h=heights(e)
    return a!=b and 0<x<=y<len(e)-p-1 and all(h[i]>=2 for i in range(x,y))

def tower(base,*entries):
    stages=[(0,literal(base))]+[(p,literal(e))for p,e in entries]
    tpl=tuple((p,min(e,star(e)))for p,e in stages)
    assert tpl==tuple(stages)
    group=[tpl[0][1]]
    if star(group[0])!=group[0]:group.append(star(group[0]))
    for p,e in tpl[1:]:
        group=[put(w,p,v)for v in dict.fromkeys([e,star(e)]) for w in group]
    assert group==sorted(set(group))
    for i,w in enumerate(group):
        assert unor(w)==tpl,(digits(w),tpl,unor(w))
        assert star(w)==group[len(group)-1-i]
    return group

def corner(r,index=0):
    w=literal('30')
    for i in range(r):w=put(w,2,literal('3210' if (index>>i)&1 else '3120'))
    return w

def jt(w):
    rr=rows(w)[::-1];hist=Counter();k=len(rr)
    for p in permutations(range(k)):
        ds=[rr[i][1]-rr[j][0]-i+j for i,j in enumerate(p)]
        if min(ds)<0:continue
        sign=(-1)**sum(x>y for i,x in enumerate(p)for y in p[i+1:])
        hist[tuple(sorted(q for q in ds if q))]+=sign
    return tuple(sorted((keys,mul)for keys,mul in hist.items() if mul))


def hist(f,g):
    a=cells(f);b=cells(g)
    assert a==directly(f) and b==directly(g) and len(a)==len(b)
    table=Counter((x-u,y-v) for x,y in a for u,v in b)
    assert sum(table.values())==len(a)**2
    return table

def events(f,g):
    # All translations, keyed by (vertical, horizontal). Unlike hist,
    # this works on endpoints and never constructs a point set.
    a=diagonal(f);b=diagonal(g);n=len(a);assert n==len(b);tab={}
    for d in range(1-n,n):
        der=Counter()
        for j in range(max(0,d),min(n,n+d)):
            l,r=a[j];p,q=b[j-d]
            der[l-q]+=1;der[r+1-q]-=1;der[l-p+1]-=1;der[r+2-p]+=1
        slope=z=0
        for s in range(min(der),max(der)+1):
            slope+=der[s];z+=slope
            assert z>=0
            if z:tab[s,s+d]=z
        assert not slope and not z
    return tab

def young(f,g):
    yd=sum(abs(x-y) for P,Q in zip(rows(f),rows(g)) for x,y in zip(P,Q))
    assert yd%2==0
    y=z=cost=0
    for a,b in zip(f,g):
        y+=a//2-b//2;z+=a%2-b%2;cost+=abs(y)+abs(z)
    assert y==z==0 and cost==yd
    return yd//2


def prices(f,g):
    h=hist(f,g);A=box(f)[-1]
    assert events(f,g)==h
    k=A-max(h.values());k0=A-h[0,0];ky=young(f,g)
    assert k0+sum(max(0,max(a,x)-min(b,y))for (a,b),(x,y) in zip(rows(f),rows(g)))==ky
    return k,k0,ky


def graph(family):
    # BFS over each price cutoff, not Kruskal.
    n=len(family);r=n.bit_length()-1;assert n==2**r
    edges={(i,j):prices(a,b)for i,a in enumerate(family) for j,b in enumerate(family) if i<j}
    answer=[]
    for mode in range(3):
        table={pair:value[mode] for pair,value in edges.items()}
        lower=max(min(v for (i,j),v in table.items()if (i^j)&(1<<k)) for k in range(r))
        upper=max(v for (i,j),v in table.items()if (i^j).bit_count()==1)
        by=[]
        for k in sorted(set(table.values())):
            part=[];todo=set(range(n))
            while todo:
                v=todo.pop();q=[v]
                for u in q:
                    step={j for j in todo if table[tuple(sorted((u,j)))]<=k}
                    q.extend(step);todo-=step
                part.append(tuple(sorted(q)))
            by.append((k,part))
            if len(part)==1:break
        answer.append((lower,by[-1][0],upper))
    return edges,answer


def graph_examples():
    # A maximum price k is not the same query as a realizable loss k.
    a=literal('31112110');b=star(a);A=box(a)[-1]
    assert {A-v for v in hist(a,b).values()}|{A}=={1,3,4,5,6,7}
    for fam,i,shift in [(tower('3223100',(8,'323312000')),1,(1,-1)),
                        (tower('331122100',(5,'322213200')),2,(5,-5))]:
        h=hist(fam[0],fam[i]);assert events(fam[0],fam[i])==h
        assert [(y-x,x)for (x,y),c in h.items() if c==max(h.values())]==[shift]
    f,g=literal('31120'),literal('31210')
    assert jt(f)!=jt(g) and prices(f,g)==(1,1,1)
    e,t=graph(tower('3120',(3,'3120')))
    assert {p[1]for (i,j),p in e.items()if i^j==3}=={4,5}
    assert {p[2]for (i,j),p in e.items()if i^j==3}=={4,6}
    e,t=graph(tower('3120',(2,'3120'),(5,'311120')));assert t[1:]==[(17,20,21)]*2
    e,t=graph(tower('31220',(4,'311120'),(5,'32121300')));assert t[0]==(16,16,17)
    fam=tower('31320120',(2,'3120'),(3,'311210'))
    assert [prices(fam[0],fam[i])[0] for i in (3,1)]==[10,11]
    fam=tower('3120',(2,'3120'),(3,'31120'))
    for i in (0,2):
        h=hist(fam[i],fam[i+1]);A=box(fam[i])[-1]
        assert A-max(h.values())==3 and ((A-9) in h.values())==(i==0)
    for r in range(1,7):
        for multi in (False,True):
            gens=[((1<<(j-i))-1)<<i for i in range(r) for j in range(i+1,(r if multi else i+1)+1)]
            first={0:0};paths=Counter({0:1});q=[0]
            for v in q:
                for g in gens:
                    y=v^g
                    if y not in first:first[y]=1+first[v];q.append(y)
                    if first[y]==first[v]+1:paths[y]+=paths[v]
            assert len(q)==1<<r
            for v in q:
                k=(v^(v<<1)).bit_count()//2 if multi else v.bit_count()
                assert first[v]==k and paths[v]==(factorial(2*k)//(1<<k) if multi else factorial(k))
    print('translation holes, both unique optimizing lags, XOR and threshold counterexamples, both path counts pass')


def hit(first, second, s):
    a,b = first
    c,d = second
    return max(0,min(b,d+s)-max(a,c+s)+1)


def raised_ends(word):
    h = box(J(word))[0]
    assert h == 40
    caps = [(1,0),*diagonal(J(word)),(1-h,-h)]
    return tuple((a-j-1,b-j) for j,(a,b) in enumerate(caps))


def exterior():
    family = tower('31121220',(4,'31120'),(3,'312300'),(3,'312300'))
    assert len(family) == 16
    for w in family:
        assert box(w) == (127,134,506) and len(w) == 261
        r = record(w)
        prefix = r[0][1]
        pitches_by_prefix = [pitches(prefix)]
        for p,e in r[1:]:
            prefix = put(prefix,p,e)
            pitches_by_prefix.append(pitches(prefix))
        assert pitches_by_prefix == [(),(4,),(3,12),(3,9,36)]
    histograms = []
    for first,second,overlap in ((4,1,351),(12,9,350)):
        f,g = family[first],family[second]
        h = hist(f,g)
        assert h == events(f,g)
        assert len(h) == 2882 and h[0,0] == 220 and h[22,-20] == 348
        assert h.most_common(2)[0] == ((-13,17), overlap)
        assert h.most_common(2)[1][1] == 348
        assert young(f,g) == 306 and 506-max(h[i,i] for i in range(-126,127)) == 170
        interval_f, interval_g = diagonal(f), diagonal(g)
        profile = tuple(sum(hit(interval_f[z], interval_g[z-30], -13)
                            for z in range(30+k,260,3)) for k in range(3))
        assert profile == ((155,118,78) if first==4 else (118,154,78))
        histograms.append(h)
        for scale in (2,4):
            grown = []
            for word in (f,g):
                result = word
                for _ in range(scale.bit_length()-1):
                    result = put(result,2,literal('310'))
                actual = cells(result)
                expected = {(r,scale*c+(1-scale)*r+u) for r,c in cells(word) for u in range(scale)}
                assert actual == expected
                grown.append(actual)
            A,B = grown
            for s,c in ((-13,17),(-13,16),(22,-20),(0,0),(126,-132),(-126,133),(127,0)):
                for rho in range(scale):
                    shift = scale*c + (1-scale)*s + rho
                    actual = sum((r+s,col+shift) in A for r,col in B)
                    assert actual == (scale-rho)*h[s,c] + rho*h[s,c+1]
                    assert (actual == scale*overlap) == ((s,shift) == (-13,30*scale-13))
        assert box(f)[2] == 506
    assert hist(family[0],family[7]) == hist(family[8],family[15])
    prev = tower('31121220',(4,'31120'),(3,'312300'))
    u,v = (raised_ends(prev[i]) for i in (4,1))
    assert (u[10],v[0],u[-1],v[77]) == ((-15,-13),(0,0),(-127,-127),(-113,-112))
    for q in range(-86,87):
        a,b = (u,v) if q>=0 else (v,u)
        k = abs(q)
        for s in range(-126,127):
            r = s if q>=0 else -s
            difference = histograms[0][s,s+3*q] - histograms[1][s,s+3*q]
            assert difference == hit(a[k],b[0],r)-hit(a[-1],b[-1-k],r)
            assert abs(difference) <= 1
    print('PASS: canonical ranks, signed endpoint identity, named prices and exact dilation')


def corner_prices():
    radii=[]
    for r in range(1,65):
        t=1<<r;k=(r+1)//2
        calc=k*comb(r,r//2)-sum(max(0,k-1-2*j)*comb(r,j)for j in range(r+1))
        steps=[sum(comb(r,x-1)*min(x,abs(x-s))for x in range(1,r+2))for s in range(1,r+2)]
        assert min(steps)==steps[k]==calc
        if r<=8:radii.append(calc)
        assert calc>=t//2
    assert radii==[1,2,5,11,28,58,130,269]
    for r in range(2,5):
        t=1<<r;fam=[corner(r,i) for i in range(t)]
        for f in fam:assert Counter(y-x for x,y in rows(f))==Counter({q+1:comb(r,q)for q in range(r+1)})
        e,tt=graph(fam)
        assert [v[1] for v in tt]==[radii[r-1],r*t//2,r*t//2]
        for (i,j),v in e.items():
            assert min(v)>=t//4
            if i^j<t//2 and (i^j).bit_count()==1:assert v==(t//4,)*3
            if i^j>=t//2:assert v[1:]==(r*t//2,)*2 and v[0]>=radii[r-1]
            if r==2:assert v[0]<=2
    f=corner(7);p=[]
    for j in [64,65,66,68,72,88]:
        g=corner(7,j);assert len(record(g))==7
        p.append(box(f)[2]-max(hist(f,g).values()))
    assert p==[130,131,132,133,134,135]
    print('median formula through 64; thresholds',radii,'rank-seven crossings',p)
    ns=0
    for r in range(1,5):
        for i in range(1,r+1):
            if r==1:f,g=corner(1),corner(1,1)
            elif i==r:
                old=corner(r-1);f=put(old,3,literal('312300'));g=put(old,3,literal('330210'))
            else:
                f=corner(i);g=corner(i,1<<(i-1))
                for _ in range(r-i-1):f=put(f,4,literal('32303200'));g=put(g,4,literal('32303200'))
                f=put(f,2,literal('3120'));g=put(g,2,literal('3120'))
            assert prices(f,g)==(1<<(i-1),)*3
            assert sum((x!=y)<<k for k,(x,y) in enumerate(zip(record(f),record(g))))==1<<(i-1)
            ns+=1
    print('sharp coordinate examples',ns)


if __name__ == '__main__':
    graph_examples()
    exterior()
    corner_prices()
    print('ALL PASS')
