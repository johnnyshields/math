r"""Paper section `sec:local-move-limits` (Limits of local moves).

Compare exact prefixes and middle-tableau counts on the listed witnesses.
"""
from collections import Counter
from tableau_support.gap import slots
from tableau_support.forced import anchored, shift, put, profile, throughout, step_word, single_jump
from tableau_support.pieri import starts, L, trace, desc, star
from tableau_support.sync import trysync
from tableau_support.duality import graph, colors, act
from tableau_support.segments import segmentations, flip
from tableau_support.obstructions import constrained, by_packet, move_queue, enum, band, realize, drops


def pulses():
    e=(3,1,3,0,3,1,0,0);p,h,b,k=4,2,3,2
    ins,a,s=anchored(h,b,e,p);z=shift(set(range(h)),h-1,k); x=set(range(b,b+h))
    f=put(tuple(int(i in z)+2*int(i not in x) for i in range(h+b)),e,p)
    ans={}; hist=Counter()
    for v in throughout(f,30):
        w=initial=step_word(profile(f)[0],v);u,t=z,x;got=[]
        for i in reversed(range(k)):
            u=shift(u,h+i,-1)
            d,j,w=single_jump(*ins(u,t),p,(h-1+i)*p+a,0,w)
            assert j==len(w)+1 and (d-s)%p==0
            r=(d-s)//p;t=shift(t,r+1,-1);assert t is not None;got.append(r)
        ans.setdefault(tuple(got),initial);hist[tuple(got)]+=1
    assert hist=={(2,1):29,(2,3):1} and len(ans)==2
    print('two-pulse input starts/finishes',profile(f),'phases',a,s)
    for k,v in sorted(ans.items()): print('two-pulse output',k,'input',','.join(map(str,v)))
    a=next(starts(L,3,(3,3,2,0,0),2)); seq=list(trace(*a));o=seq[-1]; q=trysync(*a)
    assert o[0] and o[1]==len(o[3]) and desc(a[-1])!=desc(o[3])
    assert q[0]=='bad' and q[-1][-1]==[]
    print('strip',a,'output',o,'descents',desc(a[-1]),desc(o[3]))
    print('strip collision',q)


def witnesses():
    d=(3,3,0,1,0)
    for a,count in zip((d,star(d)),(173204,203030)):
        h=by_packet(a)[1];assert sum(h.values())==33233200 and h[0]==constrained(a)==count
        print('packet',a,'start/finish',profile(put(a,L,3)),'all',sum(h.values()),'constrained',h[0]);
    w=(4,3,10,13,12,14,15,7,11,8,6,9,5,1,2);comp=graph(L,w);assert len(comp)==26
    hist=Counter(colors(3,v) for v in comp);assert hist[(0,0,1,1)]==3 and hist[(1,1,0,0)]==4
    rows=[['word','seams','start block','triple image']]
    for v in sorted(comp):
        c=colors(3,v)
        for i in range(len(c)-1):
            if c[i]!=c[i+1]:
                im=act(L,v,i);assert im in comp and act(L,im,i)==v
                rows.append([v,c,i,im])
    assert len(rows)==55
    print('triple closure',len(comp),'arcs',len(rows)-1,dict(sorted(hist.items())))
    w=(6,3,7,9,1,8,5,2,4);c=(0,1);cuts=list(segmentations(c,3));assert len(cuts)==3
    for a in cuts:
        z=flip(w,a);assert any((z[j-1]>z[j])!=c[j//3-1]for j in a[:-1]);print('segmentation',a,z,colors(3,z))
    w=next(enum(put(L,L,3)));assert band(realize(L,L,3,w),3)is None
    z=move_queue(L,L,3,w,labels=range(len(w)));assert drops(w)!=drops(z);print('raw',w,z,drops(w),drops(z))


def paths(y,x):
    if y==x:
        yield ()
        return
    for i,a in enumerate(y):
        if a<x[i] and (i+1==len(y) or y[i+1]>a+1):
            for w in paths(y[:i]+(a+1,)+y[i+1:],x):
                yield (a,)+w


def tally(e,p):
    f=put(L,e,p)
    y,x=profile(f)
    h,b=profile(L)
    (a,t),(c,z)=slots(e,p)
    results=Counter(); mass=Counter(); edges=Counter()
    gates={}
    for side,token,tag,domain in (('A',t,a,set(h)), ('B',z,c,set(range(4))-set(b))):
        for i in domain:
            if i+1 in domain or i==3:
                continue
            q=p*i+tag
            bottom=token==1
            v=tuple(sorted((set(y)-{q})|{q+p})) if bottom else y
            w=x if bottom else tuple(sorted((set(x)-{q+p})|{q}))
            if all(l<=r for l,r in zip(v,w)):
                gates[q,bottom]=(side,i,v,w)
    for (q,bottom),(side,i,v,w) in gates.items():
        for word in paths(v,w):
            d,j,out=single_jump(y,x,p,q,0 if bottom else len(word)+1,word)
            s,k,u,r=gates[d,j==0]
            assert desc(out)==desc(word)
            results[side,i]+=1
            mass[side]+=1
            edges[side+i*'_',s+k*'_']+=1
    print('p',p,'types',t,z,'gate counts',dict(results),'sums',dict(mass),'transitions',dict(edges))
    assert (mass['A']==mass['B']) == (t!=z)
    return results, edges


def carrier_counts():
    for shape in (L,star(L)):
        totals, edges = tally(shape,2)
        assert totals == {('A',1):80,('B',0):96,('B',2):16}
        assert edges == {('A_','B'):80,('B','A_'):80,('B','B__'):16,('B__','B'):16}
    totals, edges = tally(L,3)
    assert totals == {('A',1):80,('B',0):40,('B',2):40}
    assert edges == {('A_','B'):40,('A_','B__'):40,('B','A_'):40,('B__','A_'):40}


if __name__=="__main__":
    pulses()
    witnesses()
    carrier_counts()
    print("ALL PASS")
