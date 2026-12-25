r"""Paper section `sec:punctures` (Slides between opposite punctures).

Exact one-jump and simultaneous-jump examples; residue statistics.
"""
from collections import Counter
from tableau_support import ball
from tableau_support.gap import L, between, desc, profile, rectangle, rsk
from tableau_support.tableau_controls import enum
from tableau_support.tableau import unrsk


def transpose(t):
    return tuple(tuple(row[k] for row in t if k<len(row)) for k in range(len(t[0])))


def superstandard(t):
    i=iter(range(1,1+sum(map(len,t))))
    return tuple(tuple(next(i) for _ in row) for row in t)


def normalization(p):
    (y,x),f,g=rectangle(2,2,L,p)
    bad = Counter()
    for src,dst in ((f,g),(g,f)):
        seen = set()
        for w in enum(src):
            a,q=rsk(w)
            if src==f:
                v=between(y,x,p,src,dst,w)
                assert desc(v)==desc(w)
                bad['all']+=1
                bad['rect']+=q!=rsk(v)[1]
                if p==2 and w==tuple(map(int,'10321323')):
                    assert v==tuple(map(int,'32310212'))
                    print('changed',profile(src),profile(dst),w,v,q,rsk(v)[1])
                    bad['witness']+=1
            if a in seen:
                continue
            seen.add(a)
            bad['coords']+=1
            for j,t in enumerate((superstandard(q),transpose(superstandard(transpose(q))))):
                moved=between(y,x,p,src,dst,unrsk(a,t))
                bad[j]+=rsk(moved)[1]!=t
    print('normalization',p,dict(bad))
    if p==2:
        assert (bad['all'],bad['rect'],bad['witness'])==(384,88,1)
    else:
        assert (bad['all'],bad['rect'],bad['coords'],bad[0],bad[1])==(3526,2082,42,8,8)


def residue():
    f,g,y,x,right,u = ball.parameters(L,2)
    print('sweep',y,x,right,u)
    for side, shape in enumerate((f,g)):
        count = lost = good = 0
        for w in enum(shape):
            vals=ball.letters(shape,w)
            if tuple(v%2 for v in vals)==(0,1,1,0,0,1,0,0):
                count += 1
                if {i+1 for i,(a,b) in enumerate(zip(w,w[1:])) if a>b} == {2,3,6}:
                    good += 1
                    print('joint',w,vals)
            if side==0:
                last,d,r,*_ = ball.sweep(y,x,2,right,u,vals)
                assert tuple(v%2 for v in vals)==tuple(v%2 for v in r)
                assert ball.sweep(y,x,2,not last,d,r)[:3]==(not right,u,tuple(vals))
                lost+=ball.desc(vals)!=ball.desc(r)
        assert count==24 and good==1-side and lost==176*(1-side)
        print('residues',side,count,good,lost)



if __name__=="__main__":
    normalization(2)
    normalization(3)
    residue()
    print("ALL PASS")
