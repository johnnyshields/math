"""Two coarse unit moves on a horizontal ordinary template. Compare fusion with two single shuttles."""
from collections import Counter
from .compose import anchored
from .gap import profile,put,L,star,single_jump,step_word,desc
from .long_jumps import throughout


def push(u,i,dir):
    assert i in u and i+dir not in u
    return u-{i}|{i+dir}


class Pair:
    def __init__(self,e,p,y,x):
        self.e = e
        self.p = p
        h = len(y)
        self.y,self.x = set(y),set(x)
        self.n = max(x)+1
        self.insert,self.a,self.b = anchored(h,self.n-h,e,p)
        self.y0,self.x0=self.insert(self.y,self.x)

    def sample(self,n):
        for i in self.y:
            if i+1 in self.y or i+1>=self.n:
                continue
            y=push(self.y,i,1)
            for j in sorted(y):
                if j+1 in y or j+1>=self.n:
                    continue
                z=push(y,j,1)
                if any(u>v for u,v in zip(sorted(z),sorted(self.x))):
                    continue
                d=tuple(int(i in z)+2*int(i not in self.x) for i in range(self.n))
                f=put(d,self.e,self.p)
                for w in throughout(f,n):
                    yield True,i,j,tuple(step_word(profile(f)[0],w))

    def U(self,state):
        left,i,j,w=state
        p=self.p
        if left:
            y=self.insert(push(self.y,i,1),self.x)[0]
            t,k,w=single_jump(y,self.x0,p,self.a+p*j,0,w)
            assert k==len(w)+1 and t%p==self.b
            l=t//p
            x=self.insert(self.y,push(self.x,l+1,-1))[1]
            t,k,w=single_jump(self.y0,x,p,self.a+p*i,0,w)
            assert k==len(w)+1 and t%p==self.b
            return False,t//p,l,w
        x=self.insert(self.y,push(self.x,j+1,-1))[1]
        t,k,w=single_jump(self.y0,x,p,self.b+p*i,len(w)+1,w)
        assert k==0 and t%p==self.a
        l=t//p
        y=self.insert(push(self.y,l,1),self.x)[0]
        t,k,w=single_jump(y,self.x0,p,self.b+p*j,len(w)+1,w)
        assert k==0 and t%p==self.a
        return True,l,t//p,w

    def F(self,state):
        left,i,j,w=state
        if abs(i-j)>1:
            return left,j,i,w
        p=self.p
        d=min(i,j)
        t,k,w=single_jump(self.y0,self.x0,2*p,(self.a if left else self.b)+p*d,0 if left else len(w)+1,w)
        new=k==0
        assert t%p==(self.a if new else self.b)
        q=t//p
        base=self.y if new else self.x
        return (new,q+1,q,w) if q+1 in base else (new,q,q+1,w)

    def cycle(self,state,limit):
        seq=[]; cur=state
        while len(seq)<limit:
            seq.append(cur)
            temp=self.U(cur)
            assert self.U(temp)==cur
            seq.append(temp)
            cur=self.F(temp)
            assert self.F(cur)==temp and desc(cur[-1])==desc(state[-1])
            if cur==state:
                assert len(seq)==len(set(seq))
                return seq,True
        assert len(seq)==len(set(seq))
        return seq,False


def probe(h,b,e,p):
    a=Pair(e,p,range(h),range(b,b+h))
    stats=Counter()
    for start in a.sample(3):
        seq,closed=a.cycle(start,40002 if h==b==2 else 300)
        stats[len(seq),closed] += 1
        if not closed and h==b==2:
            assert len(seq)==40002
            print('fixed witness',start,'different states',len(seq),flush=True)
            return
    print(h,b,e,p,'observed (states,closed)',dict(stats),flush=True)
