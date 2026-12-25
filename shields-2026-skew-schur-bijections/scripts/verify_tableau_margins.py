r"""Paper section `sec:one-jump` (Residue weights and a one-jump slide).

Recompute the 40 distinct-port and 22 shared-port margins in the
proof of `thm:one-jump` from the endpoint splits and local bounds.
"""

from itertools import product
from collections import Counter, defaultdict


def cases():
    for pivot in range(4):
        seq='OJIK'[pivot:]+'OJIK'[:pivot]
        for k in range(5):
            right,left=seq[:k],seq[k:][::-1]
            def side(e): return 1 if e in right else -1
            def coord(e): return (right if side(e)==1 else left).index(e)
            def slope(a,b,s):
                return s if side(a)!=side(b) else (1 if coord(b)>coord(a) else -1)
            for s,t in product((-1,1), repeat=2):
                if s!=slope('I','O',s) or t!=slope('J','K',t):
                    continue
                delta=2+side('O')*slope('J','O',0)-(side('O')*s+side('J')*t)//2
                begin = dict(I=s,O=-s,J=t,K=-t)
                bounds=[(9,'-'),(9,'-')]
                possibilities=[]
                for a,b in product('IO','JK'):
                    if side(a)!=side(b):
                        continue
                    # Let x,y have order x,y along the CCW polygon boundary.
                    x,y = (a,b) if side(a)*(coord(b)-coord(a)) > 0 else (b,a)
                    price = int('I' not in (x,y) and x!='J' and y!='O')
                    idx=int(coord(a)<coord(b))
                    penalty=0
                    if idx==0 and side(a)==-1:
                        penalty = (begin[a]==1)+(begin[b]==-1)
                    if idx==1 and side(a)==1:
                        penalty = (begin[a]==-1)+(begin[b]==1)
                    bounds[idx]=min(bounds[idx],(price-penalty,a+b))
                    possibilities.append((a+b,idx,price,penalty))
                yield left,right,s,t,delta,bounds,possibilities


def repeated():
    # First repeated edge: its second use must be in the reverse direction,
    # hence a previous incoming slot I is the final outgoing slot K.
    seen=set()
    for pivot in range(3):
        seq='OJI'[pivot:]+'OJI'[:pivot]
        for k in range(4):
            right,left=seq[:k],seq[k:][::-1]
            def side(e): return 1 if e in right else -1
            def coord(e): return (right if side(e)==1 else left).index(e)
            def slope(a,b,s):
                return s if side(a)!=side(b) else (1 if coord(b)>coord(a) else -1)
            for s,t in product((-1,1),repeat=2):
                if s!=slope('I','O',s) or t!=slope('J','I',t):
                    continue
                if (left,right,s,t) in seen:
                    continue
                seen.add((left,right,s,t))
                delta=2+side('O')*slope('J','O',0)-(side('O')*s+side('J')*t)//2
                upper=side('I')*(s+t)//2
                yield left,right,s,t,delta,upper


expected = {
    ("KIJO", "."): ".2..",
    ("JOKI", "."): "..2.",
    ("IJO", "."): ".1..",
    ("KIJ", "O"): ".2.2",
    ("JOK", "I"): "1.1.",
    ("IJ", "O"): ".1.1",
    ("KI", "OJ"): "3221",
    ("JO", "IK"): "1223",
    ("I", "OJ"): "1111",
    ("K", "OJI"): "..11",
    ("J", "IKO"): "22..",
    (".", "OJI"): "..1.",
    (".", "OJIK"): "..2.",
    (".", "IKOJ"): ".2..",
    ("OIJ", "."): "...1",
    ("OKIJ", "."): "...2",
    ("IJOK", "."): "1...",
    ("OI", "J"): "..11",
    ("OKI", "J"): "..22",
    ("IJO", "K"): "11..",
    ("O", "JI"): "1.1.",
    ("OK", "JI"): "2312",
    ("IJ", "KO"): "2132",
    (".", "JIO"): "1...",
    ("O", "JIK"): "2.2.",
    ("I", "KOJ"): ".1.1",
    ("JOI", "."): "..1.",
    (".", "JIKO"): "2...",
    (".", "KOJI"): "...1",
    ("JO", "I"): "1111",
    ("J", "IO"): "11..",
    (".", "IOJ"): ".1..",
}

def main():
    table = defaultdict(dict)
    for left,right,s,t,loop,bounds,_ in cases():
        table[left or '.',right or '.'][s,t] = loop-sum(q for q,_ in bounds)
    for left,right,s,t,loop,bound in repeated():
        table[left or '.',right or '.'][s,t] = loop-bound
    signs = ((1,1),(1,-1),(-1,1),(-1,-1))
    actual = {side: ''.join(str(row.get(sign,'.')) for sign in signs) for side,row in table.items()}
    assert actual == expected
    totals = Counter()
    for (left,right),row in table.items():
        assert min(row.values()) > 0
        totals[len((left+right).replace('.',''))] += len(row)
    assert totals == {4:40,3:22}
    print('PASS: all one-jump planar margins (40 distinct-port, 22 shared-port)')
    print('ALL PASS')


if __name__ == '__main__':
    main()
