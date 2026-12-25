r"""Paper section `sec:packet-routes` (Packet walks and their endpoints).

Exact trajectory, normalization, rank, and return certificates on specified boards.
"""
from collections import Counter, defaultdict
from math import comb

from tableau_support.gap import profile,put,star,desc,single_jump,between,board,L,rsk,traverse
from tableau_support.double import Pair
from tableau_support.hooks import model,transport
from tableau_support.tableau_controls import filling
from tableau_support.geometry import decode,physical,rank,slots


def bits(w):return tuple((0,2,1,3)[int(x)]for x in w)
def word(w):return tuple(map(int,w))

a=bits('3212211210');assert decode(a,3)
assert bits('3210')==L and bits('33020')==star(bits('32300'))
assert profile(bits('31300'))==((0,2),(3,4))
assert profile(put(L,bits('31300'),4))==((0,2,4,6,10),(3,4,7,11,12))
for d,lists in (('33020',((0,1,3,4,7,9,10),(1,4,6,7,9,10,12))),('32300',((0,1,3,4,6,7,10),(1,3,4,7,9,10,12)))):
    assert profile(put(bits(d),L,3))==lists
z=bits('32303200'); assert z==(3,1,3,0,3,1,0,0) and tuple(i for i,k in slots(z,4))==(2,2)
for d,p,area in [('3210',2,20),('3210',3,23),('33021300',4,52),('32303200',4,58),('3232032200',5,80)]:
    g=put(put(L,bits(d),p),L,2)
    assert len(physical(g))==area and rank(g)==3
print('mask conversion: 3212211210, 3210, 33020/32300, 31300, 32303200; rank-three areas 20,23,52,58,80')

(y,x),(f,g)=board(L,2);w=word('10321323');u=word('32310212')
assert between(y,x,2,g,f,w)==u and between(y,x,2,f,g,u)==w
assert desc(w)==desc(u)==(1,3,4,6)
assert tuple(tuple(r)for r in rsk(w)[1])==((1,3,6,8),(2,4,7),(5,))
assert tuple(tuple(r)for r in rsk(u)[1])==((1,3,8),(2,6),(4,7),(5,))
print('opposite punctures: exact words, row insertion, descents, both directions')
tr=[];w=word('727549109866877352614325');f=put(L,z,4);filling(f,w)
v,length=transport(model(z,4),w,trace=tr)
counts = Counter(key for key,_,_ in tr)
assert (length,len(counts),sum(n>1 for n in counts.values()),max(counts.values())) == (85,64,11,6)
successors = defaultdict(set)
for key, packet, _ in tr:
    successors[key].add(packet)
assert sum(len(packets)>1 for packets in successors.values()) == 10
visits = [(i, packet, rows) for i, ((_, address), packet, rows) in enumerate(tr, 1)
          if address == (6,5,9,13)]
selected = [entry for entry in visits if entry[0] in (2,18,22,62)]
assert [(i, packet) for i, packet, _ in selected] == [
    (2,(7,2,6,8)), (18,(4,2,6,12)), (22,(6,2,4,12)), (62,(4,2,8,12)),
]
assert [rows for _,_,rows in selected[:2]] == [
    word('627538109746867352514324'), word('327628109655877443615324'),
]
assert v == word('427639109845877342615423')
assert transport(model(z,4)[::-1],v)==(w,length) and rsk(w)[1]==rsk(v)[1]
print('leftmost gap: 85 switches, 64 keys, 11 recurrent and 10 with different successors')

y=(0,1,3,4,7,10);x=(1,4,7,9,10,12);w=(10,11,7,8,9,6,7,8,4,5,6,3);v=(10,11,1,2,9,0,7,8,4,5,6,3)
clocks = list(traverse(y,x,6,0,0,w,check=True))
assert [step[:3] for step in clocks] == [(0,0,6), (1,6,3), (2,3,4), (3,4,0)]
assert [(step[3][step[2]-1], successor[3][step[2]-1])
        for step, successor in zip(clocks,clocks[1:])] == [(6,0),(7,1),(8,2)]
assert [[j for j in y if d < j < d+6] for d in (0,3)] == [[1,3,4],[4,7]]
assert clocks[-1][3] == v and single_jump(y,x,6,3,0,v)==(0,0,w)
print('length-six same-end exit and return verified')

jump=Pair(z,4,range(2),range(2,4));v=(10,13,6,12,9,1,8,2,14,13,11,12,10,7,0,9,8,5,6,4)
path,closed=jump.cycle((True,1,0,v),40002)
assert not closed and len(path)==len(set(path))==40002
print('two simultaneous requests: 40002 distinct states with both inverses checked; prefix only')

r=c=40
assert sum(comb(r-1,k)*comb(r+c-k,c-k) for k in range(min(c,r-1)+1)) == 267187202434949055228909391617
assert 1+c*(2*r-1) == 3161

print("ALL PASS")
