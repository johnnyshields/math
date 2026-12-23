"""Slot residuals of the long native row probe: the cut after S and the coarse-only values.

For a legal mark (E, W, v, case) of period p and width w, the M-block row probe is the composite of
the mark with a horizontal row of M cells, and the m-block probe, m < M, is the shorter one with span
S = m p + w.  Their creation columns g_Q, g_Y solve the proper flag systems of the closed words
(rows xi_{j+1}, columns zeta_j, column 0 as the constant term), and chi_m = [raw * g_Y]_S is the
monic response of the short probe.  The script tests, on literal marks (I--IV by cell sets, as in
the gluing sweep) and on abstract periodic word patterns:

1. (abstract periodic words with slots, grid cuts imposed) the quotient d_m / chi_m of the residual
   d_m = [raw * g_Q]_{m p + s} at the row slot by chi_m is independent of m exactly when the long
   probe has the square cut before S + 1;  both outcomes occur, so the cut is load-bearing;
2. (literal marks, attachment (a), width at least 2) the long probe has the square cut before S + 1,
   the bit pair at S is (1, 0) when s < w and (0, 0) when s = w, and d_m / chi_m is independent of m;
3. (literal marks, attachments a, b, c, d) the slot value is a constant of every derivation of the free
   letters above the prime p that fixes the Schur functions of the m-block probes: the residual at the
   row slot (a, c) or the column coefficient at the column slot (b, d), as well as chi_m.  Constancy is
   tested by the gradient of the value, with respect to the free letters, lying in the span of the
   gradients of the Schur functions, in exact rational arithmetic with dual numbers.

Paper section: C.28.1, `subsec:maximal-words-aj` (the coarse-only individual quotient for every full
legal mark): the x-functional value d_j = nu chi_j with one low scalar nu, and the true cut after the
terminal.  No Lean data is read.
"""
import random
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product


def shift(S, v):
    return frozenset((i+v[0], j+v[1]) for i,j in S)


def norm(S):
    if not S:
        return frozenset()
    mi, mj = min(i for i,j in S), min(j for i,j in S)
    return shift(S, (-mi, -mj))


def endpoints(S):
    a=min(j-i for i,j in S); b=max(j-i for i,j in S)
    lo=[(i,j) for i,j in S if j-i==a]
    hi=[(i,j) for i,j in S if j-i==b]
    assert len(lo)==len(hi)==1, (S,lo,hi)
    return lo[0],hi[0]


def connected(S):
    if not S: return False
    todo=[next(iter(S))]; seen=set(todo)
    for i,j in todo:
        for q in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
            if q in S and q not in seen: seen.add(q); todo.append(q)
    return len(seen)==len(S)


def skew(S):
    if not connected(S): return False
    rows=sorted({i for i,j in S})
    if rows != list(range(rows[0],rows[-1]+1)): return False
    lr=[]
    for i in rows:
        js=sorted(j for k,j in S if k==i)
        if js!=list(range(js[0],js[-1]+1)): return False
        lr.append((js[0],js[-1]))
    return all(a[0]>=b[0] and a[1]>=b[1] for a,b in zip(lr,lr[1:]))


def span(S):
    return max(j-i for i,j in S)-min(j-i for i,j in S)+1 if S else 0


def diag(S):
    sw,_=endpoints(S)
    T=shift(S,(-sw[0],-sw[1]))
    N=span(T)
    return [(min(i for i,j in T if j-i==k),max(i for i,j in T if j-i==k)) for k in range(N)]


def bits(S):
    d=diag(S)
    return ([None]+[d[k-1][0]-d[k][0] for k in range(1,len(d))],
            [None]+[d[k-1][1]-d[k][1] for k in range(1,len(d))])



@dataclass(frozen=True)
class Mark:
    E: frozenset
    W: frozenset
    v: tuple
    case: str
    @property
    def p(self): return self.v[1]-self.v[0]
    @property
    def w(self): return span(self.W)


def iv(E,W,v):
    O=E-W-shift(W,v)
    Oh={x for x in O if (x[0]+1,x[1]+1) in O}
    if not Oh:return True
    inf=frozenset().union(*(shift(E,(k*v[0],k*v[1])) for k in range(-3,4)))
    for k in range(-2,3):
        Wk=shift(W,(k*v[0],k*v[1]))
        Wh={x for x in inf if (x[0]+1,x[1]+1) in Wk} | {x for x in Wk if (x[0]+1,x[1]+1) in inf}
        if any((i+di,j+dj) in Oh for i,j in Wh for di,dj in ((1,0),(-1,0),(0,1),(0,-1))):return False
    return True


@lru_cache(maxsize=None)
def marks(E):
    return tuple(m for p in range(span(E)//2+1,span(E)+1) for m in marks_at(E,p))


@lru_cache(maxsize=2048)
def marks_at(E,period):
    assert skew(E)
    sw,ne=endpoints(E); N=span(E)
    if period==N:
        return (Mark(E,frozenset(),(ne[0]-sw[0],ne[1]-sw[1]+1),'a'),)
    out=[]
    for p in (period,):
        w=N-p; candidates=[]
        for y in E:
            if y[1]-y[0]-(sw[1]-sw[0])!=p:continue
            v=(y[0]-sw[0],y[1]-sw[1])
            W=E & shift(E,(-v[0],-v[1]))
            if sw not in W or ne not in shift(W,v) or span(W)!=w or not skew(W):continue
            candidates.append((W,v))
        for W,v in candidates:
            if any(W<W2 for W2,v2 in candidates):continue
            T=shift(W,v); O=E-W-T
            if not all(skew(S) for S in (E-W,E-T,O)):continue
            if not iv(E,W,v):continue
            x,y=endpoints(O)
            lows=[]; highs=[]
            if (x[0],x[1]-1) in W:lows.append('H')
            if (x[0]+1,x[1]) in W:lows.append('V')
            if (y[0],y[1]+1) in T:highs.append('H')
            if (y[0]-1,y[1]) in T:highs.append('V')
            for L,R in product(lows,highs):
                out.append(Mark(E,W,v,{('H','H'):'a',('V','V'):'b',('H','V'):'c',('V','H'):'d'}[L,R]))
    return tuple(out)


def compose(D,m):
    sw,_=endpoints(D); D=shift(D,(-sw[0],-sw[1]))
    intervals=diag(D)
    origins={}
    S=set()
    for i,j in D:
        t=j-i;lo,hi=intervals[t]
        z={'a':i,'b':-i,'c':i-lo,'d':i-hi}[m.case]
        v=(t*m.v[0]+z,t*m.v[1]+z)
        origins[i,j]=v
        S.update(shift(m.E,v))
    for i,j in D:
        if (i-1,j) not in D or m.case not in 'cd':continue
        t=j-i; lo,hi=intervals[t]; lo2,hi2=intervals[t+1]
        same=(i-lo==i-1-lo2) if m.case=='c' else (hi-i==hi2-(i-1))
        if same:
            o=origins[i,j];sgn=1 if m.case=='c' else -1
            S.update(shift(shift(m.W,m.v),(o[0]+sgn,o[1]+sgn)))
    R=norm(S)
    assert skew(R),(m,D,R)
    return R



def shapes(n):
    """All connected shapes with n cells, via compositions and adjacent overlap."""
    def comps(n):
        if not n: yield ();return
        for r in range(1,n+1):
            for tail in comps(n-r):yield (r,)+tail
    for rr in comps(n):
        for gg in product(*(range(1,min(a,b)+1) for a,b in zip(rr,rr[1:]))):
            left=[0]*len(rr)
            for i in range(len(rr)-2,-1,-1): left[i]=left[i+1]+rr[i+1]-gg[i]
            yield frozenset((i,j) for i,r in enumerate(rr) for j in range(left[i],left[i]+r))




# ---------------------------------------------------------------- linear algebra
class D:
    """Dual numbers over the rationals (a + b e, e^2 = 0)."""
    __slots__ = ('a', 'b')

    def __init__(s, a, b=0):
        s.a = Fraction(a)
        s.b = Fraction(b)

    def __add__(s, o):
        o = o if isinstance(o, D) else D(o)
        return D(s.a + o.a, s.b + o.b)
    __radd__ = __add__

    def __sub__(s, o):
        o = o if isinstance(o, D) else D(o)
        return D(s.a - o.a, s.b - o.b)

    def __mul__(s, o):
        o = o if isinstance(o, D) else D(o)
        return D(s.a * o.a, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = o if isinstance(o, D) else D(o)
        return D(s.a / o.a, (s.b * o.a - s.a * o.b) / (o.a * o.a))

    def __neg__(s):
        return D(-s.a, -s.b)


def solve(A, b):
    n = len(A)
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i].a != 0), None)
        if piv is None:
            return None
        M[i], M[piv] = M[piv], M[i]
        inv = D(1) / M[i][i]
        M[i] = [x * inv for x in M[i]]
        for r in range(n):
            if r != i and (M[r][i].a != 0 or M[r][i].b != 0):
                f = M[r][i]
                M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return [M[i][n] for i in range(n)]


def det(A):
    n = len(A)
    M = [r[:] for r in A]
    d = D(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i].a != 0), None)
        if piv is None:
            return D(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            d = -d
        d = d * M[i][i]
        inv = D(1) / M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] * inv
            M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return d


def rank(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk


def creation(raw, span, X, Y):
    """Creation column of the closed words (X, Y) on 1..span-1: g(0) = 1, g supported on the proper
    columns, and [raw * g] vanishes on the proper rows."""
    R = [k for k in range(1, span) if X[k] == 1]
    C = [k for k in range(1, span) if Y[k] == 1]
    if len(R) != len(C):
        return None
    sol = solve([[raw(r - c) for c in C] for r in R], [-raw(r) for r in R]) if R else []
    if sol is None:
        return None
    g = {0: D(1)}
    for c, v in zip(C, sol):
        g[c] = v
    return g


def resp(raw, g, n):
    t = D(0)
    for k, v in g.items():
        if k <= n:
            t = t + raw(n - k) * v
    return t


def schur(raw, span, X, Y):
    R = [span] + [k for k in range(1, span) if X[k] == 1]
    C = [k for k in range(1, span) if Y[k] == 1] + [0]
    return det([[raw(r - c) for c in C] for r in R])


def row(M):
    return frozenset((0, j) for j in range(M))


def words(R):
    """Lean span (the number of diagonals) and the closed words on 1..span-1."""
    A, B = bits(R)
    n = len(A)
    return n, {k: B[k] for k in range(1, n)}, {k: A[k] for k in range(1, n)}


# ---------------------------------------------------------------- 1. abstract word patterns
def pattern(p, w, s, t, Ex, Ey, m):
    span = m * p + w
    X, Y = {}, {}
    for k in range(1, span):
        q = k - p * min((k - 1) // p, m - 1)
        x, y, j = Ex[q], Ey[q], k // p
        if k % p == s:
            x = 1 if j == m else 0
        if k % p == t:
            y = 1 if j == 0 else 0
        X[k], Y[k] = x, y
    return span, X, Y


def grid_cuts(p, span, X, Y, upto):
    for j in range(1, upto + 1):
        a = j * p
        if a >= span:
            break
        if sum(1 for k in range(1, a) if X[k]) != sum(1 for k in range(1, a) if Y[k]):
            return False
    return True


def abstract_dichotomy(trials=60000, seed=1):
    random.seed(seed)
    stat = Counter()
    for _ in range(trials):
        p = random.randint(4, 6)
        w = random.randint(2, p - 2)
        s, t, M = random.randint(0, w), random.randint(0, w), 4
        rv = {k: Fraction(random.randint(1, 50), random.randint(1, 20)) for k in range(80)}
        rv[0] = Fraction(1)
        raw = lambda k: D(rv[k]) if k >= 0 else D(0)
        Ex = {q: random.randint(0, 1) for q in range(1, p + w)}
        Ey = {q: random.randint(0, 1) for q in range(1, p + w)}
        for r in range(1, w):
            Ex[p + r], Ey[p + r] = Ex[r], Ey[r]
        gs = {}
        ok = True
        for m in range(1, M + 1):
            span, X, Y = pattern(p, w, s, t, Ex, Ey, m)
            if not grid_cuts(p, span, X, Y, m):
                ok = False
                break
            g = creation(raw, span, X, Y)
            if g is None:
                ok = False
                break
            gs[m] = (span, g)
        if not ok:
            continue
        _, XM, YM = pattern(p, w, s, t, Ex, Ey, M)
        nus = []
        for m in range(1, M):
            chi = resp(raw, gs[m][1], m * p + w).a
            d = resp(raw, gs[M][1], m * p + s).a
            nus.append(d / chi if chi != 0 else None)
        S = 2 * p + w
        cut = sum(1 for k in range(1, S + 1) if XM[k]) == sum(1 for k in range(1, S + 1) if YM[k])
        stat[(cut, len(set(nus)) == 1)] += 1
    return stat


# ---------------------------------------------------------------- 2, 3. literal marks
def probes_of(mk, Mmax):
    p, w = mk.p, mk.w
    out = {}
    for M in range(1, Mmax + 1):
        n, X, Y = words(compose(row(M), mk))
        assert n == M * p + w
        out[M] = (n, X, Y)
    return out


def slot_phase(mk, probes):
    """The slot residue s read from consecutive probes: the row slot of a, c (X changes at the last
    block) and the column slot of b, d (Y changes at the last block); None when the slot is the
    terminal residue itself."""
    p = mk.p
    idx = 1 if mk.case in 'bd' else 0
    n2, n3 = probes[2], probes[3]
    diffs = [k for k in range(1, n2[0]) if n2[1 + idx][k] != n3[1 + idx][k]]
    if len(diffs) == 1:
        return diffs[0] - 2 * p
    if not diffs:
        return mk.w
    return None


def real_marks(max_cells, cases):
    seen = set()
    for n_cells in range(5, max_cells + 1):
        for E in shapes(n_cells):
            E = norm(E)
            if E in seen or not skew(E):
                continue
            seen.add(E)
            try:
                ms = marks(E)
            except AssertionError:
                continue
            for mk in ms:
                if mk.case in cases and mk.w >= 2:
                    yield mk


def slot_value(case, raw, g, m, p, s):
    """The slot value of the long probe: row residual (a, c) or column coefficient (b, d)."""
    return resp(raw, g, m * p + s) if case in 'ac' else g.get(m * p + s, D(0))


def real_ratio_and_cut(max_cells=9, seed=5):
    """Attachment (a): cut after S, bit pair at S, and the ratio d_m / chi_m."""
    random.seed(seed)
    stat = Counter()
    for mk in real_marks(max_cells, 'a'):
        p, w = mk.p, mk.w
        try:
            probes = probes_of(mk, 4)
        except AssertionError:
            continue
        s = slot_phase(mk, probes)
        if s is None:
            continue
        rv = {k: Fraction(random.randint(1, 30), random.randint(1, 9)) for k in range(100)}
        rv[0] = Fraction(1)
        raw = lambda k: D(rv[k]) if k >= 0 else D(0)
        gs = {m: creation(raw, *probes[m]) for m in probes}
        if any(g is None for g in gs.values()):
            continue
        n4, X4, Y4 = probes[4]
        nus, bits_at_S, cuts = [], set(), set()
        for m in range(1, 4):
            S = m * p + w
            chi = resp(raw, gs[m], S).a
            d = slot_value('a', raw, gs[4], m, p, s).a
            nus.append(d / chi)
            cuts.add(sum(1 for k in range(1, S + 1) if X4[k]) - sum(1 for k in range(1, S + 1) if Y4[k]))
            bits_at_S.add((X4[S], Y4[S]))
        stat[(s < w, tuple(sorted(cuts)), tuple(sorted(bits_at_S)), len(set(nus)) == 1)] += 1
    return stat


def real_constancy(per_class=2, max_cells=8, seed=21):
    """Gradient test of the slot value and of chi_m against the Schur functions of the probes."""
    random.seed(seed)
    done = Counter()
    result = Counter()
    for case in 'abcd':
        for mk in real_marks(max_cells, case):
            p, w = mk.p, mk.w
            try:
                probes = probes_of(mk, 5)
            except AssertionError:
                continue
            s = slot_phase(mk, probes)
            if s is None:
                continue
            key = (case, s < w)
            if done[key] >= per_class:
                continue
            M, L, top = 5, 5 * p + w, p
            base = {k: Fraction(random.randint(1, 30), random.randint(1, 9)) for k in range(L + 2)}
            base[0] = Fraction(1)

            def gradient(fun):
                comp = []
                for i in range(top + 1, L + 1):
                    raw = lambda k, i=i: D(base[k], 1 if k == i else 0) if k >= 0 else D(0)
                    comp.append(fun(raw).b)
                return comp

            cons = [gradient(lambda raw, k=k: schur(raw, *probes[k])) for k in range(1, M)]

            def in_span(vec):
                return rank(cons) == rank(cons + [vec])

            ok = True
            for m in range(1, M):
                gchi = gradient(lambda raw, m=m: resp(raw, creation(raw, *probes[m]), m * p + w))
                gval = gradient(lambda raw, m=m: slot_value(case, raw, creation(raw, *probes[M]), m, p, s))
                ok = ok and in_span(gchi) and in_span(gval)
            done[key] += 1
            result[key + (ok,)] += 1
    return result


def main():
    st = abstract_dichotomy()
    print('abstract patterns (cut after S, ratio constant):', dict(st))
    assert st[(True, True)] > 0 and st[(False, False)] > 0
    assert st[(True, False)] == 0, 'a cut after S with a non-constant ratio'
    assert st[(False, True)] == 0, 'constant ratio without the cut'
    rs = real_ratio_and_cut()
    print('literal marks, attachment (a):', dict(rs))
    assert rs and all(cuts == (0,) and ratio for (_, cuts, _, ratio) in rs)
    assert {k[0] for k in rs} == {True, False}
    for (below, _, bits_at_S, _) in rs:
        assert bits_at_S == (((1, 0),) if below else ((0, 0),))
    rc = real_constancy()
    print('literal marks, constancy of chi_m and of the slot value:', dict(rc))
    assert rc and all(k[2] for k in rc) and {k[0] for k in rc} == set('abcd')
    print('PASS')


if __name__ == '__main__':
    main()
