r"""Paper section: rs:packed-intervals ("Central intervals in a packed source") and
rs:inventory (the four interior topologies).

Smallest concrete packed multiple-noncell chart over a legal singleton mark with p - w - 1 >= 1 and
a nonrow inner, found by search with the composition machinery of `_composition_helpers.py`
(copied verbatim as `_composition_helpers.py` in this directory):

  mark   E = {(-1,1), (-1,2), (0,0), (0,1)}, W = {(0,0)}, v = (-1,2), case a   (p = 3, w = 1)
  outer  D = skew shape with row lengths (2,4,3), gaps (1,2)                   (9 cells, span 6)
  parent H = D o_omega E                                                       (30 cells, span 19)

It asserts: the mark is legal and E is not a row; D is connected skew and packed,
span D = r + 1 + sum of the interior component spans with r = 2 components of spans (2,1) and one
of them noncell; the parent has span M p + w = 19; the interior of H has exactly the two high
children of spans 7 = 2p + w and 4 = p + w starting at contents p and 4p (so a_1 = 1, a_2 = 4);
and the closed gap words of H agree with the native words of E at every gap (r = 2 in (w, p)).
M = 6, not 5: M - (2 + 1) = r + 1 = 3.
Evidence only; no Lean data is read.
"""
import _composition_helpers as G


def interior(S):
    return frozenset((i, j) for (i, j) in S if (i + 1, j + 1) in S)


def components(S):
    S = set(S)
    comps = []
    while S:
        x = S.pop()
        comp, stack = {x}, [x]
        while stack:
            i, j = stack.pop()
            for c in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if c in S:
                    S.remove(c)
                    comp.add(c)
                    stack.append(c)
        comps.append(frozenset(comp))
    return comps


def words(S):
    rows = sorted({i for i, _ in S})
    ends = [(min(j for k, j in S if k == i), max(j for k, j in S if k == i)) for i in rows]
    X = [hi + 1 - i for i, (_, hi) in zip(rows, ends)]
    Y = [lo - i for i, (lo, _) in zip(rows, ends)]
    base = min(Y)
    return G.span(S), {x - base for x in X}, {y - base for y in Y}


E = frozenset([(-1, 1), (-1, 2), (0, 0), (0, 1)])
mark = G.singleton_mark(E)
assert mark.case == 'a' and G.legal(mark)
p, w = mark.period, mark.width
assert (p, w) == (3, 1) and p - w - 1 >= 1
assert len({i for i, _ in E}) == 2                      # not a row

D = G.from_profile([2, 4, 3], [1, 2])
assert G.is_connected_skew(D) and len(D) == 9 and G.span(D) == 6
comps = components(interior(D))
spans = sorted(G.span(C) for C in comps)
assert len(comps) == 2 and spans == [1, 2]
assert any(len(C) >= 2 for C in comps)                  # a noncell component
assert G.span(D) == len(comps) + 1 + sum(spans)         # MultiplePacked

H = G.compose(D, mark)
assert G.is_connected_skew(H)
M = G.span(D)
assert G.span(H) == M * p + w == 19
base = min(map(G.content, H))
high = sorted((min(map(G.content, C)) - base, G.span(C)) for C in components(interior(H)))
assert high == [(1 * p, 2 * p + w), (4 * p, 1 * p + w)], high

NE, XE, YE = words(E)
NH, XH, YH = words(H)
def Xw(N, Xs, k): return 0 if k == 0 else 1 if k == N else int(k in Xs)
def Yw(N, Ys, k): return 1 if k == 0 else 0 if k == N else int(k in Ys)
for j in range(1, M):
    for r in range(w + 1, p):
        assert Xw(NH, XH, j * p + r) == Xw(NE, XE, r)
        assert Yw(NH, YH, j * p + r) == Yw(NE, YE, r)
print("packed chart: p,w =", (p, w), "M =", M, "span H =", NH, "children (start, span) =", high)
print("ALL PASS")
