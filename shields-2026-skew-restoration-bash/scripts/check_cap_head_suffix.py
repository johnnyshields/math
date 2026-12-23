"""The cap and head windows of the source start lists of a composed mark.

For a legal mark of period `p` and width `w`, an outer `D` and the composite `F = D o E`, the native
birth starts of a prime `pi` of span `B` are the least positions of the interior components of `F`
(and of its half-turn) whose Schur function is `pi`.  With `E_B = p + w - B`, the script checks, for
both readings and every prime class occurring with `0 < B <= w`:

1. the first private windows reflect: the starts of `F` in `[w + 1, p)` are the reflection about
   `E_B` of the starts of the half-turn in `[w + 1, p)`;
2. the head relation (`OrdinaryCapHeadSuffix`): the reflection about `E_B` of the starts of one
   reading in its second head window `[p, p + w]` is either the cap-window starts `[0, w]` of the
   opposite reading with the occurrence at zero prepended, or a suffix of them (the cap prepends
   early starts);
3. the head-end statements, in the coordinates `y = a - p` of the head window and `y = a - M p` of
   the end window, for each reading: `R1`, a start `a` in `[p, p + w]` whose block ends before
   `p + w` gives the start `a + (M - 1) p`; `R2`, a start `a >= M p` with `a - (M - 1) p` not a
   start lies above every head start, `a - M p > a' - p` for every start `a'` in `[p, p + w]`.
   These two give the head relation (2) by `cap_head_relation`.
4. the tails: with `h = max (s, t)` for the middle phases `(s, t)` of the mark (and `max (w - t,
   w - s)` for the half-turn, whose tails are exchanged), the cap-window starts above `h` are the
   head-window starts above `h`, shifted down by `p`.

The head relation (2) and the private reflection (1) are measured without `h`; the tail equality (3)
is the only assertion that uses it, and the same function `phase_bound` is checked at the nine-cell
instance below, whose phases `s = 2`, `t = 1` were read off in Lean.

Paper section: `rs:two-window-cutoff` ("Source upper bound at the longer cutoff": the true first
cap of a direction is the native zero board with column zero replaced inside its first component).
The scope is the searched range: inner shapes of at most `MAX_E` cells, all four attachments, outer
shapes of two or three cells.  All three outcomes occur, including the smallest instance where the
cap prepends an early start the head lacks (inner shape of six cells, `p = 3`, `w = 2`,
attachment c, outer a vertical domino).  Evidence only; no Lean data is read.
"""
import sys
from check_slot_residual_cut import shapes, marks, compose, norm, shift, span
from check_selected_vs_placed import dual_jt
from collections import defaultdict, Counter

def rotate(S): return norm(frozenset((-i, -j) for i, j in S))
def content(x): return x[1]-x[0]

def blocks(S):
    """list of (start, B, schurkey) of the interior components, start = min content - min content of S."""
    off = min(content(x) for x in S)
    inter = {x for x in S if (x[0]+1, x[1]+1) in S}
    seen = set(); out = []
    for x in sorted(inter):
        if x in seen: continue
        comp = {x}; todo = [x]; seen.add(x)
        for (i, j) in todo:
            for q in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
                if q in inter and q not in seen:
                    seen.add(q); comp.add(q); todo.append(q)
        C = norm(frozenset(comp))
        c0 = min(content(y) for y in comp) - off
        c1 = max(content(y) for y in comp) - off
        key = tuple(sorted(dual_jt(C).items()))
        out.append((c0, c1 - c0 + 1, key))
    return out

def reflect(E, xs): return sorted(E - a for a in xs)

def phase_bound(m):
    """The middle phases `(s, t)` of the mark, from the tail definitions of the Lean
    development: with `lo` and `hi` the first and last row of the diagonal of `E` at relative content
    `a`, `dLo a = lo (a + p) - v_row - lo a` and `dHi a = hi (a + p) - v_row - hi a`; the lower tail is
    `{a : 0 < dLo a or dHi a < 0}` and the upper tail `{a : dLo a < 0 or 0 < dHi a}`, for `0 <= a < w`.
    The lower tail is the residues `[s, w - 1]` and the upper tail the residues `[0, t - 1]`.  The
    empty mark has phases `(0, 0)`."""
    if not m.W: return 0, 0
    c0 = min(content(x) for x in m.E)
    def lo(a): return min(x[0] for x in m.E if content(x) == c0 + a)
    def hi(a): return max(x[0] for x in m.E if content(x) == c0 + a)
    lower = [a for a in range(m.w) if (lo(a + m.p) - m.v[0] - lo(a) > 0) or (hi(a + m.p) - m.v[0] - hi(a) < 0)]
    upper = [a for a in range(m.w) if (lo(a + m.p) - m.v[0] - lo(a) < 0) or (hi(a + m.p) - m.v[0] - hi(a) > 0)]
    sph = min(lower) if lower else m.w
    tph = len(upper)
    assert lower == list(range(sph, m.w)) and upper == list(range(tph)) and 1 <= sph, (m, lower, upper)
    return sph, tph


stats = Counter(); bad = []
MAX_E = 11
for n in range(2, MAX_E+1):
    for Esh in shapes(n):
        for m in marks(Esh):
            if m.w < 1: continue
            p, w = m.p, m.w
            for dn in (2, 3):
                for D in shapes(dn):
                    if span(D) < 2: continue
                    F = compose(D, m); R = rotate(F)
                    bF = blocks(F); bR = blocks(R)
                    classes = {(B, k) for (_, B, k) in bF + bR}
                    for (B, key) in classes:
                        if not (0 < B <= w): continue
                        Lp = sorted(c0 for (c0, b, k) in bF if (b, k) == (B, key))
                        Lm = sorted(c0 for (c0, b, k) in bR if (b, k) == (B, key))
                        E = p + w - B
                        # sanity: private reflection (proved theorem)
                        privP = [a for a in Lp if w+1 <= a < p]
                        privM = [a for a in Lm if w+1 <= a < p]
                        assert privP == reflect(E, privM), ('private', Esh, m, D)
                        capM = [a for a in Lm if a < w+1]; capP = [a for a in Lp if a < w+1]
                        for L_ in (Lp, Lm):
                            Ls_ = set(L_); Mp_ = span(D) * p
                            assert all((a + Mp_ - p) in Ls_ for a in L_ if p <= a and a + B < p + w), ('R1', Esh, m, D)
                            assert all(all(a2 - p < a - Mp_ for a2 in L_ if p <= a2 < p + w + 1)
                                       for a in L_ if Mp_ <= a and (a - (Mp_ - p)) not in Ls_), ('R2', Esh, m, D)
                        s_, t_ = phase_bound(m)
                        # the half-turn exchanges the tails: its phases are `(w - t, w - s)`
                        for L, h in ((Lm, max(w - t_, w - s_)), (Lp, max(s_, t_))):
                            cap_ = [a for a in L if a <= w]; head_ = [a - p for a in L if p <= a <= p + w]
                            assert [a for a in cap_ if a > h] == [a for a in head_ if a > h], ('tails', Esh, m, D)
                        segP = [a for a in Lp if p <= a < p+w+1]; segM = [a for a in Lm if p <= a < p+w+1]
                        headM = reflect(E, segP); headP = reflect(E, segM)
                        def ok(head, cap):
                            if head == [0] + cap: return 'del'
                            if len(head) <= len(cap) and cap[len(cap)-len(head):] == head: return 'pre' if len(head) < len(cap) else 'eq'
                            return None
                        r1, r2 = ok(headM, capM), ok(headP, capP)
                        stats[(r1, r2)] += 1
                        if r1 is None or r2 is None:
                            if len(bad) < 3: bad.append((sorted(Esh), p, w, m.case, sorted(D), B, 'Lp', Lp, 'Lm', Lm, headM, capM, headP, capP))
assert not bad, bad
assert stats[('pre', 'eq')] + stats[('eq', 'pre')] > 0 and stats[('del', 'del')] > 0, stats

# A window can hold two starts of one class at or below the phase bound `h = max (s, t)`, so no proof
# of the head relation may use "at most one low start".  The inner shape has nine cells, `W` is a
# vertical column of three cells, `v = (-2, 2)`, `p = 4`, `w = 3`, case a, with lower-tail phase
# `s = 2` and upper-tail phase `t = 1` (read off the marked diagonals), so `h = 2`.  The outer is a
# horizontal domino; the class of `B = 1` has starts 2, 4, 6, 8, so the head window `[p, p + w]`,
# shifted down by `p`, carries the two starts 0 and 2, both at or below `h`.
E9 = frozenset({(1, 2), (4, 0), (2, 1), (3, 1), (1, 1), (2, 0), (3, 0), (0, 2), (2, 2)})
m9 = [m for m in marks(E9) if m.case == 'a' and m.v == (-2, 2) and m.W == frozenset({(4, 0), (2, 0), (3, 0)})]
assert len(m9) == 1 and (m9[0].p, m9[0].w) == (4, 3)
F9 = compose(frozenset({(0, 0), (0, 1)}), m9[0])
starts9 = sorted(c0 for (c0, b, k) in blocks(F9) if b == 1)
assert starts9 == [2, 4, 6, 8], starts9
head9 = [a - 4 for a in starts9 if 4 <= a <= 7]
assert phase_bound(m9[0]) == (2, 1)
assert head9 == [0, 2] and [a for a in head9 if a <= 2] == head9
print(sum(stats.values()), 'prime classes; outcomes', sorted(stats.items(), key=str))
print('PASS')
