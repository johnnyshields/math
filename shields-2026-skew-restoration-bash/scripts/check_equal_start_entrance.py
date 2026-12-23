"""Literal split-zero entrances at equal reader starts (`cf = ct`): the hypotheses of the equal-start
mark, on a concrete mark.

Paper sections: `rs:endpoint-polarity` (equal-span end components with distinct connected primes)
and `rs:equal-end-middle` (equal-span end components of the same prime), the two-tail sector of
`rs:two-mixed-tails`.

For a legal mark `(E, W, v)` of case `a`, period `p`, width `w >= 3`, phases `(s, t)` with `s < w`,
`0 < t`, and the horizontal row of `M >= 3` cells, the script builds the composite `F` and its
half-turn, and checks the combinatorial hypotheses of `tts_SplitZeroMarkEqualDistinct` and
`tts_SplitZeroMarkEqualSame` (`Exit/TwoTailSplitEqMarkedDistinct.lean`, `Exit/TwoTailSplitEqCases.lean`):

 * the outer row is all-east with empty interior (a row of cells: one cell per diagonal), `M >= 3`;
 * the pin zero board is `Z = (X_W \\ {s}, Y_W \\ {t})` with the flags read off the window of `F` at the
   first pin, and it is split: the weak height `#cols - #rows` returns to zero before `w`;
 * its first and last positive components occupy `[0, B]` and `[w - B, w]` with `2 B < w`
   (equal span), and their Jacobi-Trudi Schur functions are computed exactly;
 * for `F` and its half-turn, the cap is the window at `0` with column `0` removed, the cut before
   `w + 1` is square (`hcut`, `hcutr`), the reader start is the last square component
   (`ReaderStart`: `bal(c) = 0`, `bal(k) > 0` for `c < k <= w`, `c` a column, `w` a row), and
   `cf = ct = w - B`;
 * `t < cf`, `w - s < ct`, and the two cut counts of `TtsSplitCuts` on the first-pin windows;
 * in the same-prime instance, the trailing block `[cf, w]` of the first-pin window has the flags of the
   cap in both readings (the claim of `tts_EqTrailFlags` for the mate `rotate F`);
 * in the distinct-prime instance, the leading block `[0, B]` of the first-pin window is the cap with
   one column replaced by column zero (`tts_distinct_lead_words`) and the trailing block `[cf, w]` has
   the flags of the cap (`tts_distinct_trail_flags`), in both readings of the mate `rotate F`;
 * the primes of the last square components of the two caps are the Schur functions of the end
   components; they are distinct in the instance for `tts_SplitZeroMarkEqualDistinct`
   (`TtsEndDistinct`) and equal in the instance for the same-prime subcase.

The half-turn `rotate F` is the mate `H` with the same Schur function (rotation invariance of the
skew Schur function is not recomputed).  Source-minimality of the chart and the phase definitions are
those of `check_slot_residual_cut.marks` and `check_all_east_chain.phase_bound`; they are not
re-derived here.  No Lean data is read.
"""
import sys
import sympy as sp
from check_slot_residual_cut import marks_at, compose, norm, span, row, skew, words, diag
from check_all_east_chain import rotate, phase_bound

HS = sp.symbols('h1:14')


def hh(n):
    return 0 if n < 0 else (1 if n == 0 else HS[n - 1])


def schur(rows, cols):
    """Jacobi-Trudi determinant of equal-length lists (positions relative to the component start)."""
    n = len(rows)
    assert n == len(cols)
    if n == 0:
        return sp.Integer(1)
    r, c = sorted(rows, reverse=True), sorted(cols, reverse=True)
    return sp.expand(sp.Matrix(n, n, lambda i, j: hh(r[i] - c[j])).det())


def cap(S, w):
    n, X, Y = words(S)
    R = [k for k in range(1, w + 1) if X.get(k, 0) == 1]
    C = [k for k in range(1, w + 1) if Y.get(k, 0) == 1]
    return X, Y, R, C


def reader_start(R, C, w):
    """The start of the last square component of a cap, or None."""
    if w not in R:
        return None
    bal = lambda k: sum(1 for x in R if x >= k) - sum(1 for y in C if y >= k)
    cs = [k for k in range(1, w) if bal(k) == 0 and k in C and all(bal(m) > 0 for m in range(k + 1, w + 1))]
    return max(cs) if cs else None


def last_prime(R, C, c):
    return schur([x - c for x in R if x >= c], [y - c for y in C if y >= c])


def check(Ecells, p, w, M, s, t, B, distinct):
    E = norm(frozenset(Ecells))
    assert skew(E) and span(E) == p + w
    ms = [m for m in marks_at(E, p) if m.case == 'a' and m.W and m.w == w]
    assert len(ms) == 1
    mk = ms[0]
    assert phase_bound(mk) == (s, t) and s < w and 0 < t
    # the outer row is all-east with empty interior: one cell per diagonal
    D = row(M)
    assert M >= 3 and len({j - i for i, j in D}) == len(D) == M
    F = compose(D, mk)
    assert span(F) == M * p + w
    G = rotate(F)
    # the zero board of the first pin window is (X_W - {s}, Y_W - {t})
    nW, XW, YW = words(mk.W)
    XWs = {k for k in XW if XW[k]} | {w}
    YWs = {k for k in YW if YW[k]} | {0}
    Xf, Yf, Rf, Cf = cap(F, w)
    Xt, Yt, Rt, Ct = cap(G, w)
    prow = [c for c in range(w + 1) if Xf.get(p + c, 0) == 1]
    pcol = [c for c in range(w + 1) if Yf.get(p + c, 0) == 1]
    assert set(prow) == XWs - {s} and set(pcol) == YWs - {t}, (prow, pcol, XWs, YWs)
    # split, with end components [0, B] and [w - B, w]
    height = [sum(1 for c in pcol if c <= k) - sum(1 for r in prow if r <= k) for k in range(w + 1)]
    assert all(h >= 0 for h in height) and height[w] == 0
    zeros = [k for k in range(w) if height[k] == 0]
    assert zeros, 'zero board must be split'
    first_end = min(zeros)
    last_start = max(zeros) + 1
    assert first_end == B and w - last_start == B and 2 * B < w, (first_end, last_start)
    comp = lambda a, b: schur([r - a for r in prow if a <= r <= b], [c - a for c in pcol if a <= c <= b])
    pL, pR = comp(0, B), comp(w - B, w)
    # caps: as many rows as positive columns up to w (square cut before w + 1), reader starts
    for X, Y in ((Xf, Yf), (Xt, Yt)):
        assert sum(1 for k in range(1, w + 1) if X.get(k, 0) == 1) == sum(1 for k in range(1, w + 1) if Y.get(k, 0) == 1)
    cf, ct = reader_start(Rf, Cf, w), reader_start(Rt, Ct, w)
    assert cf is not None and cf == ct == w - B
    assert t < cf and w - s < ct
    cnt = lambda X, a, lim: sum(1 for x in range(w + 1) if x < lim and X.get(a + x, 0) == 1)
    assert cnt(Xf, p, w + 1 - ct) == cnt(Yf, p, w + 1 - ct)
    assert cnt(Xt, p, w + 1 - cf) == cnt(Yt, p, w + 1 - cf)
    # the end primes of the two caps
    qf, qt = last_prime(Rf, Cf, cf), last_prime(Rt, Ct, ct)
    assert (qf != qt) == distinct, (qf, qt)
    assert {qf, qt} == ({pL, pR} if distinct else {pL})
    if not distinct:
        # the trailing block `[cf, w]` of the first-pin window agrees with the cap, in both readings
        # of the mate `rotate F` (the readings `rotate F` and `F`): `tts_EqTrailFlags`
        for X, Y in ((Xf, Yf), (Xt, Yt)):
            for x in range(cf, w + 1):
                assert X.get(p + x, 0) == X.get(x, 0), ('trail X', x)
                assert Y.get(p + x, 0) == Y.get(x, 0), ('trail Y', x)
    if distinct:
        # the pin-1 window of each reading of the mate `rotate F`, at distinct end primes:
        # the leading block `[0, B]` is the cap with one column replaced by column zero
        # (`tts_distinct_lead_words`) and the trailing block `[cf, w]` is the cap's
        # (`tts_distinct_trail_flags`)
        for X, Y in ((Xf, Yf), (Xt, Yt)):
            for x in range(B + 1):
                assert (X.get(p + x, 0) == 1) == (1 <= x and X.get(x, 0) == 1), ('lead X', x)
            assert Y.get(p, 0) == 1
            tprimes = [u for u in range(1, B + 1) if Y.get(u, 0) == 1 and all(
                (Y.get(p + x, 0) == 1) == (Y.get(x, 0) == 1 and x != u) for x in range(1, B + 1))]
            assert tprimes, 'lead Y: no replaced column'
            for x in range(cf, w + 1):
                assert X.get(p + x, 0) == X.get(x, 0), ('distinct trail X', x)
                assert Y.get(p + x, 0) == Y.get(x, 0), ('distinct trail Y', x)
    return dict(p=p, w=w, M=M, phases=(s, t), B=B, cf=cf, ct=ct, end_primes=(qf, qt),
                zero_board=(sorted(prow), sorted(pcol)))


# smallest literal entrances found by exhaustive search over the words of E
# (distinct: span(E) = 11, p = 6, w = 5;  same: 9 cells, p = 4, w = 3)
E_DISTINCT = [(0, 4), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2),
              (5, 1), (5, 2), (6, 0), (6, 1)]
E_SAME = [(0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)]

if __name__ == '__main__':
    for M in (3, 4):
        r = check(E_DISTINCT, 6, 5, M, 3, 2, 2, True)
        print('distinct end primes', r)
    r = check(E_SAME, 4, 3, 3, 2, 1, 1, False)
    print('same end prime', r)
    print('PASS')
