"""The middle band at the cap against the first pin, on literal and synthetic equal-start entrances.

Paper section: `rs:equal-end-middle`, "The original middle-window response, including both true
extremes": the actual middle board is the same at every grid of `0 <= j <= M`, the cap `j = 0`
included.  The Lean statement is `TtsSplitZeroMarkEqualWide`
(`Exit/TwoTailSplitEqMarkedWide.lean`); `Exit/TwoTailSplitMiddleCap.lean` reduces it to the pair of
middle windows (cap, first pin) and three premises, `TtsMiddleCapSource`, `TtsMiddleCapShape` and
`TtsMiddleCapExcluded`.

An equal-start entrance is a legal mark `(E, W, v)` of case `a`, period `p`, width `w`, whose
first-pin zero board is split with end spans `B` (`2 B < w`), reader starts `cf = ct = w - B`, and
the cut counts of `TtsSplitCuts`; the middle block is `J = [B + 1, w - B - 1]`.  The composite `F`
of the mark with a row of `M` cells and its half-turn have the whole normalized inverses `Q_F`,
`Q_{rot F}` (exact rational arithmetic).  For the mate `H = F` and the mate `H = rotate F` (the two
members of the Schur class that are known to exist) the script asserts, in both readings:

 * `middle`: the window at the cap and the window at the first pin agree on the upper triangle of
   the middle square `{B < x <= y < c}`, `c = w - B` (the wide mark at `j = 0`, `k = 1`; for the
   mate `F` this is `TtsMiddleCapSource`);
 * `outer`: for the literal census they agree on the whole outer triangle `{B < x <= y <= w}`;
 * `source`: the whole square `J x J` of the source window at every pin `1 <= s <= M - 1` is the
   one at the cap, lower triangle included (`TtsMiddleCapSource`);
 * `strides`: the first-row difference of the windows (forward minus turned) is the same at every
   pin `1 <= s <= M - 1`, and vanishes above `B` (`TtsMiddleCapShape`); its greatest nonzero index
   `b` is recorded, and the entrance is counted as one where the exclusion premise has content
   when `b < |J|`;

Two censuses.  `literal`: every connected skew shape `E` of span 11 (all words), `p = 6`, `w = 5`:
the 14 entrances of `check_same_prime_branches.py` (`B = 1`, `|J| = 2` at five same-prime entrances;
`B = 2`, `J` empty, at the other nine).  `synthetic`: the words of `F` itself for random periodic
letters (`check_slot_residual_cut.pattern`, which reproduces `words(compose(row(M), mk))` exactly on
the literal marks), filtered to the entrance conditions, for `(p, w)` up to `(11, 9)`; they reach
`B` up to 4 and `|J|` up to 6, and entrances where `0 < b < |J|`.  The synthetic words are required
to be those of connected skew shapes (`F` and its half-turn) but not to come from a legal mark.

The mate is `F` or `rotate F`, so the changing-mate case is not tested: no changing mate is known.
The middle claim is therefore a statement about the source windows here, and the exclusion premise
is exercised (its hypotheses hold at some entrances) without its conclusion being tested against a
change.  No Lean data is read.
"""
import itertools
import random
import sys
from collections import Counter
from fractions import Fraction

from check_slot_residual_cut import marks_at, compose, norm, span, row, skew, pattern
from check_all_east_chain import rotate, win, phase_bound, mat_inv, mul
from check_two_tail_all_east_source import whole
from check_equal_start_entrance import cap, reader_start, last_prime
from check_same_prime_branches import build


def entrance(mk, M):
    """(cf, B, distinct, caps) of a literal equal-start entrance of the mark, else None."""
    s, t = phase_bound(mk)
    p, w = mk.p, mk.w
    if not (s < w and t > 0):
        return None
    F = compose(row(M), mk)
    if span(F) != M * p + w:
        return None
    G = rotate(F)
    Xf, Yf, Rf, Cf = cap(F, w)
    Xt, Yt, Rt, Ct = cap(G, w)
    cf, ct = reader_start(Rf, Cf, w), reader_start(Rt, Ct, w)
    if cf is None or ct is None or cf != ct:
        return None
    prow = [c for c in range(w + 1) if Xf.get(p + c, 0) == 1]
    pcol = [c for c in range(w + 1) if Yf.get(p + c, 0) == 1]
    height = [sum(1 for c in pcol if c <= k) - sum(1 for r in prow if r <= k) for k in range(w + 1)]
    if not any(height[k] == 0 for k in range(w)):
        return None
    cnt = lambda X, a, lim: sum(1 for x in range(w + 1) if x < lim and X.get(a + x, 0) == 1)
    if not (cnt(Xf, p, w + 1 - ct) == cnt(Yf, p, w + 1 - ct)
            and cnt(Xt, p, w + 1 - cf) == cnt(Yt, p, w + 1 - cf)):
        return None
    if not (t < cf and w - s < ct):
        return None
    if not 2 * (w - cf) < w:
        return None
    return cf, w - cf, last_prime(Rf, Cf, cf) != last_prime(Rt, Ct, ct)


def tri(Wm, lo, hi):
    """Upper triangle `lo <= x <= y <= hi` of a window, as a dict."""
    return {(x, y): Wm[x][y] for x in range(lo, hi + 1) for y in range(x, hi + 1)}


def analyse(mk, M, seed=0):
    p, w = mk.p, mk.w
    F = compose(row(M), mk)
    G = rotate(F)
    n = span(F)
    random.seed(seed)
    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
    Qf = whole(F, rawv)[3]
    Qt = whole(G, rawv)[3]
    cf, B, distinct = entrance(mk, M)[:3]
    c = w - B
    out = dict(B=B, J=w - 2 * B - 1, distinct=distinct, cf=cf)
    # the two mates: H = F (readings Qf, Qt) and H = rotate F (readings Qt, Qf)
    # the full square J x J of the source windows (`TtsMiddleCapSource`), both readings and pins
    for sig, Q in (('false', Qf), ('true', Qt)):
        for s_ in range(1, M):
            for x in range(B + 1, c):
                for y in range(B + 1, c):
                    assert Q[x][y] == Q[s_ * p + x][s_ * p + y], ('source J x J', sig, s_, x, y)
    for name, (Rf, Rt) in (('H=F', (Qf, Qt)), ('H=rotF', (Qt, Qf))):
        for sig, Q in (('false', Rf), ('true', Rt)):
            b0, b1 = win(Q, 0, w), win(Q, p, w)
            for x in range(B + 1, w + 1):
                for y in range(x, w + 1):
                    if y < c:
                        assert b0[x][y] == b1[x][y], ('middle', name, sig, x, y)
                    assert b0[x][y] == b1[x][y], ('outer', name, sig, x, y)
        # strides: first row of the difference of the windows, forward minus turned
        c1 = [win(Rf, p, w)[0][q] - win(Rt, p, w)[0][q] for q in range(w + 1)]
        for s_ in range(1, M):
            cs = [win(Rf, s_ * p, w)[0][q] - win(Rt, s_ * p, w)[0][q] for q in range(w + 1)]
            assert cs == c1, ('stride', name, s_)
        assert all(c1[q] == 0 for q in range(B + 1, w + 1)), ('shape', name, c1)
        nz = [q for q in range(w + 1) if c1[q] != 0]
        out['b_' + name] = max(nz) if nz else None
    assert out['b_H=F'] == out['b_H=rotF']
    out['b'] = out['b_H=F']
    out['fires'] = out['b'] is not None and out['b'] < out['J']
    return out


def literal_census(M=3):
    stats = Counter()
    N, P, W = 11, 6, 5
    seen = set()
    for A in itertools.product((0, 1), repeat=N - 1):
        for Bw in itertools.product((0, 1), repeat=N - 1):
            E = build(A, Bw)
            if E is None or not skew(E):
                continue
            E = norm(E)
            if E in seen:
                continue
            seen.add(E)
            try:
                ms = marks_at(E, P)
            except AssertionError:
                continue
            for mk in ms:
                if mk.case != 'a' or not mk.W or mk.w != W or entrance(mk, M) is None:
                    continue
                r = analyse(mk, M)
                stats[('literal', 'B=%d |J|=%d' % (r['B'], r['J']),
                       'distinct' if r['distinct'] else 'same')] += 1
    return stats


def whole_words(n, X, Y, rawv):
    """The whole normalized inverse `G^{-1} W G` of the closed words `X`, `Y` on `1 .. n - 1`."""
    raw = lambda k: Fraction(1) if k == 0 else (rawv[k] if 0 < k <= n else Fraction(0))
    R = [k for k in range(1, n) if X[k] == 1]
    C = [k for k in range(1, n) if Y[k] == 1]
    Wm = [[Fraction(0)] * n for _ in range(n)]
    if R:
        Bi = mat_inv([[raw(r - c) for c in C] for r in R])
        for j, c in enumerate(C):
            for i, r in enumerate(R):
                Wm[c][r] = -Bi[j][i]
    Hm = [[raw(i - j) if i >= j else Fraction(0) for j in range(n)] for i in range(n)]
    g = [Fraction(int(i == 0)) + sum(Wm[i][k] * Hm[k][0] for k in range(n)) for i in range(n)]
    G = [[g[i - j] if i >= j else Fraction(0) for j in range(n)] for i in range(n)]
    return mul(mul(mat_inv(G), Wm), G)


def shape_words(n, X, Y):
    """Whether the words are those of a connected skew shape (every diagonal interval nonempty)."""
    a = b = 0
    for k in range(1, n):
        a += Y[k]
        b += X[k]
        if a < b:
            return False
    return True


def pattern_entrance(p, w, s, t, Ex, Ey, M):
    """(n, X, Y, B, distinct-key) when the periodic pattern is an equal-start entrance, else None."""
    n, X, Y = pattern(p, w, s, t, Ex, Ey, M)
    if not shape_words(n, X, Y):
        return None
    Xt = {k: Y[n - k] for k in range(1, n)}
    Yt = {k: X[n - k] for k in range(1, n)}
    if not shape_words(n, Xt, Yt):
        return None
    Rf = [k for k in range(1, w + 1) if X[k] == 1]
    Cf = [k for k in range(1, w + 1) if Y[k] == 1]
    Rt = [k for k in range(1, w + 1) if Xt[k] == 1]
    Ct = [k for k in range(1, w + 1) if Yt[k] == 1]
    if len(Rf) != len(Cf) or len(Rt) != len(Ct):
        return None
    cf, ct = reader_start(Rf, Cf, w), reader_start(Rt, Ct, w)
    if cf is None or ct is None or cf != ct:
        return None
    prow = [c for c in range(w + 1) if X.get(p + c, 0) == 1]
    pcol = [c for c in range(w + 1) if Y.get(p + c, 0) == 1]
    height = [sum(1 for c in pcol if c <= k) - sum(1 for r in prow if r <= k) for k in range(w + 1)]
    if any(h < 0 for h in height) or height[w] != 0:
        return None
    zeros = [k for k in range(w) if height[k] == 0]
    if not zeros or min(zeros) != w - cf or w - (max(zeros) + 1) != w - cf:
        return None
    B = w - cf
    if not 2 * B < w or B < 1:
        return None
    cnt = lambda Xw_, a, lim: sum(1 for x in range(w + 1) if x < lim and Xw_.get(a + x, 0) == 1)
    Yw_ = Y
    if not (cnt(X, p, w + 1 - ct) == cnt(Yw_, p, w + 1 - ct)
            and cnt(Xt, p, w + 1 - cf) == cnt(Yt, p, w + 1 - cf)):
        return None
    if not (t < cf and w - s < ct):
        return None
    return n, X, Y, Xt, Yt, B, cf


def analyse_words(p, w, s, t, Ex, Ey, M, seed=0):
    ent = pattern_entrance(p, w, s, t, Ex, Ey, M)
    n, X, Y, Xt, Yt, B, cf = ent
    c = w - B
    random.seed(seed)
    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
    Qf = whole_words(n, X, Y, rawv)
    Qt = whole_words(n, Xt, Yt, rawv)
    flags = lambda Xw_, Yw_, a: ([Xw_.get(a + x, 0) for x in range(w + 1)],
                                 [Yw_.get(a + x, 0) for x in range(w + 1)])
    # the middle flags of the source agree at the cap and at the first pin
    for Xw_, Yw_ in ((X, Y), (Xt, Yt)):
        f0, f1 = flags(Xw_, Yw_, 0), flags(Xw_, Yw_, p)
        for x in range(B + 1, c):
            assert f0[0][x] == f1[0][x] and f0[1][x] == f1[1][x], 'flags'
    for sig, Q in (('false', Qf), ('true', Qt)):
        for x in range(B + 1, c):
            for y in range(B + 1, c):
                assert Q[x][y] == Q[p + x][p + y], ('source J x J', sig, x, y)
    c1 = [win(Qf, p, w)[0][q] - win(Qt, p, w)[0][q] for q in range(w + 1)]
    for s_ in range(1, M):
        cs = [win(Qf, s_ * p, w)[0][q] - win(Qt, s_ * p, w)[0][q] for q in range(w + 1)]
        assert cs == c1, 'stride'
    nz = [q for q in range(w + 1) if c1[q] != 0]
    assert all(c1[q] == 0 for q in range(B + 1, w + 1)), ('shape', c1)
    b = max(nz) if nz else None
    return dict(B=B, J=w - 2 * B - 1, b=b, cf=cf, fires=b is not None and b < w - 2 * B - 1)


def synthetic(p, w, M, trials, seed):
    """Random periodic word patterns of period `p` and width `w`, filtered to equal-start entrances."""
    rnd = random.Random(seed)
    stats = Counter()
    examples = {}
    synthetic.bjf = Counter()
    for _ in range(trials):
        s = rnd.randint(0, w - 1)
        t = rnd.randint(1, w)
        Ex = {q: rnd.randint(0, 1) for q in range(1, p + w)}
        Ey = {q: rnd.randint(0, 1) for q in range(1, p + w)}
        for r in range(1, w):
            Ex[p + r], Ey[p + r] = Ex[r], Ey[r]
        if pattern_entrance(p, w, s, t, Ex, Ey, M) is None:
            continue
        key = None
        r = analyse_words(p, w, s, t, Ex, Ey, M)
        key = ('p=%d w=%d' % (p, w), 'B=%d |J|=%d' % (r['B'], r['J']),
               'b=%s' % r['b'], 'exclusion premise fires' if r['fires'] else '-')
        stats[key] += 1
        synthetic.bjf[(r['B'], r['J'], r['fires'])] += 1
        examples.setdefault(key, (s, t, Ex, Ey))
    return stats, examples


def wide_census(Ms=(3, 4)):
    """The 63 literal entrances of `check_equal_start_entrance_wide.py` (`B = 2`, `|J| = 1` and `2`)."""
    from check_equal_start_entrance_wide import ENTRANCES_W6, ENTRANCES_W7
    stats = Counter()
    for cells, v, p, w, cf in ENTRANCES_W6 + ENTRANCES_W7:
        E = norm(frozenset(cells))
        ms = [m for m in marks_at(E, p) if m.case == 'a' and m.v == v and m.w == w and m.W]
        assert len(ms) == 1, (cells, v)
        mk = ms[0]
        for M in Ms:
            r = analyse(mk, M)
            assert r['B'] == w - cf == 2 and r['cf'] == cf
            stats[(M, 'w=%d' % w, 'B=%d |J|=%d' % (r['B'], r['J']),
                   'distinct' if r['distinct'] else 'same', 'b=%s' % r['b'],
                   'exclusion premise fires' if r['fires'] else '-')] += 1
    return stats


SYNTHETIC = ((7, 6, 3, 200000, 1), (8, 7, 3, 300000, 2), (9, 8, 3, 300000, 4),
             (10, 8, 4, 300000, 5), (11, 9, 3, 400000, 6))


def run_synthetic(cfgs):
    total = Counter()
    for p, w, M, trials, seed in cfgs:
        st, _ = synthetic(p, w, M, trials, seed)
        for k, v in sorted(st.items()):
            print(v, k)
        total.update(synthetic.bjf)
    return total


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if mode in ('literal', 'all'):
        st = literal_census()
        for k, v in sorted(st.items()):
            print(v, k)
        assert sum(st.values()) == 14
        assert st[('literal', 'B=1 |J|=2', 'same')] == 5
        assert st[('literal', 'B=2 |J|=0', 'same')] + st[('literal', 'B=2 |J|=0', 'distinct')] == 9
        print('PASS literal')
    if mode in ('wide', 'all'):
        st = wide_census()
        for k, v in sorted(st.items()):
            print(v, k)
        assert sum(v for k, v in st.items() if k[0] == 3) == 63
        assert sum(v for k, v in st.items() if k[0] == 3 and k[1] == 'w=6') == 18
        fires = sum(v for k, v in st.items() if k[5] != '-')
        assert fires > 0
        print('PASS wide: 63 entrances, M = 3 and 4;', fires, 'with the exclusion premise of content')
    if mode in ('synthetic', 'all'):
        total = run_synthetic(SYNTHETIC)
        # entrances with B >= 2 and |J| >= 2, and entrances where the exclusion premise has content
        wide = sum(v for (B, J, _), v in total.items() if B >= 2 and J >= 2)
        fires = sum(v for (_, _, f), v in total.items() if f)
        assert wide > 0 and fires > 0, (wide, fires)
        print('PASS synthetic', sum(total.values()), 'entrances;', wide, 'with B >= 2 and |J| >= 2;',
              fires, 'where the exclusion premise has content')
    if mode == 'syn':
        p, w, M, trials, seed = (int(a) for a in sys.argv[2:7])
        for k, v in sorted(synthetic(p, w, M, trials, seed)[0].items()):
            print(v, k)
