"""The two-tail all-east source: the hypotheses of `tts_allEast_mate_placed`, on literal instances.

For a legal mark `(E, W, v, a)` of period `p` and width `w >= 2` with both tails (phases `(s, t)`,
`s < w`, `0 < t`) and the horizontal row of `M >= 3` cells (every interior coarse step east, in both
readings), the composite `F` is an all-east source of the two-tail sector.  With random rational raw
letters the script builds the own normalized wholes `Q_f` of `F` and `Q_t` of its half-turn, the
windows of width `w + 1` at the interior grids `j = 1, ..., M - 1`, and tests the source side of the
premises of `tts_allEast_mate_placed` (`Exit/TwoTailAllEastBits.lean`):

 (flags)   each window is the normalized inverse `G^{-1} P G` of the embedded negative inverse `P`
           of the board whose flags are the window flags of the whole, with `G` the common creation
           gauge (`tts_band_of_board_flags`);
 (const)   the window is the same at every interior grid, in each reading;
 (span)    the zero board of the window flags is connected and spans `[0, w]` (its weak height has no
           zero below `w`); marks whose zero board splits are excluded and counted;
 (corner)  the top corner `(0, w)` of the window is nonzero and is the same in the two readings, so
           the pair of mate corners sums to twice the source corner (the value
           `-(panelMonic Z)^{-1}` of `tts_source_corner_values` in both readings).

Paper section: `rs:spanning-zero`.  The mate is not tested: no changing mate is known
(`check_all_east_mates.py`).  This shows the premises' source side is met by real instances.  No
Lean data is read.
"""
import random
import sys
from fractions import Fraction
from check_slot_residual_cut import shapes, marks, compose, norm, span, row, skew, words
from check_all_east_chain import rotate, phase_bound, mat_inv, mul, win


def whole(F, rawv):
    n, X, Y = words(F)
    raw = lambda k: Fraction(1) if k == 0 else (rawv[k] if 0 < k <= n else Fraction(0))
    R = [k for k in range(1, n) if X[k] == 1]
    C = [k for k in range(1, n) if Y[k] == 1]
    W = [[Fraction(0)] * n for _ in range(n)]
    if R:
        Bi = mat_inv([[raw(r - c) for c in C] for r in R])
        for j, c in enumerate(C):
            for i, r in enumerate(R):
                W[c][r] = -Bi[j][i]
    H = [[raw(i - j) if i >= j else Fraction(0) for j in range(n)] for i in range(n)]
    g = [Fraction(int(i == 0)) + sum(W[i][k] * H[k][0] for k in range(n)) for i in range(n)]
    G = [[g[i - j] if i >= j else Fraction(0) for j in range(n)] for i in range(n)]
    Q = mul(mul(mat_inv(G), W), G)
    return n, X, Y, Q, G, raw


def board_window(raw, X, Y, a, w, G):
    """`G_w^{-1} P G_w` for the board of the window flags at `a`, `P` its embedded negative inverse."""
    rows = [c for c in range(w + 1) if X.get(a + c, 0) == 1]
    cols = [c for c in range(w + 1) if Y.get(a + c, 0) == 1]
    if len(rows) != len(cols):
        return None
    P = [[Fraction(0)] * (w + 1) for _ in range(w + 1)]
    if rows:
        Bi = mat_inv([[raw(r - c) for c in cols] for r in rows])
        for j, c in enumerate(cols):
            for i, r in enumerate(rows):
                P[c][r] = -Bi[j][i]
    Gw = [r[:w + 1] for r in G[:w + 1]]
    return mul(mul(mat_inv(Gw), P), Gw)


def main(max_cells=9, Ms=(3, 4), seed=7):
    random.seed(seed)
    seen = set()
    stats = {}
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
                if mk.case != 'a' or mk.w < 2 or not mk.W:
                    continue
                sph, tph = phase_bound(mk)
                if not (sph < mk.w and tph > 0):
                    continue
                p, w = mk.p, mk.w
                for M in Ms:
                    F = compose(row(M), mk)
                    n = span(F)
                    if n != M * p + w:
                        continue
                    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
                    try:
                        res = {}
                        for tag, S in (('f', F), ('t', rotate(F))):
                            nn, X, Y, Q, G, raw = whole(S, rawv)
                            res[tag] = (X, Y, Q, G, raw)
                    except StopIteration:
                        continue
                    Xf, Yf = res['f'][0], res['f'][1]
                    brow = [c for c in range(w + 1) if Xf.get(p + c, 0) == 1]
                    bcol = [c for c in range(w + 1) if Yf.get(p + c, 0) == 1]
                    height = [sum(1 for r in brow if r <= k) - sum(1 for c in bcol if c <= k)
                              for k in range(w + 1)]
                    if any(height[k] == 0 for k in range(w)):
                        stats[('split zero board, excluded',)] = stats.get(('split zero board, excluded',), 0) + 1
                        continue
                    flags = const = True
                    corners = {}
                    for tag in ('f', 't'):
                        X, Y, Q, G, raw = res[tag]
                        w1 = win(Q, p, w)
                        for j in range(1, M):
                            wj = win(Q, j * p, w)
                            const = const and (wj == w1)
                            bw = board_window(raw, X, Y, j * p, w, G)
                            flags = flags and (bw is not None) and (bw == wj)
                        corners[tag] = w1[0][w]
                    key = (('p', p), ('w', w), ('s', sph), ('t', tph), ('M', M),
                           ('flags', flags), ('const', const),
                           ('corner', corners['f'] != 0 and corners['f'] == corners['t']))
                    stats[key] = stats.get(key, 0) + 1
    return stats


if __name__ == '__main__':
    st = main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
    total = sum(st.values())
    for k, v in sorted(st.items(), key=lambda kv: -kv[1]):
        print(v, dict(k) if k and isinstance(k[0], tuple) and len(k[0]) == 2 else k)
    assert total, 'no instance'
    real = [k for k in st if k and isinstance(k[0], tuple) and k[0][0] == 'p']
    assert real, 'no spanning instance'
    for k in real:
        d = dict(k)
        assert d['flags'] and d['const'] and d['corner'], d
    print('instances', sum(st[k] for k in real))
    print('PASS')
