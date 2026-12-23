"""Defect of an actual gap window against the native reference window, on real packed charts.

Statement tested: in the run of `rs:regular-end-seed` the unknown node block is the window block of
the negative inverse of a numerator board (the parent, or a cap or link numerator of a selected
occurrence) at a gap band, and the reference block is the window block of the native row probe at
its first gap band.  When the window has a square cut before and after it, the block is the
inverse of the sub-board of the window's own flags, so it depends only on the flag labels inside
the window; equal labels give equal blocks, exactly, with no residual strictly below the diagonal.
The run concludes equality of the labels (the diagonal and upper triangle of the defect vanish give
equal flag sets), so on real data the defect of a cut-bounded node is identically zero, not only
zero on and above the diagonal.

This script builds the composition `D o E` of the packed outer `D` (rows 2, 4, 3, gaps 1, 2) with
two legal singleton marks of period 3 (width 1, window size 1) and period 4 (width 1, window size
2); takes the parent profile and the top and bottom cap boards of every interior component (the
block `s..e` of first and last genuine flag, `CapHyps` / `BotCapHyps`); computes the window block of
every gap band that has both square cuts in the board, over exact rational letters; and compares
it with the reference block.  It asserts that every such window has defect exactly zero when its
labels equal the reference labels, and that the instrument sees a nonzero defect when they do not
(windows at a position of the reference board with different labels).

A band of a top cap that has the native labels but lacks one of its cuts (the band after the gap, on
the side of the selected prime) has a block that is not the native one, so the forward block at
the right seed band is not native: the node equation of the run at the left seed, which forces it
(`GapRunStep.right_block_eq` in lean/), cannot hold there.

The paired identity of the run, `L_j + R_{rho(j)}^* = L_0 + R_0`, is also evaluated with the two
numerators of the gap, the top cap of B for the forward reading and the bottom cap of A for the
other: it holds at the left seed and at the gap band (both blocks native and cut-bounded) and fails
at the band after the gap, where both blocks lack a cut.  The same-band pairing fails at the left
seed as well.

Scope: exact arithmetic over random rational letters (the residue at a prime of top above every
index used, so the residue field is the field of the letters); the gauge is the identity.  Bands
without both cuts have no block and are listed, not compared.

Paper section: E.11, `rs:regular-end-seed` (the run along the gaps); `rs:native-pockets`.
"""
import random
import sys

import sympy as sp

import _composition_helpers as G


def flags(S):
    rows = sorted({i for i, _ in S})
    ends = [(min(j for k, j in S if k == i), max(j for k, j in S if k == i)) for i in rows]
    X = [hi + 1 - i for i, (_, hi) in zip(rows, ends)]
    Y = [lo - i for i, (lo, _) in zip(rows, ends)]
    base = min(Y)
    return sorted([x - base for x in X], reverse=True), sorted([y - base for y in Y], reverse=True)


def square_cut(xi, ze, pos):
    return all((xi[i + 1] < pos) == (ze[i] < pos) for i in range(len(xi) - 1))


def block(xi, ze, h, a, d):
    """Window block of the negative embedded inverse of the board (xi, ze) at start a, size d."""
    n = len(xi) - 1
    R = sp.Matrix(n, n, lambda i, j: h[xi[i + 1] - ze[j]] if xi[i + 1] >= ze[j] else 0)
    B = R.inv()
    pos_r = {xi[i + 1]: i for i in range(n)}
    pos_c = {ze[j]: j for j in range(n)}
    M = sp.zeros(d, d)
    for x in range(d):
        for y in range(d):
            c, r = a + x, a + y
            if c in pos_c and r in pos_r:
                M[x, y] = -B[pos_c[c], pos_r[r]]
    return M


def labels(xi, ze, a, d):
    return (tuple(sorted(x - a for x in xi[1:] if a <= x < a + d)),
            tuple(sorted(z - a for z in ze[:-1] if a <= z < a + d)))


def top_cap(xi, ze, f, l):
    rows = [xi[i if i <= f else i + 1] for i in range(l + 1)]
    cols = [ze[i] for i in range(l + 1)]
    z = cols[-1]
    return [r - z for r in rows], [c - z for c in cols], z


def bot_cap(xi, ze, f, l):
    m = len(xi) - 1
    n = m - f - 1
    rows = [xi[f + 1 + i] for i in range(n + 1)]
    cols = [ze[f + i if f + i < l else f + i + 1] for i in range(n + 1)]
    return rows, cols, 0


def cap_hyps(xi, ze, f, l):
    m = len(xi) - 1
    ok = f <= l < m
    ok = ok and all(ze[j] < xi[j + 1] for j in range(f + 1, l + 1))
    ok = ok and all(ze[j] <= xi[j + 2] for j in range(f, l) if j + 2 <= m)
    return ok


def bot_hyps(xi, ze, f, l):
    m = len(xi) - 1
    ok = f <= l < m
    ok = ok and all(ze[j] < xi[j + 1] for j in range(f, l))
    ok = ok and all(ze[j] <= xi[j + 2] for j in range(f, l) if j + 2 <= m)
    return ok


def occurrences(xi, ze):
    m = len(xi) - 1
    genuine = [j for j in range(m) if ze[j] < xi[j + 1]]
    runs, cur = [], []
    for j in genuine:
        if cur and j == cur[-1] + 1:
            cur.append(j)
        else:
            if cur:
                runs.append(cur)
            cur = [j]
    if cur:
        runs.append(cur)
    return [(r[0], r[-1]) for r in runs]


def measure(name, E, M_periods, rng):
    mark = G.singleton_mark(E)
    assert G.legal(mark)
    p, w = mark.period, mark.width
    d = p - w - 1
    D = G.from_profile([2, 4, 3], [1, 2])
    H = G.compose(D, mark)
    xi, ze = flags(H)
    N = xi[0]
    h = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(N + 2)]
    probe = G.compose(G.from_profile([M_periods], []), mark)
    xr, zr = flags(probe)
    assert square_cut(xr, zr, w + 1) and square_cut(xr, zr, w + 1 + d)
    ref = block(xr, zr, h, w + 1, d)
    ref_labels = labels(xr, zr, w + 1, d)
    boards = [('parent', xi, ze, 0)]
    for f, l in occurrences(xi, ze):
        if cap_hyps(xi, ze, f, l):
            r, c, z = top_cap(xi, ze, f, l)
            boards.append((f'top cap ({f},{l})', r, c, z))
        if bot_hyps(xi, ze, f, l):
            r, c, z = bot_cap(xi, ze, f, l)
            boards.append((f'bottom cap ({f},{l})', r, c, 0))
    M = G.span(D)
    compared = zero = skipped = 0
    cutless_native_labels = cutless_differs = 0
    worst = sp.Integer(0)
    for bname, r, c, shift in boards:
        for j in range(1, M - 1):
            a = j * p + w + 1 - shift
            if a < 0 or a + d > r[0]:
                continue
            if not (square_cut(r, c, a) and square_cut(r, c, a + d)):
                skipped += 1
                if labels(r, c, a, d) == ref_labels and bname.startswith('top cap'):
                    cutless_native_labels += 1
                    if block(r, c, h, a, d) != ref:
                        cutless_differs += 1
                continue
            lab = labels(r, c, a, d)
            B = block(r, c, h, a, d)
            diff = B - ref
            size = max([abs(x) for x in diff] + [sp.Integer(0)])
            if lab == ref_labels:
                compared += 1
                assert size == 0, (name, bname, j, diff)
                zero += 1
            else:
                assert size != 0, (name, bname, j, 'different labels, zero defect')
            worst = max(worst, size)
    print(f"{name}: p={p} w={w} window size {d}; boards {len(boards)}; native windows compared "
          f"{compared}, defect exactly 0 in {zero}; bands without both cuts {skipped}")
    print(f"   top-cap bands without both cuts but with the native labels: {cutless_native_labels}; "
          f"their block differs from the native block in {cutless_differs}")
    assert cutless_native_labels > 0 and cutless_differs == cutless_native_labels
    return compared, d


def revconj(M):
    d = M.shape[0]
    return sp.Matrix(d, d, lambda i, j: M[d - 1 - j, d - 1 - i])


def two_board_pairing(name, E, rng):
    """The paired identity `L_j + R_{rho(j)}^* = L_0 + R_0` with the two numerators of the gap.

    Reading 1 is the top cap of the span-7 child B and reading 2 the bottom cap of the other child
    A, both read at the physical bands `j = 2, 3, 4` (the left seed, the gap, and the band after
    it), the identity pairing band `i` of board 1 with band `L - i` (or `i`) of board 2.
    """
    mark = G.singleton_mark(E)
    p, w = mark.period, mark.width
    d = p - w - 1
    H = G.compose(G.from_profile([2, 4, 3], [1, 2]), mark)
    xi, ze = flags(H)
    h = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(xi[0] + 4)]
    probe = G.compose(G.from_profile([3], []), mark)
    xr, zr = flags(probe)
    ref = block(xr, zr, h, w + 1, d)
    occ = occurrences(xi, ze)
    bchild = max(occ, key=lambda o: o[1])
    achild = min(occ, key=lambda o: o[1])
    r1, c1, z1 = top_cap(xi, ze, *bchild)
    r2, c2, _ = bot_cap(xi, ze, *achild)
    L = 2
    ell, rr, cuts1, cuts2 = [], [], [], []
    for i in range(L + 1):
        s = (2 + i) * p + w + 1
        ell.append(block(r1, c1, h, s - z1, d))
        rr.append(block(r2, c2, h, s, d))
        cuts1.append(square_cut(r1, c1, s - z1) and square_cut(r1, c1, s - z1 + d))
        cuts2.append(square_cut(r2, c2, s) and square_cut(r2, c2, s + d))
    assert cuts1 == [True, True, False] and cuts2 == [False, True, True]
    target = ref + revconj(ref)

    def residual(i, partner):
        return max(abs(x) for x in (ell[i] + revconj(rr[partner]) - target))

    mirror = [residual(i, L - i) for i in range(L + 1)]
    same = [residual(i, i) for i in range(L + 1)]
    print(f"{name}: two numerators, board 1 cuts {cuts1}, board 2 cuts {cuts2}")
    print(f"   |L_i + R_(L-i)^* - (L_0 + R_0)| at i = 0, 1, 2: {mirror}")
    print(f"   |L_i + R_i^* - (L_0 + R_0)|     at i = 0, 1, 2: {same}")
    # The pair at the left seed (both blocks native, both cut-bounded) and at the gap hold; the
    # pair at i = L joins two blocks that lack a cut and does not.
    assert mirror[0] == 0 and mirror[1] == 0 and mirror[2] != 0
    assert same[0] != 0 and same[1] == 0 and same[2] != 0


def control(rng):
    """The instrument sees a nonzero defect: windows of the native probe with different labels."""
    E = frozenset([(-1, 1), (-1, 2), (0, 0), (0, 1)])
    mark = G.singleton_mark(E)
    p, w = mark.period, mark.width
    probe = G.compose(G.from_profile([4], []), mark)
    xr, zr = flags(probe)
    h = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(xr[0] + 2)]
    ref = block(xr, zr, h, w + 1, 1)
    other = [a for a in range(1, xr[0]) if square_cut(xr, zr, a) and square_cut(xr, zr, a + 1)
             and labels(xr, zr, a, 1) != labels(xr, zr, w + 1, 1)]
    assert other
    nonzero = sum(1 for a in other if block(xr, zr, h, a, 1) != ref)
    assert nonzero == len(other)
    print(f"control: {nonzero} of {len(other)} windows with different labels have a nonzero defect")


def main():
    rng = random.Random(11)
    c3, d3 = measure('packed outer, period 3 mark', frozenset([(-1, 1), (-1, 2), (0, 0), (0, 1)]),
                     3, rng)
    c4, d4 = measure('packed outer, period 4 mark', G.from_profile([2, 3], [0]), 3, rng)
    assert d3 == 1 and d4 == 2
    assert c3 > 0 and c4 > 0
    two_board_pairing('period 3', frozenset([(-1, 1), (-1, 2), (0, 0), (0, 1)]), rng)
    two_board_pairing('period 4', G.from_profile([2, 3], [0]), rng)
    control(rng)
    print("measured defect of every native cut-bounded window: 0 (strictly lower part included)")
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
