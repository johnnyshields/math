"""Literal all-east mixed (c) charts with a connected spanning zero board, and the flag-level data of
their pin-level statement.

A chart of the spanning shape is a legal case-(c) mark `(E, W, v)` of period `p` and width `w >= 2`
with contacts `0 < t < s < w`, and a ribbon outer `D` of `M = 2, 3` cells with no live interior step,
so that every window of the composite `F = D o E` at a pin is the zero board
`Z = (X', Y) = (insert t (betaX(W) - s), betaY(W))`, and `Z` has positive height `#(Y <= k) - #(X' <= k)`
on `0 <= k < w` (no square cut: the first caps have no reader starts).  The contacts are read from the
two windows of the outers with and without a live step.  Taking the source as its own mate
(`H = F`), the script asserts, for every such chart and every pin `0 < j < M`:

 (a) the window words of the forward reading at the pin are those of `Z`, and those of the half-turn
     are those of its reflection `(reflect Y, reflect X')`: the word clause of `MixedLivePinCaps` with
     a connected diagram of the flags of `Z`;
 (b) the cap shape clause relative to the heads: one reading `tau` has `cols = Y_tau - {0}` and
     `rows = X_tau - {a}` for some `a` in `X_tau`, the other has `rows = X_(!tau)` and
     `cols = (Y_(!tau) - {0}) + {u}` with `u` not in `Y_(!tau)`;
 (c) the area: `sum X' - sum Y = |W| - (s - t)`, the area of the zero board.

The script prints the smallest chart found.  There are few such charts at small sizes (the spanning
zero board is rare); it asserts that at least one exists.  It does not test that the composite is a
source-minimal chart in the Lean sense and reads no Lean data.  Paper sections: `rs:mixed-zero-ends`.
"""
from itertools import product

from check_slot_residual_cut import shapes, marks, compose, norm, span, words, skew
from check_all_east_chain import rotate


def ribbon(steps):
    cells = [(0, 0)]
    for s in steps:
        i, j = cells[-1]
        cells.append((i, j + 1) if s == "E" else (i - 1, j))
    return frozenset(cells)


def bits(D):
    _, X, _ = words(D)
    return {k: X[k] for k in X}


def main(max_cells=12):
    seen = set()
    count = 0
    best = None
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
                if mk.case != "c" or mk.w < 2 or not mk.W:
                    continue
                p, w = mk.p, mk.w
                for M in (2, 3):
                    dead = [ribbon(st) for st in product("EN", repeat=M - 1)
                            if all(bits(ribbon(st))[k] == 0 for k in range(1, M))]
                    live = [ribbon(st) for st in product("EN", repeat=M - 1)
                            if all(bits(ribbon(st))[k] == 1 for k in range(1, M))]
                    if not dead or not live:
                        continue
                    try:
                        F0 = compose(dead[0], mk)
                        F1 = compose(live[0], mk)
                    except AssertionError:
                        continue
                    if span(F0) != M * p + w or span(F1) != M * p + w:
                        continue
                    n0, X0, Y0 = words(F0)
                    n1, X1, Y1 = words(F1)
                    diffs = sorted(k for k in range(w + 1) if X1.get(p + k) != X0.get(p + k))
                    if len(diffs) != 2:
                        continue
                    t, s = diffs
                    Xz = {k for k in range(w + 1) if X0.get(p + k) == 1}
                    Yz = {k for k in range(w + 1) if Y0.get(p + k) == 1}
                    h = lambda k: sum(1 for y in Yz if y <= k) - sum(1 for x in Xz if x <= k)
                    if not (t > 0 and all(h(k) > 0 for k in range(w))):
                        continue
                    refl = lambda S: {w - x for x in S}
                    # (a) windows at every pin
                    nR, XR, YR = words(rotate(F0))
                    for j in range(1, M):
                        for k in range(w + 1):
                            assert (X0.get(j * p + k) == 1) == (k in Xz) and \
                                (Y0.get(j * p + k) == 1) == (k in Yz), ("a", E, mk, j, k)
                            assert (XR.get(j * p + k) == 1) == (k in refl(Yz)) and \
                                (YR.get(j * p + k) == 1) == (k in refl(Xz)), ("a'", E, mk, j, k)
                    # (b) the cap shape relative to the heads
                    heads = [(Xz, Yz), (refl(Yz), refl(Xz))]
                    caps = []
                    for (nn, X, Y) in ((n0, X0, Y0), (nR, XR, YR)):
                        caps.append(({k for k in range(1, w + 1) if X.get(k) == 1},
                                     {k for k in range(1, w + 1) if Y.get(k) == 1}))
                    ok = False
                    for tau in (0, 1):
                        o = 1 - tau
                        Xt, Yt = heads[tau]
                        Xo, Yo = heads[o]
                        c1 = caps[tau][1] == Yt - {0} and any(
                            a in Xt and caps[tau][0] == Xt - {a} for a in Xt)
                        c2 = caps[o][0] == Xo and any(
                            u not in Yo and caps[o][1] == (Yo - {0}) | {u} for u in range(w + 1))
                        ok = ok or (c1 and c2)
                    assert ok, ("b", E, mk, M)
                    # (c) the area of the zero board
                    assert sum(Xz) - sum(Yz) == len(mk.W) - (s - t), ("c", E, mk, M)
                    count += 1
                    size = len(E) + M
                    if best is None or size < best[0]:
                        best = (size, sorted(E), p, w, M, t, s)
    assert count > 0, "no spanning instance"
    print(f"{count} spanning charts; smallest (cells, E, p, w, M, t, s) = {best}")
    print("PASS")


if __name__ == "__main__":
    main()
