"""Literal all-live mixed (c) charts and the flag-level conclusion of the live pin data.

A chart of the all-live shape is a legal case-(c) mark `(E, W, v)` of period `p` and width `w >= 2`
and a ribbon outer `D` of `M = 2, 3, 4` cells (steps east or north, no interior) every interior
position `0 < k < M` of which is a row flag of `D`, so that every pin is live in the sense of
`ordinarySourceLiveBit`; the composite `F = D o E` has span `M p + w`.  Taking the source as its own
mate (`H = F`, which satisfies the connectedness, equal Schur function and equal span hypotheses of
`MixedAllLivePinData`), the script asserts, for every such chart and every pin `0 < j < M`:

 (a) the window words of the two readings of `F` at the pin are those of the mark `W` (forward) and
     of its half-turn (turned): the word clause of `MixedLivePinCaps` with `U' = (W, rot W)`;
 (b) the cap shape clause: with `X_s = betaX(U'_s)` (rows, containing `w`) and
     `Y_s = betaY(U'_s) - {0}` (columns), the caps `(rows, cols)` of the two readings, the proper
     flags of the reading in `[1, w]`, have one reading `tau` with `cols = Y_tau` and
     `rows = X_tau - {a}` for some `a in X_tau`, and the other with `rows = X_(!tau)` and
     `cols = Y_(!tau) + {u}` for some `u` not in `Y_(!tau)`.

The script prints the smallest chart found, by total cell count.  It does not test that the composite
is a source-minimal chart in the Lean sense, and it reads no Lean data.  Paper sections:
`rs:two-mixed-tails`, `subsec:two-mixed-tails-e50`.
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


def flags(S):
    n, X, Y = words(S)
    bx = {k for k in range(1, n) if X[k] == 1} | {n}
    by = {0} | {k for k in range(1, n) if Y[k] == 1}
    return n, X, Y, bx, by


def main(max_cells=8):
    seen = set()
    count = 0
    counts = {}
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
                for M in (2, 3, 4):
                    for steps in product("EN", repeat=M - 1):
                        Dd = ribbon(steps)
                        _, Xd, _ = words(Dd)
                        if any(Xd[k] != 1 for k in range(1, M)):
                            continue
                        try:
                            F = compose(Dd, mk)
                        except AssertionError:
                            continue
                        if span(F) != M * p + w:
                            continue
                        W, Wr = norm(mk.W), rotate(mk.W)
                        nU, XU, YU, bxU, byU = zip(*[flags(S) for S in (W, Wr)])
                        assert nU[0] == nU[1] == w
                        fw = [flags(F), flags(rotate(F))]
                        for j in range(1, M):
                            for sg in (0, 1):
                                n, X, Y = fw[sg][0], fw[sg][1], fw[sg][2]
                                for k in range(w + 1):
                                    pos = j * p + k
                                    xw = X[pos] if 0 < pos < n else 0
                                    yw = Y[pos] if 0 < pos < n else 0
                                    assert xw == (1 if k in bxU[sg] else 0), ("a", E, mk, j, sg, k)
                                    assert yw == (1 if k in byU[sg] else 0), ("a", E, mk, j, sg, k)
                        caps = []
                        for sg in (0, 1):
                            n, X, Y = fw[sg][0], fw[sg][1], fw[sg][2]
                            rows = {k for k in range(1, w + 1) if k < n and X[k] == 1}
                            cols = {k for k in range(1, w + 1) if k < n and Y[k] == 1}
                            caps.append((rows, cols))
                        ok = False
                        for tau in (0, 1):
                            o = 1 - tau
                            Yt = byU[tau] - {0}
                            Yo = byU[o] - {0}
                            c1 = caps[tau][1] == Yt and any(
                                a in bxU[tau] and caps[tau][0] == bxU[tau] - {a} for a in bxU[tau])
                            c2 = caps[o][0] == bxU[o] and any(
                                u not in Yo and caps[o][1] == Yo | {u} for u in range(w + 1))
                            ok = ok or (c1 and c2)
                        assert ok, ("b", E, mk, M, steps)
                        count += 1
                        counts[M] = counts.get(M, 0) + 1
                        size = len(E) + M
                        if best is None or size < best[0]:
                            best = (size, sorted(E), p, w, M, steps)
    assert count > 0, "no instance"
    assert counts.get(2, 0) > 0, "no M = 2 instance"
    print(f"{count} all-live charts ({counts}); smallest (cells, E, p, w, M, steps) = {best}")
    print("PASS")


if __name__ == "__main__":
    main()
