"""The classes of the case-(c) charts outside the covered shape, counted on literal marks.

A case-(c) chart of the mixed exit is a legal mark `(E, W, v)` of period `p` and width `w >= 2` and a ribbon
outer `D` of `M >= 2` cells.  The charts outside `MixedCovered` split by the live interior bits of `D` and by
the phases `(s, t)` of the mark (`Exit/MixedUncoveredAssembly.lean`):

  live            some interior bit of `D` is live: `MixedLiveShape` (`M >= 3`) or `MixedAllLiveShapeTwo`
                  (`M = 2`, the single bit live).  No condition on `(s, t)` or on the zero board.
  T0e             all-east, `M >= 3`, `(t, s) = (0, w)`: `MixedT0eShape`.
  T0e2            all-east, `M = 2`, `(t, s) = (0, w)`: the residual class `MixedT0eTwoShape`.
  T0a             all-east, `t = 0 < s < w`: `MixedT0aC` (`M >= 3` or `M = 2`).
  SP              all-east, `t > 0` and the zero board `((R - {s}) + {t}, C)` has positive prefix height
                  on `0 <= k < w`: `MixedSpanningShape`.
  TOP             all-east, `t > 0`, `s = w`, a cut of the zero board: the residual class
                  `MixedTopContactShape` (the forward cap has no row at `w`, so no reader start).
  TIE             all-east, `0 < t`, `s < w`, a cut, and the reader starts of the two first caps are equal:
                  the residual class `MixedTieShape`.
  covered         all-east, `0 < t`, `s < w`, a cut, and the reader starts are distinct: `MixedCoveredC`.

For every all-east chart the script asserts the facts the classification lemma of the Lean module uses:

 (a) for `t > 0`, `s < w`: both first caps have exactly one reader start (`mixed_c_forward_readerStart`,
     `mixed_c_turned_readerStart`, and uniqueness);
 (b) the prefix heights of the zero board are nonnegative, and when the board is not spanning it has a cut
     (a prefix with equally many rows and columns in `[1, w]`) and both reader starts lie beyond the
     contacts, `t < c_f` and `w - s < c_t` (`mixed_starts_of_cut`);
 (c) for `s = w` the forward cap has no row at `w`, so no reader start; for `t = 0` the turned cap has a row
     and a column at `w`, so no reader start;
 (d) the classes are pairwise disjoint and exhaust the all-east charts.

The counts are over the case-(c) marks with `w >= 2` of at most `MAX` cells (default 12) against the
all-east outer of three grids and of two grids, and over the live outers of two, three and four grids.  The
script prints the number of marks per class and the share of each.  Evidence over the searched range only: it
reads no Lean data and does not test that a composite is a source-minimal chart in the Lean sense.

Paper sections: `rs:two-mixed-tails`, `rs:extreme-mixed-contacts`, `rs:mixed-zero-ends`.
"""
import sys
from collections import Counter
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_slot_residual_cut import shapes, marks, compose, norm, span, words, skew
from check_all_east_chain import phase_bound, rotate


def ribbon(steps):
    cells = [(0, 0)]
    for s in steps:
        i, j = cells[-1]
        cells.append((i, j + 1) if s == "E" else (i - 1, j))
    return frozenset(cells)


def interior_bits(D, M):
    _, X, _ = words(D)
    return [X[k] for k in range(1, M)]


def readers(rows, cols, w):
    """Positions `c` with the data of `BlockCorner.ReaderStart` for a cap with flag positions `rows`, `cols`."""
    def bal(k):
        return sum(1 for x in rows if x >= k) - sum(1 for x in cols if x >= k)
    return [c for c in range(1, w) if c in cols and w in rows and bal(c) == 0
            and all(bal(k) > 0 for k in range(c + 1, w + 1))]


def cap(F, w):
    n, X, Y = words(F)
    return ({x for x in range(1, w + 1) if x < n and X[x] == 1},
            {x for x in range(1, w + 1) if x < n and Y[x] == 1})


def mark_flags(mk):
    w = mk.w
    n, X, Y = words(mk.W)
    return ({k for k in range(1, w) if X[k] == 1} | {w}, {0} | {k for k in range(1, w) if Y[k] == 1})


def zero_heights(mk, s, t):
    """Prefix heights `#(Y <= k) - #(X' <= k)` of the zero board, `0 <= k < w`."""
    w = mk.w
    bx, by = mark_flags(mk)
    assert s in bx and t not in bx, "contacts"
    xz = (bx - {s}) | {t}
    return [sum(1 for y in by if y <= k) - sum(1 for x in xz if x <= k) for k in range(w)]


def classify_all_east(mk, M, F, s, t):
    """The class of an all-east chart, asserting the facts the Lean classification uses."""
    w = mk.w
    assert 0 <= t < s <= w
    if t == 0:
        fr, fc = cap(F, w)
        tr, tc = cap(rotate(F), w)
        assert not readers(tr, tc, w), "t = 0: the turned cap has no reader start"
        if s == w:
            assert w not in fr and not readers(fr, fc, w)
            return "T0e" if M >= 3 else "T0e2"
        assert len(readers(fr, fc, w)) == 1, "t = 0 < s < w: forward reader start"
        return "T0a"
    h = zero_heights(mk, s, t)
    assert all(x >= 0 for x in h), ("zero board heights", h)
    spanning = all(x > 0 for x in h)
    fr, fc = cap(F, w)
    tr, tc = cap(rotate(F), w)
    rf, rt = readers(fr, fc, w), readers(tr, tc, w)
    assert len(rt) == 1, "t > 0: the turned cap has a reader start"
    if s == w:
        assert w not in fr and not rf, "s = w: the forward cap has no row at w"
        return "SP" if spanning else "TOP"
    assert len(rf) == 1, "s < w: the forward cap has a reader start"
    cf, ct = rf[0], rt[0]
    if spanning:
        return "SP"
    assert t < cf and w - s < ct, ("starts beyond the contacts", mk, s, t, cf, ct)
    return "covered" if cf != ct else "TIE"


def main(max_cells=12):
    seen = set()
    per_outer = {}
    live_phases = Counter()
    marks_seen = Counter()
    smallest = {}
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
                s, t = phase_bound(mk)
                marks_seen["marks"] += 1
                for M in (2, 3, 4):
                    for steps in product("EN", repeat=M - 1):
                        D = ribbon(steps)
                        bits = interior_bits(D, M)
                        try:
                            F = compose(D, mk)
                        except AssertionError:
                            continue
                        if span(F) != M * mk.p + mk.w:
                            continue
                        if any(bits):
                            # a live interior bit: the class does not depend on the phases or the zero board
                            phase = ("t=0,s=w" if t == 0 and s == mk.w else "t=0<s<w" if t == 0 else
                                     "t>0,s=w" if s == mk.w else "t>0,s<w")
                            key = ("live", M)
                            label = "L2" if M == 2 else "live"
                            live_phases[(M, phase)] += 1
                        else:
                            key = ("east", M)
                            label = classify_all_east(mk, M, F, s, t)
                        c = per_outer.setdefault(key, Counter())
                        c[label] += 1
                        if label not in smallest or len(E) < smallest[label][0]:
                            smallest[label] = (len(E), sorted(E), mk.p, mk.w, s, t, M, steps)
    return per_outer, marks_seen, smallest, live_phases


def report(per_outer, marks_seen, smallest, live_phases, max_cells):
    print(f"case (c), w >= 2, E <= {max_cells} cells: {marks_seen['marks']} marks")
    for key in sorted(per_outer, key=str):
        c = per_outer[key]
        tot = sum(c.values())
        shares = ", ".join(f"{k} {v} ({100 * v / tot:.1f}%)" for k, v in sorted(c.items()))
        print(f"  outer {key}: {tot} charts: {shares}")
    for (M, phase), n in sorted(live_phases.items()):
        print(f"  live outer, M = {M}, phases {phase}: {n} charts")
    for label, data in sorted(smallest.items()):
        print(f"  smallest {label}: (cells, E, p, w, s, t, M, steps) = {data}")


if __name__ == "__main__":
    mx = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    po, ms, sm, lp = main(mx)
    report(po, ms, sm, lp, mx)
    # the all-east three-grid classes exhaust the all-east marks, and each class named in the module occurs
    east3 = po[("east", 3)]
    assert east3["T0e"] > 0 and east3["T0a"] > 0
    assert east3["TOP"] > 0, "the class t > 0, s = w occurs"
    assert east3["covered"] > 0, "a covered chart occurs"
    assert set(east3) <= {"T0e", "T0a", "SP", "TOP", "TIE", "covered"}
    print("PASS")
