"""The extreme all-east mixed (c) class: contacts t = 0, s = w, no live interior step, M >= 3.

For a legal case-(c) mark `(E, W, v)` of period `p` and width `w >= 2` with middle phases `(s, t) = (w, 0)`
(no lower tail and no upper tail on the marked residues) and the horizontal row `D` of `M = 3, 4` cells,
the composite `F = D o E` has span `M p + w`.  The script classifies the case-(c) marks by their phases
and, on every literal instance of the extreme class, asserts:

 (a) the zero board of `F` has equally many rows and columns, and the physical square cut before `w + 1`
     holds for `F` and for its half-turn;
 (b) the first forward cap is the mark's closed flags with the row `s = w` and the column `0` deleted, and
     the first turned cap is the reflection of the column flags in its rows and of the row flags with `t = 0`
     adjoined and the row `w` deleted in its columns, so that the forward cap has no row at `w` and the turned
     cap carries both a row and a column at `w`;
 (c) neither cap has a reader start (a last square component starting at `0 < c < w`, with a column at `c`,
     a row at `w` and positive row-minus-column balance above `c`), while a control class (`t = 0 < s < w`)
     has a forward reader start and no turned one, and the reader-start detector finds one on a literal cap;
 (d) with the source read as its own mate and as its own half-turn: the interior bands at the sites
     `1, ..., M - 1` agree in each reading, the band at site 1 differs from the band at site 0 only in row 0
     (the first-row difference is nonzero in the forward reading), the sum over the two interior strides of the
     first-row connection differences vanishes for every positive offset and equals `-2` at offset zero (`+2`
     for the half-turn), and the average of the first-row connection differences at the strides `1` and `M - 1`
     is `-1` at offset zero and zero at every positive offset up to `w`.

These are the premises `MixedT0eUpper`, `MixedT0eMarked` and `MixedT0ePrivate` of `Exit/MixedT0eShape.lean`
evaluated on the source itself and on its half-turn, the only mates that can be written down for a literal
board: a premise that fails here is false.  Evidence over the searched range only.

Paper sections: `rs:extreme-mixed-contacts` (true caps, the all-east branch, marked interiors, private unit
return).  No Lean data is read.
"""
import random
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_slot_residual_cut import shapes, marks, compose, norm, span, words, skew
from check_all_east_chain import phase_bound, rotate, normalized_whole, win, sub


def row(M):
    return frozenset((0, j) for j in range(M))


def reader(rows, cols, w):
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


def balanced_cut(F, L):
    n, X, Y = words(F)
    return sum(1 for k in range(1, L) if X[k]) == sum(1 for k in range(1, L) if Y[k])


def conn(Q, n, e, q):
    return Q[e][e + q] if e + q < n else Fraction(0)


def main(max_cells=10, seed=5):
    random.seed(seed)
    # the reader-start detector finds a start on a literal cap, and rejects a cap without a row at w
    assert reader({3}, {1}, 3) == [1] and reader({1}, {1}, 3) == [] and reader({2, 3}, {2, 3}, 3) == []
    classes = Counter()
    seen = set()
    inst = skipped = nondiag = row0 = 0
    ctrl = 0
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
                w, p = mk.w, mk.p
                key = ("T0e" if t == 0 and s == w else "T0a" if t == 0 else
                       "tpos_s=w" if s == w else "covered")
                classes[key] += 1
                if t != 0:
                    continue
                for M in ((3, 4) if n_cells <= 8 else (3,)):
                    try:
                        F = compose(row(M), mk)
                    except AssertionError:
                        continue
                    n = span(F)
                    if n != M * p + w:
                        continue
                    bx, by = mark_flags(mk)
                    fr, fc = cap(F, w)
                    tr, tc = cap(rotate(F), w)
                    assert (fr, fc) == (bx - {s}, by - {0}), "forward cap flags"
                    assert (tr, tc) == ({w - y for y in by}, {w - x for x in (bx | {t}) - {w}}), "turned cap flags"
                    assert balanced_cut(F, w + 1) and balanced_cut(rotate(F), w + 1), "square cut before w + 1"
                    nn, X, Y = words(F)
                    R = {k for k in range(1, nn) if X[k]}
                    C = {k for k in range(1, nn) if Y[k]}
                    assert len(R) == len(C)
                    if key == "T0a":
                        assert reader(fr, fc, w) and not reader(tr, tc, w), "control caps"
                        ctrl += 1
                        continue
                    # extreme class
                    assert w not in fr and w in tr and w in tc, "cap units at w"
                    assert not reader(fr, fc, w) and not reader(tr, tc, w), "no reader start"
                    nondiag += R != C
                    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
                    try:
                        _, Qf = normalized_whole(F, rawv)
                        _, Qt = normalized_whole(rotate(F), rawv)
                    except StopIteration:
                        skipped += 1
                        continue
                    for name, (Q0, Q1), sgn in (("F", (Qf, Qt), -1), ("rotF", (Qt, Qf), 1)):
                        for Q in (Q0, Q1):
                            for j in range(1, M):
                                assert win(Q, j * p, w) == win(Q, p, w), (name, "interior bands")
                        d = sub(win(Q0, p, w), win(Q0, 0, w))
                        assert all(d[i][k] == 0 for i in range(1, w + 1) for k in range(i, w + 1)), "upper agreement"
                        if name == "F":
                            row0 += any(x != 0 for x in d[0])

                        def c(e, q):
                            return conn(Q0, n, e, q) - conn(Q1, n, e, q)
                        g = [c(p, q) + c((M - 2) * p, q) for q in range(n)]
                        assert all(x == 0 for x in g[1:]), ("marked gradient above zero", name)
                        assert g[0] == 2 * sgn, ("marked gradient at zero", name, g[0])
                        pg = [(c(p, q) + c((M - 1) * p, q)) / 2 for q in range(w + 1)]
                        assert pg[0] == sgn and all(x == 0 for x in pg[1:]), ("private gradient", name, pg)
                    inst += 1
    assert classes["T0e"] > 0 and inst > 0 and ctrl > 0 and nondiag > 0 and row0 > 0
    assert classes["T0e"] > max(classes["T0a"], classes["tpos_s=w"], classes["covered"])
    tot = sum(classes.values())
    print(f"case (c), w >= 2, E <= {max_cells} cells: {dict(classes)} of {tot}"
          f" (extreme class {classes['T0e'] / tot:.2f})")
    print(f"{inst} extreme-class instances ({nondiag} with rows != cols on the zero board, {row0} with a nonzero "
          f"first-row difference), {ctrl} control instances, {skipped} skipped")
    print("PASS")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 10)
