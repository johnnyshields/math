"""Which reading carries the literal native data of a mixed (c) source taken as its own mate.

For a legal case-(c) mark and a ribbon outer `D` of `M = 3, 4` cells with a live bit (`bit_k = [k is a
row flag of D]`), the composite `F = D o E` is a chart whose mate `H = F` is admissible.  The
reading `R` of the mate that carries the native data is the one whose first cap keeps its rows
(the reading `R` whose cap has all the rows of its reflected head); for `H = F` this is the
half-turn `rotate F`, because the forward cap of a case-(c) source deletes a row and column zero.

For `R` with windows `(A_j, B_j)` at the pins `j = 1, ..., M - 1` (the X and Y words at `jp + k`,
`0 <= k <= w`), the literal native data would give, whatever the flags `(XU, YU)` and the contacts:

 (N1) every `A_j` is the same set, and the X words of the cap of `R` at `1 <= x <= w` are it;
 (N2) windows of equal type agree and windows of different type differ, where the type of the pin
      `j` is its assigned live bit `live_j`;
 (N3) a live-type window has a smaller coordinate sum than a zero-type window (the zero head is the
      live head with the row `s'` moved down to `t' < s'`, so the reflected Y words of the zero
      head sum to `s' - t' > 0` more).

The script computes `(N1)-(N2)-(N3)` for `R = F` and `R = rotate F` with two assignments of the live
bit to the pin `j`: the source bit `bit_j`, and the bit `bit_{M-j}` of the mirror pin.  It asserts,
on every source with a live bit:

 (a) `R = F` fails for every assignment (the cap of `F` deletes a row);
 (b) `R = rotate F` with the assignment `live_j = bit_{M-j}` holds for every source;
 (c) `R = rotate F` with the assignment `live_j = bit_j` holds exactly when the bits are symmetric
     (`bit_j = bit_{M-j}` for all `j`), so it fails on every source with an asymmetric pair.

So a statement that takes the live set of the carrying reading to be the source bits is false on
every asymmetric source, and the live set of `rotate F` at the pin `j` is the bit at `M - j`.
Evidence over the searched range only.  Paper sections: `rs:two-mixed-tails` (the reflected readings
of one component), `rs:mixed-private`.  No Lean data is read.
"""
from collections import Counter
from itertools import product

from check_all_east_chain import shapes, marks, norm, skew, words, compose, span, rotate


def ribbon(steps):
    cells = [(0, 0)]
    for s in steps:
        i, j = cells[-1]
        cells.append((i, j + 1) if s == "E" else (i - 1, j))
    return frozenset(cells)


def main(max_cells=8):
    cnt = Counter()
    seen = set()
    for n in range(5, max_cells + 1):
        for E in shapes(n):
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
                for M in (3, 4):
                    for steps in product("EN", repeat=M - 1):
                        Dd = ribbon(steps)
                        try:
                            F = compose(Dd, mk)
                        except AssertionError:
                            continue
                        if span(F) != M * p + w:
                            continue
                        _, Xd, _ = words(Dd)
                        bit = {k: Xd[k] for k in range(1, M)}
                        if not any(bit.values()):
                            continue
                        sym = all(bit[k] == bit[M - k] for k in range(1, M))
                        ok = {}
                        for turn, R in ((False, F), (True, rotate(F))):
                            nR, XR, YR = words(R)
                            A = {j: frozenset(k for k in range(w + 1) if XR.get(j * p + k) == 1)
                                 for j in range(1, M)}
                            B = {j: frozenset(k for k in range(w + 1) if YR.get(j * p + k) == 1)
                                 for j in range(1, M)}
                            capX = frozenset(x for x in range(1, w + 1) if XR.get(x) == 1)
                            n1 = (len(set(A.values())) == 1 and
                                  capX == frozenset(x for x in next(iter(A.values())) if x >= 1))
                            for name, lv in (("src", {j: bit[j] for j in range(1, M)}),
                                             ("mirror", {j: bit[M - j] for j in range(1, M)})):
                                n3 = all(sum(B[j]) < sum(B[k]) for j in range(1, M)
                                         for k in range(1, M) if lv[j] and not lv[k])
                                n2 = all((B[j] == B[k]) == (lv[j] == lv[k])
                                         for j in range(1, M) for k in range(1, M))
                                ok[(turn, name)] = n1 and n2 and n3
                        assert not ok[(False, "src")] and not ok[(False, "mirror")]
                        assert ok[(True, "mirror")]
                        assert ok[(True, "src")] == sym
                        cnt[sym] += 1
    assert cnt[True] > 0 and cnt[False] > 0, cnt
    print(f"{cnt[True]} symmetric and {cnt[False]} asymmetric sources")
    print("PASS")


if __name__ == "__main__":
    main()
