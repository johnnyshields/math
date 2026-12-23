"""The scalar-unit starts of a composed source: words, rotation, private windows, cap-head relation.

For a legal mark `E` of period `p` and width `w`, a ribbon outer `D` of `M >= 2` cells and the
composite `F = D o E` of span `M p + w`, the closed words `X_F`, `Y_F` on `1 .. span - 1` list the
proper row flags `xi_1 > ... > xi_n` and the proper column flags `zeta_0 > ... > zeta_{n-1}`.  A
scalar unit of `F` is an index `i` with `xi_{i+1} = zeta_i`, and its start is `zeta_i`.  The script
computes the unit starts straight from that definition and asserts, on every instance:

1. the word characterization: a position `k` is a unit start exactly when `X(k) = Y(k) = 1` and the
   height `h(k) = 1 + sum_{1 <= j <= k} (Y(j) - X(j))` is one;
2. rotation: the words of the half-turn are `X*(k) = Y(span - k)`, `Y*(k) = X(span - k)`, and the
   unit starts of the half-turn are the reflection `span - u` of those of `F`;
3. the grid facts of the source read off the words: height one at every `j p + w` (`0 <= j < M`)
   and at every `j p - 1` (`0 < j <= M`), and the same words in every private window;
4. the first private windows reflect: the unit starts of `F` in `[w + 1, p)` are the reflection
   about `p + w` of those of the half-turn in `[w + 1, p)`;
5. the cap-head relation, for both readings: the reflection about `p + w` of the unit starts of one
   reading in `[p, p + w]` is the unit starts in `[0, w]` of the other with `0` prepended, or a
   suffix of them (the two head-end statements, `R1` and `R2` at `B = 0`, are asserted too).

Paper sections: `rs:mixed-private` (the scalar units of the private windows, their reflection about
`p + w` and their head relation to the caps) and `rs:coframe-birth` (the units as the isolated
length-one blocks).  Evidence over the searched range only: inner shapes of at most `MAX_E` cells,
all four attachments, ribbon outers of two to four cells.  No Lean data is read.
"""
import sys
from itertools import product
from collections import Counter

from check_slot_residual_cut import shapes, marks, compose, norm, span, words, skew

MAX_E = 9


def ribbon(steps):
    cells = [(0, 0)]
    for s in steps:
        i, j = cells[-1]
        cells.append((i, j + 1) if s == "E" else (i - 1, j))
    return frozenset(cells)


def units_of(n, X, Y):
    xs = sorted((k for k in range(1, n) if X[k] == 1), reverse=True)
    zs = sorted((k for k in range(1, n) if Y[k] == 1), reverse=True)
    assert len(xs) == len(zs), (xs, zs)
    return sorted(zs[i] for i in range(len(xs)) if xs[i] == zs[i])


def heights(n, X, Y):
    h = {0: 1}
    for k in range(1, n):
        h[k] = h[k - 1] + Y[k] - X[k]
    return h


def reflect(E, xs):
    return sorted(E - a for a in xs)


def relation(head, cap):
    return head == [0] + cap or (len(head) <= len(cap) and cap[len(cap) - len(head):] == head)


def main():
    stats = Counter()
    for n_cells in range(2, MAX_E + 1):
        for E in shapes(n_cells):
            E = norm(E)
            if not skew(E):
                continue
            try:
                ms = marks(E)
            except AssertionError:
                continue
            for mk in ms:
                p, w = mk.p, mk.w
                if w < 1 or not mk.W:
                    continue
                for M in (2, 3, 4):
                    for steps in product("EN", repeat=M - 1):
                        D = ribbon(steps)
                        try:
                            F = compose(D, mk)
                        except AssertionError:
                            continue
                        n, X, Y = words(F)
                        if n != M * p + w:
                            continue
                        U = units_of(n, X, Y)
                        h = heights(n, X, Y)
                        # 1. word characterization
                        for k in range(1, n):
                            assert (k in U) == (X[k] == 1 and Y[k] == 1 and h[k] == 1), (k, U)
                            if X[k] == 1 and Y[k] == 1 and h[k] != 1:
                                stats["both flags, not a unit"] += 1
                        # 2. rotation
                        Xr = {k: Y[n - k] for k in range(1, n)}
                        Yr = {k: X[n - k] for k in range(1, n)}
                        Ur = units_of(n, Xr, Yr)
                        assert Ur == reflect(n, U), (U, Ur)
                        # 3. the grid facts of the source
                        assert all(h[j * p + w] == 1 for j in range(M)), "cuts at j p + w"
                        assert all(h[j * p - 1] == 1 for j in range(1, M + 1)), "cuts at j p"
                        for j in range(M):
                            for i in range(p - w - 1):
                                a, b = w + 1 + j * p + i, w + 1 + i
                                assert X[a] == X[b] and Y[a] == Y[b], "private window words"
                        # 4. the first private windows reflect
                        E_ = p + w
                        privP = [a for a in U if w + 1 <= a < p]
                        privM = [a for a in Ur if w + 1 <= a < p]
                        assert privP == reflect(E_, privM), ("priv", U, Ur)
                        # 5. the cap-head relation, and R1, R2 at B = 0
                        Mp = M * p
                        for L in (U, Ur):
                            Ls = set(L)
                            assert all((a + Mp - p) in Ls for a in L if p <= a < p + w), "R1"
                            assert all(all(a2 - p < a - Mp for a2 in L if p <= a2 < p + w + 1)
                                       for a in L if Mp <= a and (a - (Mp - p)) not in Ls), "R2"
                        capM = [a for a in Ur if a < w + 1]
                        capP = [a for a in U if a < w + 1]
                        headM = reflect(E_, [a for a in U if p <= a < p + w + 1])
                        headP = reflect(E_, [a for a in Ur if p <= a < p + w + 1])
                        assert relation(headM, capM) and relation(headP, capP), (U, Ur)
                        kind = ("del" if headM == [0] + capM else "suffix",
                                "del" if headP == [0] + capP else "suffix")
                        stats[kind] += 1
                        stats["units"] += len(U)
    control = stats.pop("both flags, not a unit")
    total = sum(v for k, v in stats.items() if k != "units")
    assert total > 0 and stats["units"] > 0, stats
    assert control > 0, "the height condition is not load-bearing in the searched range"
    print(f"{total} literal sources, {stats['units']} unit starts, {control} positions with both "
          "flags and height above one (not units); outcomes",
          sorted((k, v) for k, v in stats.items() if k != "units"))
    print("PASS")


if __name__ == "__main__":
    main()
