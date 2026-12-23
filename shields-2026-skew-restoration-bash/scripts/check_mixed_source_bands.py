"""The band decomposition of a mixed (c) source with live and non-live steps, on literal sources.

For a legal case-(c) mark `(E, W, v)` of period `p` and width `w >= 2`, and a ribbon outer `D` of
`M = 3, 4` cells (steps east or north) whose live bits `bit_k = [k is a row flag of D]`, `0 < k < M`,
are symmetric (`bit_k = bit_{M-k}`) and take both values, the composite `F = D o E` has span
`M p + w`.  With random rational raw letters and the own normalized whole inverses `Q_f`, `Q_t` of `F`
and of its half-turn (the helper of `check_all_east_chain.py`), write `Z_k`, `Z'_k` for the windows of
width `w + 1` at the sites `k p` (`k = 1, ..., M - 1`) and `I`, `I'` for those at site `0`.  The script
asserts, on every instance:

 (a) windows of equal live bit agree, in both readings;
 (b) every interior window differs from the first window only in row 0 (the first-row matrices
     `A`, `A'` of the decomposition), in both readings;
 (c) with `U = Z_k - Z_l` for a non-live `k` and a live `l` (forward) and `U' = Z'_k - Z'_l` (turned),
     both are first-row matrices and `U = U'`, so that the interior bands are `Z - eps_k U`,
     `Z' - eps_k U` with the same `U` and no correction `X_k` (`eps_k` the live bit), that is the band
     clauses of `MixedLiveDecomposition` hold for the source with `X = 0`;
 (d) `U` is nonzero (the two classes of window really differ), so `U = U'` is not the vacuous
     identity `0 = 0`.

The check is of the band clauses only: it tests the source read as its own mate, not a changing
mate, and not the exclusion clause of the decomposition (which holds trivially for the source,
whose private windows repeat).  Evidence over the searched range only.

Paper sections: `rs:two-mixed-tails`, `subsec:two-mixed-tails-e50`, `rs:mixed-private` (the
physical first-row scalar difference `d_q = d log(K_-/K_+)` is the same for the two readings, as
their full weak determinants are turns of one another).  No Lean data is read.
"""
import random
import sys
from fractions import Fraction
from itertools import product

from check_slot_residual_cut import shapes, marks, compose, norm, span, words, skew
from check_all_east_chain import normalized_whole, win, sub, rotate


def ribbon(steps):
    cells = [(0, 0)]
    for s in steps:
        i, j = cells[-1]
        cells.append((i, j + 1) if s == "E" else (i - 1, j))
    return frozenset(cells)


def first_row_only(A):
    return all(x == 0 for i, r in enumerate(A) if i for x in r)


def main(max_cells=8, seed=3):
    random.seed(seed)
    seen = set()
    count = 0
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
                for M in (3, 4):
                    for steps in product("EN", repeat=M - 1):
                        Dd = ribbon(steps)
                        try:
                            F = compose(Dd, mk)
                        except AssertionError:
                            continue
                        n = span(F)
                        if n != M * p + w:
                            continue
                        _, Xd, _ = words(Dd)
                        bit = {k: Xd[k] for k in range(1, M)}
                        if len(set(bit.values())) < 2:
                            continue
                        if any(bit[k] != bit[M - k] for k in range(1, M)):
                            continue
                        rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5))
                                for k in range(1, n + 2)}
                        try:
                            _, Qf = normalized_whole(F, rawv)
                            _, Qt = normalized_whole(rotate(F), rawv)
                        except StopIteration:
                            continue
                        Zf = {k: win(Qf, k * p, w) for k in range(1, M)}
                        Zt = {k: win(Qt, k * p, w) for k in range(1, M)}
                        If, It = win(Qf, 0, w), win(Qt, 0, w)
                        for a in bit:
                            for b in bit:
                                if bit[a] == bit[b]:
                                    assert Zf[a] == Zf[b] and Zt[a] == Zt[b]
                        for k in bit:
                            assert first_row_only(sub(Zf[k], If)) and first_row_only(sub(Zt[k], It))
                        live = [k for k in bit if bit[k] == 1]
                        non = [k for k in bit if bit[k] == 0]
                        U = sub(Zf[non[0]], Zf[live[0]])
                        Up = sub(Zt[non[0]], Zt[live[0]])
                        assert first_row_only(U) and first_row_only(Up)
                        assert U == Up
                        assert any(x != 0 for x in U[0])
                        for k in bit:
                            if bit[k] == 1:
                                assert Zf[k] == sub(Zf[non[0]], U) and Zt[k] == sub(Zt[non[0]], Up)
                        count += 1
    assert count > 0, "no instance"
    print(f"{count} literal sources: equal-bit windows agree, first-row differences, U = U'")
    print("PASS")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
