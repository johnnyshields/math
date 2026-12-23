"""The non-live window of a mixed (c) source is regular at the live root: its corner differs from the
live corner.

For a legal case-(c) mark `(E, W, v)` of period `p` and width `w >= 2` and a ribbon outer `D` of
`M = 3, 4` cells (steps east or north) whose interior live bits `bit_k = [k is a row flag of D]`,
`0 < k < M`, are not symmetric (`bit_j = 1`, `bit_(M-j) = 0` for some `j`), the composite `F = D o E`
has span `M p + w`.  With random rational raw letters and the own normalized whole inverses `Q_f`,
`Q_t` of `F` and of its half-turn (the helper of `check_all_east_chain.py`), write
`c_f(k) = Q_f[kp][kp + w]` and `c_t(k) = Q_t[kp][kp + w]` for the corners of the windows of width
`w + 1` at the pin `k`.  The script asserts, for every such source and every such `j`:

 (a) the forward window at the live pin `j` and the turned window at the live pin `M - j` have the
     same corner (they are reflections of one another);
 (b) the turned window at the pin `j` and the forward window at the pin `M - j`, both reflections of
     non-live windows, have a corner different from the live one: `c_t(j) != c_f(j)` and
     `c_f(M - j) != c_f(j)`;
 (c) the forward window at the live pin `j` has the words of the mark, and the two caps of the source
     have the shape of the live pin conclusion (one cap with exactly the proper columns of the mark and
     all rows but one, the other with all rows and one inserted column), the data of
     `MixedLivePinCapsOne` for the source as its own mate with the forward reading occupied.

Hence at a live pin whose mirror is non-live the live root carries a pole in exactly one reading of
the source, and the other reading is regular there (`tts_offset_head_read`: a corner different from
`-(monic)^(-1)` forces zero residue).  The check is of the corner only and reads no Lean data; it
tests the source read as its own mate.  Paper sections: `rs:two-mixed-tails` (one observed bit),
`subsec:one-mixed-tail-e48`.
"""
import random
from fractions import Fraction
from itertools import product

from check_slot_residual_cut import shapes, marks, compose, norm, span, words, skew
from check_all_east_chain import rotate, normalized_whole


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


def main(max_cells=8, seed=7):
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
                        _, Xd, _ = words(Dd)
                        asym = [j for j in range(1, M) if Xd[j] == 1 and Xd[M - j] == 0]
                        if not asym:
                            continue
                        try:
                            F = compose(Dd, mk)
                        except AssertionError:
                            continue
                        n = span(F)
                        if n != M * p + w:
                            continue
                        rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5))
                                for k in range(1, n + 2)}
                        try:
                            _, Qf = normalized_whole(F, rawv)
                            _, Qt = normalized_whole(rotate(F), rawv)
                        except StopIteration:
                            continue
                        cf = lambda k: Qf[k * p][k * p + w]
                        ct = lambda k: Qt[k * p][k * p + w]
                        W, Wr = norm(mk.W), rotate(mk.W)
                        bxU = [flags(S)[3] for S in (W, Wr)]
                        byU = [flags(S)[4] for S in (W, Wr)]
                        fw = [flags(F), flags(rotate(F))]
                        caps = []
                        for sg in (0, 1):
                            n_, X_, Y_ = fw[sg][0], fw[sg][1], fw[sg][2]
                            caps.append(({k for k in range(1, w + 1) if k < n_ and X_[k] == 1},
                                         {k for k in range(1, w + 1) if k < n_ and Y_[k] == 1}))
                        ok = False
                        for tau in (0, 1):
                            o = 1 - tau
                            Yt, Yo = byU[tau] - {0}, byU[o] - {0}
                            c1 = caps[tau][1] == Yt and any(
                                a in bxU[tau] and caps[tau][0] == bxU[tau] - {a} for a in bxU[tau])
                            c2 = caps[o][0] == bxU[o] and any(
                                u not in Yo and caps[o][1] == Yo | {u} for u in range(w + 1))
                            ok = ok or (c1 and c2)
                        assert ok, ("caps", E, mk, M, steps)
                        for j in asym:
                            # the forward window at the live pin has the words of the mark
                            n_, X_, Y_ = fw[0][0], fw[0][1], fw[0][2]
                            for k in range(w + 1):
                                pos = j * p + k
                                xw = X_[pos] if 0 < pos < n_ else 0
                                yw = Y_[pos] if 0 < pos < n_ else 0
                                assert xw == (1 if k in bxU[0] else 0), ("words", E, mk, j, k)
                                assert yw == (1 if k in byU[0] else 0), ("words", E, mk, j, k)
                            assert cf(j) == ct(M - j), ("a", E, mk, M, steps, j)
                            assert ct(j) != cf(j), ("b", E, mk, M, steps, j)
                            assert cf(M - j) != cf(j), ("b", E, mk, M, steps, j)
                        count += 1
    assert count > 0, "no instance"
    print(f"{count} sources with an asymmetric live bit")
    print("PASS")


if __name__ == "__main__":
    main()
