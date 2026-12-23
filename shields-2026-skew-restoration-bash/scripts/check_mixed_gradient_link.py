"""The first-row connection difference of a mixed (c) source is the cap log-gradient.

For a legal case-(c) mark `(E, W, v)` of period `p` and width `w >= 2` and a ribbon outer `D` of
`M = 3, 4` cells (steps east or north) whose interior live bits `bit_k = [k is a row flag of D]`,
`0 < k < M`, are symmetric (`bit_k = bit_{M-k}`) with at least one live (this includes the all-live
outers), the composite `F = D o E` has span `M p + w`.  With random rational raw
letters `h_1, h_2, ...` and the own normalized whole inverses `Q_f`, `Q_t` of `F` and of its
half-turn (the helper of `check_all_east_chain.py`), write `c_k(q) = Q_f[kp, kp+q] - Q_t[kp, kp+q]`
for the first-row difference of the bands at the site `k`, and `G(q)` for the cap log-gradient: the
difference over the two readings of `sum_{r_i - c_j = q} (J^{-1})_{ji}`, `J = (x_{r-c})` the board of
the proper rows `r` and columns `c` of the reading in `[1, w]`, with `x_0 = h_0 = 1` the unit.  The
script asserts, on every instance:

 (a) the two caps have ranks `r` and `r + 1` for some `r` (the mixed rank difference), so the
     caps are not equal-rank boards;
 (b) `c_k(q) = G(q)` for every site `k = 1, ..., M - 1` and every `q = 0, ..., w`, in particular at
     the unit coordinate `q = 0`, where `G(0)` is the derivative in the homogeneous unit, and at
     live and non-live sites alike;
 (c) `c_1(q) = c_{M-1}(q)` for every `q`;
 (d) Euler's identity `sum_q h_q G(q) = rank(cap_f) - rank(cap_t)` (with `h_0 = 1`), the identity
     that makes the unit coordinate of the gradient `+-1` when the positive coordinates vanish.

The source is read as its own mate: this tests the link `(band_f - band_t)_{0,q} = d_q` on real data,
not for a changing mate.  Sources with an asymmetric inventory are not asserted (the identity
fails for them, which is why the asymmetric case is closed separately).  Evidence over the searched
range only.

Paper sections: `rs:mixed-private` ("Exact mixed cap gradients and first-cap surgery", the
physical first-row scalar difference `d_q = d log(K_-/K_+)`), `rs:cap-log-gradients`,
`rs:two-mixed-tails`.  No Lean data is read.
"""
import random
from fractions import Fraction
from itertools import product

from check_all_east_chain import shapes, marks, compose, norm, span, words, skew, rotate, normalized_whole, mat_inv


def ribbon(steps):
    cells = [(0, 0)]
    for s in steps:
        i, j = cells[-1]
        cells.append((i, j + 1) if s == "E" else (i - 1, j))
    return frozenset(cells)


def main(max_cells=8, seed=5):
    random.seed(seed)
    seen = set()
    count = 0
    ranks = set()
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
                        if all(Xd[k] == 0 for k in range(1, M)):
                            continue
                        if any(Xd[k] != Xd[M - k] for k in range(1, M)):
                            continue
                        rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5))
                                for k in range(1, n + 2)}
                        try:
                            _, Qf = normalized_whole(F, rawv)
                            _, Qt = normalized_whole(rotate(F), rawv)
                        except StopIteration:
                            continue

                        def c(k, q):
                            return (Qf[k * p][k * p + q] - Qt[k * p][k * p + q]) if k * p + q < n else Fraction(0)

                        def cap(S):
                            nn, X, Y = words(S)
                            R = [k for k in range(1, w + 1) if k < nn and X[k] == 1]
                            C = [k for k in range(1, w + 1) if k < nn and Y[k] == 1]
                            if not R:
                                return None
                            J = [[(Fraction(1) if r - cc == 0 else rawv[r - cc]) if cc <= r else Fraction(0)
                                  for cc in C] for r in R]
                            Ji = mat_inv(J)
                            grad = lambda q: sum(Ji[j][i] for i, r in enumerate(R)
                                                 for j, cc in enumerate(C) if r - cc == q)
                            return len(R), len(C), grad

                        a, b = cap(F), cap(rotate(F))
                        if a is None or b is None:
                            continue
                        assert a[0] == a[1] and b[0] == b[1]
                        assert abs(a[0] - b[0]) == 1, ('a', E, mk, M)
                        ranks.add(tuple(sorted((a[0], b[0]))))
                        G = lambda q: a[2](q) - b[2](q)
                        assert all(c(k, q) == G(q) for k in range(1, M) for q in range(w + 1)), ('b', E, mk, M)
                        assert all(c(1, q) == c(M - 1, q) for q in range(w + 1)), ('c', E, mk, M)
                        h = lambda q: Fraction(1) if q == 0 else rawv[q]
                        assert sum(h(q) * G(q) for q in range(w + 1)) == a[0] - b[0], ('d', E, mk, M)
                        count += 1
    assert count > 0, "no instance"
    assert len(ranks) >= 2, ranks
    print(f"{count} sources, cap ranks (r, r+1) seen: {sorted(ranks)}")
    print("PASS")


if __name__ == "__main__":
    main()
