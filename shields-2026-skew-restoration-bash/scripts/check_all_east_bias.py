"""The outer-stride bias of the mate at an all-east source, on literal sources.

For a legal mark `(E, W, v, a)` of period `p` and width `w >= 2` with middle phases `(s, 0)`, `1 <= s < w`,
and the horizontal row `D` of `M = 3, 4` cells, the composite `F = D o E` has span `N + 1 = M p + w`.
With random rational raw letters and the own normalized whole inverses `Q_f`, `Q_t` of `F` and its
half-turn (helpers of `check_all_east_chain.py`), write `c_k(q) = Q_f[kp, kp+q] - Q_t[kp, kp+q]` (zero
beyond `N`), `d` the greatest `q >= 1` with `c_1(q) != 0`, `c = w - d`, and `G(q)` the cap log-gradient:
the difference over the two readings of `sum_{r_i - c_j = q} (J^{-1})_{j i}`, `J = (x_{r - c})` the
board of the proper rows and columns of the reading in `[1, w]`.  The source is read as its own mate and
the script asserts, on every instance:

 (a) `c_k(q) = 0` for `q > d` and every site `k = 0, ..., M`, and `G(q) = 0` for `q > d`, `G(d) != 0`;
 (b) `c_1(q) = c_{M-1}(q)` for every `q`;
 (c) the bias `c_1(q) + c_{M-1}(q) = 2 G(q)` for every `q >= 1`, in fact `c_1(q) = G(q)`;
 (d) the start lists of the prime class of span `d` with a start at `c`: the forward cap list ends at
     `c`, the half-turn cap list is the reflection about `c` of the earlier forward starts, there is no
     forward start in `(c, w]`, and every start outside the cap windows is above `w`;
 (e) the value of the single entry: with `pi_T` the Schur function of the terminal component `T` (the
     component of the interior of `F` starting at `c`), `pi_T = det (h_{xi_i - zeta_j})` over its rows
     and columns, `c_1(d) = d log(pi_T) / d h_d = sum_{xi_i - zeta_j = d} (J^{-1})_{ji}`, that is
     `c_1(d) = 1 / chi_T` for the monic `chi_T = h_d - alpha_T` of the terminal component.

The site-0 difference `c_0` is not the cap gradient (`c_0(d) = 0` while `G(d) != 0`).  The mate is the
source itself, so this validates the targets `AllEastBias` and the list structure used for the
`(n+1, n)` count; it is not a test of a changing mate.

Paper sections: `subsec:private-suffix-e30` (the first-row coefficient at `q = d` and the counts
`(n+1, n)`), `subsec:private-suffix-e31` (the bias), `rs:private-suffix`.  No Lean data is read.
"""
import random
from collections import Counter
from fractions import Fraction
from check_all_east_chain import (shapes, marks, compose, norm, span, words, row, skew, rotate,
                                  content, phase_bound, normalized_whole, mat_inv)
from check_selected_vs_placed import dual_jt


def blocks(S):
    """(start, B, class key) of the interior components of `S`, start relative to its least content."""
    off = min(content(x) for x in S)
    inter = {x for x in S if (x[0] + 1, x[1] + 1) in S}
    seen = set()
    out = []
    for x in sorted(inter):
        if x in seen:
            continue
        comp = {x}
        todo = [x]
        seen.add(x)
        for (i, j) in todo:
            for q in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if q in inter and q not in seen:
                    seen.add(q)
                    comp.add(q)
                    todo.append(q)
        C = norm(frozenset(comp))
        c0 = min(content(y) for y in comp) - off
        c1 = max(content(y) for y in comp) - off
        out.append((c0, c1 - c0 + 1, tuple(sorted(dual_jt(C).items()))))
    return out


def components(S):
    """(start, cells) of the connected components of the interior of `S`, start relative to its least content."""
    off = min(content(x) for x in S)
    inter = {x for x in S if (x[0] + 1, x[1] + 1) in S}
    seen = set()
    out = []
    for x in sorted(inter):
        if x in seen:
            continue
        comp = {x}
        todo = [x]
        seen.add(x)
        for (i, j) in todo:
            for q in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if q in inter and q not in seen:
                    seen.add(q)
                    comp.add(q)
                    todo.append(q)
        out.append((min(content(y) for y in comp) - off, frozenset(comp)))
    return out


def jt_flags(C):
    """The row flags `xi_i` and column flags `zeta_i` of a skew component, rows top to bottom."""
    rows = sorted({x[0] for x in C})
    xs, zs = [], []
    for k, i in enumerate(rows):
        cs = [x[1] for x in C if x[0] == i]
        xs.append(max(cs) + 1 - k)
        zs.append(min(cs) - k)
    return xs, zs


def main(max_cells=10, Ms=(3, 4), seed=5):
    random.seed(seed)
    cnt = Counter()
    seen = set()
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
                if mk.case != 'a' or mk.w < 2 or not mk.W:
                    continue
                sph, tph = phase_bound(mk)
                if tph != 0 or not (1 <= sph < mk.w):
                    continue
                p, w = mk.p, mk.w
                for M in Ms:
                    F = compose(row(M), mk)
                    n = span(F)
                    if n != M * p + w:
                        continue
                    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
                    try:
                        _, Qf = normalized_whole(F, rawv)
                        _, Qt = normalized_whole(rotate(F), rawv)
                    except StopIteration:
                        continue

                    def c(k, q):
                        return (Qf[k * p][k * p + q] - Qt[k * p][k * p + q]) if k * p + q < n else Fraction(0)

                    def cap_grad(S):
                        nn, X, Y = words(S)
                        R = [k for k in range(1, w + 1) if k < nn and X[k] == 1]
                        C = [k for k in range(1, w + 1) if k < nn and Y[k] == 1]
                        if not R:
                            return None
                        J = [[(Fraction(1) if r - cc == 0 else rawv[r - cc]) if cc <= r else Fraction(0)
                              for cc in C] for r in R]
                        Ji = mat_inv(J)
                        return lambda q: sum(Ji[j][i] for i, r in enumerate(R)
                                             for j, cc in enumerate(C) if r - cc == q)

                    gA, gB = cap_grad(F), cap_grad(rotate(F))
                    if gA is None or gB is None:
                        continue

                    def G(q):
                        return gA(q) - gB(q)
                    nz = [q for q in range(1, w + 1) if c(1, q) != 0]
                    if not nz:
                        continue
                    d = max(nz)
                    cnt['instances'] += 1
                    assert all(c(k, q) == 0 for k in range(M + 1) for q in range(d + 1, w + 1)), ('a1', E, mk, M)
                    assert all(G(q) == 0 for q in range(d + 1, w + 1)) and G(d) != 0, ('a2', E, mk, M)
                    assert all(c(1, q) == c(M - 1, q) for q in range(w + 1)), ('b', E, mk, M)
                    assert all(c(1, q) + c(M - 1, q) == 2 * G(q) for q in range(1, w + 1)), ('c', E, mk, M)
                    assert all(c(1, q) == G(q) for q in range(1, w + 1)), ('c+', E, mk, M)
                    assert c(0, d) == 0 and G(d) != 0
                    # (d) the start lists of the terminal prime
                    cc0 = w - d
                    bF, bR = blocks(F), blocks(rotate(F))
                    classes = {k for (s0, b, k) in bF if b == d and s0 == cc0}
                    assert len(classes) == 1, ('d0', E, mk, M)
                    key = next(iter(classes))
                    Lp = sorted(s0 for (s0, b, k) in bF if b == d and k == key)
                    Lm = sorted(s0 for (s0, b, k) in bR if b == d and k == key)
                    A = [x for x in Lp if x < cc0]
                    assert [x for x in Lp if x <= cc0][-1:] == [cc0], ('d1', E, mk, M)
                    assert [x for x in Lm if x <= w - d] == sorted(cc0 - x for x in A), ('d2', E, mk, M)
                    assert not [x for x in Lp if cc0 < x <= w], ('d3', E, mk, M)
                    assert all(x > w for x in Lp if x > cc0) and all(x > w for x in Lm if x > cc0), ('d4', E, mk, M)
                    # (e) the value of the single entry
                    terminal = [C for (s0, C) in components(F) if s0 == cc0]
                    assert len(terminal) == 1, ('e0', E, mk, M)
                    xs, zs = jt_flags(terminal[0])
                    raw = lambda k: Fraction(1) if k == 0 else (rawv[k] if k > 0 else Fraction(0))
                    Jt = [[raw(x - z) if x >= z else Fraction(0) for z in zs] for x in xs]
                    Jti = mat_inv(Jt)
                    dlog = sum(Jti[j][i] for i in range(len(xs)) for j in range(len(zs)) if xs[i] - zs[j] == d)
                    assert c(1, d) == dlog, ('e1', E, mk, M)
                    cnt[('w', w)] += 1
    assert cnt['instances'] > 0 and any(k[0] == 'w' and k[1] >= 3 for k in cnt if isinstance(k, tuple)), cnt
    print(cnt['instances'], 'all-east sources;', {k[1]: v for k, v in sorted(cnt.items(), key=str)
                                                  if isinstance(k, tuple)})
    print('PASS')


if __name__ == '__main__':
    main()
