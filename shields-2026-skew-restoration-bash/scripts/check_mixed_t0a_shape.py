"""The all-east mixed (c) class with `t = 0 < s < w` and `M >= 3` grids, on literal marks.

Paper sections: `rs:one-mixed-tail` (genuine one tail, up to actual whole turn `t = 0 < s < w`,
all-east part), `rs:mixed-private`, `rs:straight-mixed-head`.

For every legal case-(c) mark `(E, W, v)` with `w >= 2` whose phases are `(s, 0)`, `0 < s < w`
(`check_all_east_chain.phase_bound`), and the horizontal outer row of `M = 3, 4` cells, the script
builds the composite `F` and its half-turn, reads the first caps (the window at 0: positions
`1..w` of the closed words, column 0 absent), and asserts on every instance the facts the Lean
module `Exit/MixedT0aShape.lean` rests on:

 (1) the zero board at the first pin is `(R \\ {s}) U {0}, C` for the full rows `R` and columns
     `C` of `W` (so it carries the unit at 0, a row and a column), and the forward cap is this
     board with that unit deleted;
 (2) both caps are square before `w + 1` (the grid cuts `hcut`, `hcutr`), for `F` and its half-turn;
 (3) the forward cap keeps the terminal row `w`, has no column `w`, and has a reader start
     `cf` with `0 = t < cf < w`, so the owner prime has span `d = w - cf > 0`;
 (4) the turned cap has both a row and a column at `w`: its last square component is the unit at
     `w`, so it has NO reader start (`reader_start` is `None`), the covered hypothesis `hct` fails;
 (5) the forward interior window words at the first pin have equal prefix counts before 1 (the
     unit at 0: one row and one column), the substitute for the turned cut `L = w + 1 - ct` at the
     formal value `ct = w`; and equal prefix counts before `cf` (the forward cut of the cap);
 (6) in exact rational arithmetic with random raw letters (`h_0 = 1`), the normalized inverse of
     the forward cap has last column zero below `cf` and a nonzero entry at `cf`, while the
     normalized inverse of the turned cap has last column equal to `-e_w`;
 (8) the cap and the head window carry the same starts of the owner prime (the span-`d` block with
     the Schur function of the forward cap's last component), at every position `1 <= a <= w`;
 (7) every instance has `max(w - cf, w - ct) = w - cf` at `ct = w`: the forward reader is the
     unique owner.

The half-turn `rotate F` is a mate with the same Schur function; the script does not touch a
changing mate, so it checks the source side of the class and not the exit itself.  Evidence over the
searched range only.  No Lean data is read.
"""
import random
import sys
from fractions import Fraction

import sympy as sp

from check_slot_residual_cut import marks, compose, norm, span, row, skew, words, shapes
from check_all_east_chain import rotate, phase_bound
from check_equal_start_entrance import cap, reader_start, schur


def window(X, start, w):
    return [c for c in range(w + 1) if X.get(start + c, 0) == 1]


def prefix_counts_equal(R, C, L):
    return len([r for r in R if r < L]) == len([c for c in C if c < L])


def toeplitz(coeffs, n):
    return sp.Matrix(n, n, lambda i, j: coeffs[i - j] if i >= j else 0)


def normalized_cap_inverse(rows, cols, w, coeffs):
    """`G^{-1} P G` for the cap with the given flags (positions 1..w), `h_0 = 1`."""
    n = w + 1
    H = toeplitz(coeffs, n)
    sub = H.extract(rows, cols)
    assert sub.det() != 0
    inv = sub.inv()
    P = sp.zeros(n, n)
    for a, c in enumerate(cols):
        for b, r in enumerate(rows):
            P[c, r] = -inv[a, b]
    e0 = sp.zeros(n, 1)
    e0[0] = 1
    g = e0 + P * H * e0
    G = toeplitz([g[i] for i in range(n)], n)
    assert G.det() == 1
    return G.inv() * P * G


def check_instance(mk, M, rng):
    p, w = mk.p, mk.w
    s, t = phase_bound(mk)
    assert t == 0 and 0 < s < w
    F = compose(row(M), mk)
    assert span(F) == M * p + w
    G = rotate(F)
    nW, XW, YW = words(mk.W)
    Rw = {k for k in XW if XW[k]} | {w}
    Cw = {k for k in YW if YW[k]} | {0}
    Xf, Yf, Rf, Cf = cap(F, w)
    Xt, Yt, Rt, Ct = cap(G, w)
    # (1) the zero board at the first pin and the forward cap
    prow, pcol = window(Xf, p, w), window(Yf, p, w)
    assert set(prow) == (Rw - {s}) | {0} and set(pcol) == Cw, (prow, pcol, Rw, Cw, s)
    assert 0 in prow and 0 in pcol
    assert Rf == [x for x in prow if x != 0] and Cf == [y for y in pcol if y != 0]
    # (2) square caps
    assert len(Rf) == len(Cf) and len(Rt) == len(Ct)
    # (3) forward reader start
    cf = reader_start(Rf, Cf, w)
    assert cf is not None and 0 < cf < w and w in Rf and w not in Cf
    d = w - cf
    assert d > 0
    # (4) turned unit end, no reader start
    assert w in Rt and w in Ct and reader_start(Rt, Ct, w) is None
    ct = w
    # (5) the cuts of the interior window words at the first pin
    assert prefix_counts_equal(prow, pcol, 1)
    assert prefix_counts_equal(prow, pcol, cf)
    # (7) the owner offset
    assert max(w - cf, w - ct) == w - cf
    # (8) the cap and the head carry the same starts of the owner prime: a block `[a, a + d]` of the
    # words of `F` that is a last-square-component shape with the Schur function of the owner block
    ownerR = [x - cf for x in Rf if x >= cf]
    ownerC = [y - cf for y in Cf if y >= cf]
    owner = schur(ownerR, ownerC)

    def is_start(a):
        rows_ = [x - a for x in range(a, a + d + 1) if Xf.get(x, 0) == 1]
        cols_ = [y - a for y in range(a, a + d + 1) if Yf.get(y, 0) == 1]
        if len(rows_) != len(cols_) or d not in rows_ or 0 not in cols_:
            return False
        bal = lambda k: sum(1 for x in rows_ if x >= k) - sum(1 for y in cols_ if y >= k)
        if bal(0) != 0 or any(bal(k) <= 0 for k in range(1, d + 1)):
            return False
        return schur(rows_, cols_) == owner
    assert is_start(cf)
    for a in range(1, w + 1):
        assert is_start(a) == is_start(a + p), (a, p)
    # (6) the last columns of the normalized caps
    coeffs = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(w)]
    for _ in range(5):
        try:
            Nf = normalized_cap_inverse(Rf, Cf, w, coeffs)
            Nt = normalized_cap_inverse(Rt, Ct, w, coeffs)
            break
        except AssertionError:
            coeffs = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(w)]
    else:
        return None
    colf = [Nf[a, w] for a in range(w + 1)]
    colt = [Nt[a, w] for a in range(w + 1)]
    assert all(colf[a] == 0 for a in range(cf)) and colf[cf] != 0
    assert colt == [0] * w + [-1], colt
    return dict(E=sorted(mk.E), W=sorted(mk.W), p=p, w=w, M=M, s=s, cf=cf, d=d, prow=prow, pcol=pcol, forward=(Rf, Cf), turned=(Rt, Ct))


def main(max_cells=10, seed=3):
    rng = random.Random(seed)
    seen = set()
    count = 0
    first = None
    for n in range(4, max_cells + 1):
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
                if mk.case != 'c' or not mk.W or mk.w < 2:
                    continue
                s, t = phase_bound(mk)
                if t != 0 or not (0 < s < mk.w):
                    continue
                for M in (3, 4):
                    try:
                        r = check_instance(mk, M, rng)
                    except AssertionError:
                        raise
                    if r is not None:
                        count += 1
                        if first is None:
                            first = r
    assert count > 0, "no instance"
    print("smallest instance:", first)
    print(f"{count} literal (mark, M) instances with t = 0 < s < w: turned cap is a unit end, "
          "forward cap has the unique reader start")
    print("PASS")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 10)
