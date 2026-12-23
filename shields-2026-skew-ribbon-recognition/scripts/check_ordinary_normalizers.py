"""The normalizers of the ordinary pair (ph:coface-data, ph:transpose).

For a legal ordinary case-(a) mark of a finer J, with phases (s, t), width v and lower diagram W
(flags X_W, Y_W):
    g_t   = Gamma / A_{s,0}(W)      (`ordinary_mark_solve`)
    g_t*  = Gamma / A_{v,t}(W)      (`ordinary_mark_solve_star`),   Gamma = A_{s,t}(W)
and cf_{r+s} (the left coframe of J at its row r + s) is g_t*.  The pair identity of
`OrdinaryPairRat`,  cofaceG(J*, j + eps) = sigma * cofaceG(J, j),  is the paper's own-field identity
G*'_{j+eps} = sigma G'_j (each field normalized by its own g_t) multiplied by g_t* / g_t.  So sigma
is rational exactly when g_t* / g_t = A_{s,0}(W) / A_{v,t}(W) is a letter-free rational.

This script computes that ratio at two independent random letter sets for every legal ordinary mark
of a J with at most J_CELLS cells and reports how many are letter-free (equal at both sets) and the
constant when so.  A_{x,y}(W) is the signed minor of the Jacobi-Trudi matrix (h_{x'-y'}) of
(X_W, Y_W) with row x and column y removed (as in `check_first_matrix.py`)."""
import sys
from fractions import Fraction as Fr

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases
import random

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
rng = random.Random(11)


def cof(XW, YW, h, x, y):
    if x not in XW or y not in YW:
        return None
    m = sp.Matrix([[h(a - b) for b in YW] for a in XW])
    sub = m.minor_submatrix(XW.index(x), YW.index(y))
    return (-1) ** (XW.index(x) + YW.index(y)) * (sub.det() if sub.shape[0] else 1)


def letters(n):
    base = [Fr(1)] + [Fr(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(n)]
    return lambda k: (sp.Rational(base[k].numerator, base[k].denominator) if 0 <= k < len(base) else 0)


rows = []
for J in diagrams(J_CELLS):
    for cell in J:
        try:
            mk = intersection_mark(J, cell)
        except AssertionError:
            continue
        if mk.case != 'a' or not legal(mk) or mk.width == 0:
            continue
        v = mk.width
        s, t = phases(mk)
        XW, YW = betas(mk.lower)
        XW, YW = sorted(XW, reverse=True), sorted(YW, reverse=True)
        vals = []
        for _ in range(2):
            h = letters(2 * mk.period + 4)
            a = cof(XW, YW, h, s, 0)
            b = cof(XW, YW, h, v, t)
            vals.append(None if (a is None or b is None or b == 0) else a / b)
        rows.append(((sorted(J), (mk.period, v), (s, t), (XW, YW)), vals))
seen = set()
free = notfree = skipped = 0
examples = []
for key, vals in rows:
    sig = (key[1], key[2], tuple(key[3][0]), tuple(key[3][1]))
    if sig in seen:
        continue
    seen.add(sig)
    if None in vals:
        skipped += 1
    elif vals[0] == vals[1]:
        free += 1
        if len(examples) < 6:
            examples.append((sig, vals[0]))
    else:
        notfree += 1
        if notfree <= 3:
            Jc = [k_ for k_, v_ in rows if (k_[1], k_[2], tuple(k_[3][0]), tuple(k_[3][1])) == sig][0][0]
            print("NOT letter-free:", sig, vals, "J cells", Jc)
print(f"distinct (period, width, phases, W-flags): {len(seen)}; ratio A_s0/A_vt letter-free: {free},"
      f" not letter-free: {notfree}, undefined: {skipped}")
for e in examples:
    print("letter-free example", e)
assert free > 0 and notfree > 0 and skipped == 0, (free, notfree, skipped)
