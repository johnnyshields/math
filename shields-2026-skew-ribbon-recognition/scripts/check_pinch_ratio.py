"""Under the pinches s > w, t < delta = v - w (`ph:pinches`: 0 < w < v), is g_t*/g_t letter-free?

For every legal ordinary case-(a) mark (finer J up to J_CELLS cells) with phases (s, t), width v and
lower diagram W, the ratio A_{s,0}(W) / A_{v,t}(W) is computed at two random letter sets.  A mark
admits the pinches when some w with 0 < w < v has w < s and t < v - w.  Reported per mark class:
whether the pinches are admissible, and whether the ratio is letter-free (and its value)."""
import random
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
rng = random.Random(3)


def cof(XW, YW, h, x, y):
    m = sp.Matrix([[h(a - b) for b in YW] for a in XW])
    sub = m.minor_submatrix(XW.index(x), YW.index(y))
    return (-1) ** (XW.index(x) + YW.index(y)) * (sub.det() if sub.shape[0] else 1)


def letters(n):
    base = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(n)]
    return lambda k: (base[k] if 0 <= k < len(base) else 0)


classes = {}
for J in diagrams(J_CELLS):
    for cell in J:
        try:
            mk = intersection_mark(J, cell)
        except AssertionError:
            continue
        if mk.case != 'a' or not legal(mk) or mk.width == 0:
            continue
        r, v = mk.period, mk.width
        s, t = phases(mk)
        XW, YW = betas(mk.lower)
        XW, YW = sorted(XW, reverse=True), sorted(YW, reverse=True)
        classes[((r, v), (s, t), tuple(XW), tuple(YW))] = True
rows = []
for key in sorted(classes):
    (r, v), (s, t), XW, YW = key
    pinch = any(0 < w < v and w < s and t < v - w for w in range(1, v))
    vals = []
    for _ in range(3):
        h = letters(2 * r + 4)
        a = cof(list(XW), list(YW), h, s, 0) if s in XW and 0 in YW else None
        b = cof(list(XW), list(YW), h, v, t) if v in XW and t in YW else None
        vals.append(None if a is None or b is None or b == 0 else a / b)
    free = None if None in vals else (vals[0] == vals[1] == vals[2])
    rows.append((pinch, free, key, vals[0] if free else None))
print("pinches admissible / ratio letter-free:")
tab = {}
for pinch, free, key, val in rows:
    tab.setdefault((pinch, free), []).append((key[:2], key[2], key[3], val))
for k, v_ in sorted(tab.items(), key=lambda kv: str(kv[0])):
    print(k, len(v_), v_[:4])
assert (True, True) in tab and (True, False) in tab, "the ratio is uniformly letter-free or uniformly dependent under the pinches"
