"""At delta > 0 under the pinches, does an admissible ordinary pair force s = v and t = 0?

Same conjuncts as `check_pair_positions_terminal.py` (original/rotated-side positions, the weight
line, p - delta in X_J, g - delta not in Y_J; private ranges not imposed), restricted to delta > 0
with the pinches s > w, t < delta.  For every legal ordinary mark of a J with at most J_CELLS cells
and every admissible (p, g, w), the phases are recorded and the pairs with (s, t) != (v, 0) listed."""
import random
import sys

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 10
rng = random.Random(9)


def cof(XW, YW, h, x, y):
    m = sp.Matrix([[h(a - b) for b in YW] for a in XW])
    sub = m.minor_submatrix(XW.index(x), YW.index(y))
    return (-1) ** (XW.index(x) + YW.index(y)) * (sub.det() if sub.shape[0] else 1)


def letters(n):
    base = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(n)]
    return lambda k: (base[k] if 0 <= k < len(base) else 0)


viol_classes = {}
total = 0
by_phase = {}
violations = []
for J in diagrams(J_CELLS):
    X, Y = betas(J)
    N = X[0]
    Xs, Ys = set(X), set(Y)
    for cell in J:
        try:
            mk = intersection_mark(J, cell)
        except AssertionError:
            continue
        if mk.case != 'a' or not legal(mk) or mk.width == 0:
            continue
        r, v = mk.period, mk.width
        s, t = phases(mk)
        eps = v - s - t
        for w in range(1, v):
            d = v - w
            if not (w < s and t < d):
                continue
            for p in range(v + 1, N):
                if p in Xs:
                    continue
                for g in Y:
                    if not (v < g < N) or g <= 0 or p + g != s + r + d + t:
                        continue
                    if p - d not in Xs or (g - d) in Ys:
                        continue
                    if (N - p - eps) in Ys or not (p + eps < N) or not (v < p + eps) or not (v < g + eps):
                        continue
                    if not (g + eps > 0 and (N - g - eps) in Xs):
                        continue
                    total += 1
                    by_phase[(s == v, t == 0)] = by_phase.get((s == v, t == 0), 0) + 1
                    if (s, t) != (v, 0):
                        violations.append((sorted(J), (r, v), (s, t), w, p, g))
                        XW, YW = betas(mk.lower)
                        viol_classes[((r, v), (s, t), tuple(sorted(XW, reverse=True)),
                                      tuple(sorted(YW, reverse=True)))] = True
print("admissible (p, g, w) at delta > 0 under the pinches:", total)
print("by (s == v, t == 0):", by_phase)
print("violations of (s, t) = (v, 0):", len(violations))
for x in violations[:5]:
    print(x)

nfree = nbad = 0
for key in viol_classes:
    (r, v), (s, t), XW, YW = key
    vals = []
    for _ in range(3):
        h = letters(2 * r + 4)
        a = cof(list(XW), list(YW), h, s, 0) if s in XW and 0 in YW else None
        b = cof(list(XW), list(YW), h, v, t) if v in XW and t in YW else None
        vals.append(None if a is None or b is None or b == 0 else a / b)
    free = None if None in vals else vals[0] == vals[1] == vals[2]
    if free:
        nfree += 1
    else:
        nbad += 1
        print("violating class with letter-dependent ratio:", key, vals)
print("classes with (s,t) != (v,0) and an admissible pair: letter-free", nfree, " letter-dependent", nbad)
assert nbad == 0, "an admissible pair with (s, t) != (v, 0) has a letter-dependent normalizer ratio"
