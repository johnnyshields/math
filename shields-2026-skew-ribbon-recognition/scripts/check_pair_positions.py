"""Admissible positions of an ordinary active pair, per mark class, against the normalizer ratio.

For every legal ordinary case-(a) mark of a connected J (at most J_CELLS cells) and every
0 < w < r, w != v (delta = v - w), enumerate all (p, g) satisfying the position and weight
conjuncts of `OrdinaryPairRat` and of the target lemmas:

  original side  v < p < N, p not in X_J;  g in Y_J, v < g < N
  weight line    p + g = s + r + delta + t
  P target       p - delta in X_J, v < p - delta < r
  G target       g - delta not in Y_J, v < g - delta < r
  rotated side   X_{J*} = N - Y_J, Y_{J*} = N - X_J:  p + eps not in X_{J*}, p + eps < N, v < p + eps,
                 v < g + eps, and g + eps a proper column of J* (N - g - eps in X_J, g + eps > 0)
                 with eps = v - s - t.
Classes are (period, width, phases, W flags); each is tabulated with the number of admissible
(p, g, w) and whether g_t* / g_t = A_{s,0}(W) / A_{v,t}(W) is letter-free.  Also prints, for one
class, cf_{r+s} (left coframe of J at its row r + s) against g_t*, and the G coordinate of J at its
column t against g_t, at the same random letters."""
import random
import sys
from fractions import Fraction as Fr

import sympy as sp

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
rng = random.Random(5)


def cof(XW, YW, h, x, y):
    m = sp.Matrix([[h(a - b) for b in YW] for a in XW])
    sub = m.minor_submatrix(XW.index(x), YW.index(y))
    return (-1) ** (XW.index(x) + YW.index(y)) * (sub.det() if sub.shape[0] else 1)


def letters(n):
    base = [sp.Integer(1)] + [sp.Rational(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(n)]
    return lambda k: (base[k] if 0 <= k < len(base) else 0)


def cf_and_G(X, Y, h, N):
    """left coframe values cf_x (x in X) and right coframe G_y (y in Y, y > 0) of the profile with
    row flags X (decreasing, X[0] = N) and column flags Y (decreasing, last = 0)."""
    def right(Xp, Yp):  # cofaceGK of the profile with flags (Xp, Yp): proper rows Xp[1:], cols Yp[:-1]
        rows, cols = Xp[1:], Yp[:-1]
        if not rows:
            return {}
        T = sp.Matrix([[h(a - c) for c in cols] for a in rows])
        b = sp.Matrix([h(a) for a in rows])
        G = -(T.inv() * b)
        return {cols[j]: G[j] for j in range(len(cols))}
    Gright = right(X, Y)
    Xr = [N - y for y in reversed(Y)]
    Yr = [N - x for x in reversed(X)]
    Grot = right(Xr, Yr)  # keyed by columns of J*, i.e. N - x for x in X
    cf = {N - c: val for c, val in Grot.items()}  # cf_x = G* at column N - x
    cf[N] = sp.Integer(1)
    return cf, Gright


BADKEY = (3, 2, 1, 0)
classes = {}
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
        XW, YW = betas(mk.lower)
        XW, YW = sorted(XW, reverse=True), sorted(YW, reverse=True)
        key = ((r, v), (s, t), tuple(XW), tuple(YW))
        rec = classes.setdefault(key, {"adm": [], "J": sorted(J), "XW": XW, "YW": YW, "mark": mk})
        eps = v - s - t
        for w in range(1, r):
            if w == v:
                continue
            d = v - w
            for p in range(v + 1, N):
                if p in Xs:
                    continue
                for g in Y:
                    if not (v < g < N) or g <= 0:
                        continue
                    if p + g != s + r + d + t:
                        continue
                    if not (p - d in Xs and v < p - d < r):
                        continue
                    if (g - d) in Ys or not (v < g - d < r):
                        continue
                    if (N - p - eps) in Ys or not (p + eps < N) or not (v < p + eps) or not (v < g + eps):
                        continue
                    if not (g + eps > 0 and (N - g - eps) in Xs):
                        continue
                    rec["adm"].append((w, p, g))

print("class (period,width), phases, X_W, Y_W | admissible (p,g,w) | g_t*/g_t letter-free")
bad_with_adm = []
for key, rec in sorted(classes.items(), key=lambda kv: kv[0]):
    (r, v), (s, t), XW, YW = key
    vals = []
    for _ in range(2):
        h = letters(2 * r + 4)
        a = cof(list(XW), list(YW), h, s, 0) if s in XW and 0 in YW else None
        b = cof(list(XW), list(YW), h, v, t) if v in XW and t in YW else None
        vals.append(None if a is None or b is None or b == 0 else a / b)
    free = None if None in vals else (vals[0] == vals[1])
    n_adm = len(rec["adm"])
    print(key[:2], key[2], key[3], "|", n_adm, "|", free,
          "" if not n_adm else rec["adm"][:3])
    if free is False and n_adm:
        bad_with_adm.append((key, rec["adm"][:3], rec["J"]))
print("classes with letter-dependent g_t*/g_t AND an admissible pair:", len(bad_with_adm))
assert not bad_with_adm, bad_with_adm[:2]
for b in bad_with_adm[:3]:
    print(b)

# identification check on one class: cf_{r+s} = g_t* ?  and G_t = g_t ?
for key, rec in sorted(classes.items()):
    (r, v), (s, t), XW, YW = key
    J = rec["J"]
    X, Y = betas(frozenset(J))
    N = X[0]
    if not (s in XW and 0 in YW and v in XW and t in YW) or (r, v, s, t) != BADKEY:
        continue
    for _ in range(2):
        h = letters(2 * r + 4)
        cf, G = cf_and_G(list(X), list(Y), h, N)
        Gam = cof(list(XW), list(YW), h, s, t)
        gt = Gam / cof(list(XW), list(YW), h, s, 0)
        gts = Gam / cof(list(XW), list(YW), h, v, t)
        print(key[:2], key[2], key[3], "cf_{r+s} =", cf.get(r + s), " g_t* =", gts,
              " G_t =", G.get(t), " g_t =", gt, " h_1 =", h(1))
    break
