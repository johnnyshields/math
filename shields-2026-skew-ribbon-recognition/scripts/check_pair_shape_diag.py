"""NOTE: native closure is the zero-matrix conclusion (closed samples all have zero Jacobian: see
`check_first_matrix.py`: 283 nonzero Jacobians, 0 native-closed), so closure and activity are
complementary.  This script therefore evaluates the sampled PG entry for every admissible pair.

Admissible ordinary pairs under native closure, letter-dependent classes, and nonzero PG entries.

For every legal ordinary case-(a) mark (finer J up to J_CELLS cells) and every 0 < w < r, w != v:
  admissible (p, g): the position conjuncts of `OrdinaryPairRat` (original side, weight line,
  p - delta in X_J, g - delta not in Y_J, rotated side; private ranges NOT imposed), with the
  pinches s > w, t < delta imposed at delta > 0;
  closed: `closure(J, mk, w)` of `check_first_matrix` (the native mates);
  letter-dependent: A_{s,0}(W) / A_{v,t}(W) not letter-free.
For every closed admissible instance the sampled first matrix of `check_first_matrix` is computed at
a generic rational point and the PG entry at (p, g) is tested for being nonzero (active).
Reported: instances by (closed, letter-dependent), and the active ones among closed
letter-dependent instances."""
import random
import sys
from fractions import Fraction as Fr

import sympy as sp

import check_first_matrix as cf
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 10
rng = random.Random(21)
lrng = random.Random(8)


def cof(XW, YW, h, x, y):
    m = sp.Matrix([[h(a - b) for b in YW] for a in XW])
    sub = m.minor_submatrix(XW.index(x), YW.index(y))
    return (-1) ** (XW.index(x) + YW.index(y)) * (sub.det() if sub.shape[0] else 1)


def letters(n):
    base = [sp.Integer(1)] + [sp.Rational(lrng.randint(1, 9), lrng.randint(1, 5)) for _ in range(n)]
    return lambda k: (base[k] if 0 <= k < len(base) else 0)


ratio_cache = {}


def ratio_free(key):
    if key not in ratio_cache:
        (r, v), (s, t), XW, YW = key
        vals = []
        for _ in range(3):
            h = letters(2 * r + 4)
            a = cof(list(XW), list(YW), h, s, 0) if s in XW and 0 in YW else None
            b = cof(list(XW), list(YW), h, v, t) if v in XW and t in YW else None
            vals.append(None if a is None or b is None or b == 0 else a / b)
        ratio_cache[key] = None if None in vals else (vals[0] == vals[1] == vals[2])
    return ratio_cache[key]


stats = {}
active_bad = []
act_stats = {}
pure_bad = []
pure_free = [0]
diag = {}
eps_stat = {}
phase_tally = {}
closed_bad = []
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
        XW, YW = betas(mk.lower)
        key = ((r, v), (s, t), tuple(sorted(XW, reverse=True)), tuple(sorted(YW, reverse=True)))
        for w in range(1, r):
            if w == v:
                continue
            d = v - w
            if d > 0 and not (w < s and t < d):
                continue
            adm = []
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
                    adm.append((p, g))
            if not adm:
                continue
            closed = bool(cf.closure(J, mk, w))
            free = ratio_free(key)
            bucket = (("closed" if closed else "open"), ("free" if free else "dep"),
                      ("d>0" if d > 0 else "d<0"))
            stats[bucket] = stats.get(bucket, 0) + len(adm)
            if True:
                if closed and not free:
                    closed_bad.append((sorted(J), (r, v), (s, t), w, adm))
                Pc = [i for i in range(1, N) if i not in X]
                for _ in range(2):
                    base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in Pc}
                    base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
                    base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
                    res = cf._jacobian(J, mk, w, base)
                    if res is None:
                        continue
                    F, A = res
                    labels = list(F)
                    for (p, g) in adm:
                        if ('P', p) in labels and ('G', g) in labels:
                            nz = A[labels.index(('P', p))][labels.index(('G', g))] != 0
                            n_ = len(labels)
                            pure = (all(A[i][j] == 0 for i in range(n_) for j in range(n_)
                                        if labels[i][0] == labels[j][0])
                                    and all(A[i][j] == -A[j][i] for i in range(n_) for j in range(n_)))
                            ppnz = any(A[i][j] != 0 for i in range(n_) for j in range(n_) if labels[i][0] == labels[j][0] == 'P')
                            ggnz = any(A[i][j] != 0 for i in range(n_) for j in range(n_) if labels[i][0] == labels[j][0] == 'G')
                            skew = all(A[i][j] == -A[j][i] for i in range(n_) for j in range(n_))
                            if nz:
                                eps_stat[(('pure' if pure else 'notpure'), ('eps0' if s + t == v else 'eps!=0'))] = eps_stat.get((('pure' if pure else 'notpure'), ('eps0' if s + t == v else 'eps!=0')), 0) + 1
                            if nz and not free:
                                diag[(ppnz, ggnz, skew)] = diag.get((ppnz, ggnz, skew), 0) + 1
                            if nz and free and pure:
                                pure_free[0] += 1
                                ph_key = (s == v, t == 0, d > 0, 'eps0' if s + t == v else 'eps!=0')
                                phase_tally[ph_key] = phase_tally.get(ph_key, 0) + 1
                            if nz and not free and pure:
                                pure_bad.append((sorted(J), (r, v), (s, t), w, p, g))
                            key2 = (('free' if free else 'dep'), ('d>0' if d > 0 else 'd<0'), 'nonzero' if nz else 'zero')
                            act_stats[key2] = act_stats.get(key2, 0) + 1
                            if nz and not free:
                                active_bad.append((sorted(J), (r, v), (s, t), w, p, g))
print("admissible pairs by (closed/open, ratio free/dep, sign of delta):")
for k, v_ in sorted(stats.items()):
    print("  ", k, v_)
print("sampled PG entry at admissible (p,g), by ratio/sign/entry (2 samples each):")
for k, v_ in sorted(act_stats.items()):
    print("  ", k, v_)
print("nonzero PG entry, letter-FREE ratio, pure PG and skew sample:", pure_free[0])
print("nonzero PG entry, letter-dependent ratio, pure PG and skew sample:", len(pure_bad))
for x in pure_bad[:3]:
    print("PURE", x)
print("closed AND letter-dependent AND admissible: instances", len(closed_bad))
print("letter-dependent-ratio samples (closed or open) with a nonzero sampled PG entry:", len(active_bad))
for x in closed_bad[:3]:
    print(x)
for x in active_bad[:3]:
    print("ACTIVE", x)

assert not closed_bad and not pure_bad, (len(closed_bad), len(pure_bad))
print("letter-dependent nonzero-entry samples by (PP nonzero, GG nonzero, skew):", diag)
print("letter-free pure-PG skew nonzero samples by (s==v, t==0, delta>0):", phase_tally)
print("nonzero sampled PG entry at admissible positions, by (pure PG skew sample, eps=0):", eps_stat)
