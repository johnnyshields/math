"""Schur expansions of the four cell splices of a coequal non-translate pair (V, V'):
A = s_{V<|CELL}, B = s_{CELL<|V}, and the same for V'.  Reports, for each pair, the
dominance-maximal Schur term at which A - B differs from A' - B'.  Pure Python (no sympy)."""
import itertools, sys
from collections import Counter
from functools import lru_cache

MAXCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
MAXROWS = 4

def profiles(nrows, maxcells):
    for r in itertools.product(range(1, maxcells + 1), repeat=nrows):
        if sum(r) > maxcells:
            continue
        rng = [range(0, min(r[i], r[i + 1])) for i in range(nrows - 1)]
        for g in itertools.product(*rng):
            yield r, g

def beta(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    xi = [zeta[i] + r[i] for i in range(n + 1)]
    return xi, zeta

def shape(X, Y):
    X = sorted(X, reverse=True); Y = sorted(Y, reverse=True)
    n = len(X)
    lam = [X[i] + i for i in range(n)]
    mu = [Y[i] + i for i in range(n)]
    return tuple(lam), tuple(mu)

@lru_cache(maxsize=None)
def schur_expansion(lam, mu):
    """Coefficients of s_nu in s_{lam/mu}, by Littlewood-Richardson fillings."""
    cells = []
    for i in range(len(lam)):
        for j in range(lam[i] - 1, mu[i] - 1, -1):   # reading order: rows top-down, right-left
            cells.append((i, j))
    total = len(cells)
    res = Counter()
    fill = {}
    cnt = [0] * (total + 2)
    def rec(t):
        if t == total:
            nu = tuple(c for c in cnt[1:] if c > 0)
            res[nu] += 1
            return
        i, j = cells[t]
        lo = 1
        hi = total
        if (i, j + 1) in fill:      # row weakly increasing to the right: entry <= right neighbor
            hi = fill[(i, j + 1)]
        if (i - 1, j) in fill:      # column strictly increasing downward
            lo = fill[(i - 1, j)] + 1
        for v in range(lo, hi + 1):
            if v > 1 and cnt[v - 1] <= cnt[v]:
                continue
            fill[(i, j)] = v; cnt[v] += 1
            rec(t + 1)
            cnt[v] -= 1; del fill[(i, j)]
    rec(0)
    return dict(res)

def splices(xi, zeta):
    M = xi[0]
    X1 = [1 + x for x in xi]; Y1 = [1 + y for y in zeta if y != 0] + [0]
    X2 = [M + 1] + [x for x in xi if x != M]; Y2 = list(zeta)
    return schur_expansion(*shape(X1, Y1)), schur_expansion(*shape(X2, Y2))

def run():
    groups = {}
    for nr in range(2, MAXROWS + 1):
        for r, g in profiles(nr, MAXCELLS):
            xi, zeta = beta(r, g)
            M = xi[0]
            if M < 3:
                continue
            sch = schur_expansion(*shape(xi, zeta))
            key = (M, tuple(sorted(sch.items())))
            groups.setdefault(key, []).append((r, g, xi, zeta))
    npairs = 0
    stats = Counter()
    for key, lst in sorted(groups.items()):
        if len(lst) < 2:
            continue
        data = [(p, splices(p[2], p[3])) for p in lst]
        for (p, (A, B)), (q, (A2, B2)) in itertools.combinations(data, 2):
            npairs += 1
            diff = Counter()
            for nu, c in A.items(): diff[nu] += c
            for nu, c in B.items(): diff[nu] -= c
            for nu, c in A2.items(): diff[nu] -= c
            for nu, c in B2.items(): diff[nu] += c
            diff = {k: v for k, v in diff.items() if v}
            assert diff, ("four-term identity holds", p[:2], q[:2])
            top = max(diff)  # lexicographic maximum
            stats[(diff[top])] += 1
            print(p[:2], q[:2], "lexmax diff term", top, diff[top], "nterms", len(diff))
    print("pairs", npairs, "lexmax coefficient histogram", dict(stats))

run()
