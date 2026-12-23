"""Test of the implication CurrentEq => (X_J = X_{J*} and Y_J = Y_{J*}) at a landing.

For every ordinary lower mark of every connected J up to a cell bound, and every ordered pair
(V, V') of distinct profiles of span M with equal skew Schur function (numeric point, exact
rationals), the raised traces T_Q(V o J) and T_Q(V' o J) are compared at Q = N_E - w for each
narrow w < v.  The script reports, by whether J equals its own half-turn as flag lists, how many
(J, mark, w) have the current equality for every pair, for some pair, and for no pair.
Plain Fractions, no sympy.  Usage: check_current_selfreflecting.py [M max_cells]; defaults 4 7.
"""
import sys, os, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from collections import defaultdict
from _gluing_common import legal, rotated_mark, compose, from_profile
from check_two_copy_flags import betas, diagrams, marks, phases

random.seed(7)


def det(m):
    n = len(m)
    if n == 0:
        return Fr(1)
    a = [row[:] for row in m]
    d = Fr(1)
    for i in range(n):
        p = next((k for k in range(i, n) if a[k][i] != 0), None)
        if p is None:
            return Fr(0)
        if p != i:
            a[i], a[p] = a[p], a[i]
            d = -d
        d *= a[i][i]
        for k in range(i + 1, n):
            f = a[k][i] / a[i][i]
            for c in range(i, n):
                a[k][c] -= f * a[i][c]
    return d


def profs_rg(M):
    out = []
    for n1 in range(1, M + 1):
        for r in itertools.product(range(1, M + 1), repeat=n1):
            n = n1 - 1
            for g in itertools.product(*[range(0, min(r[i], r[i + 1])) for i in range(n)]):
                zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
                xi = [zeta[i] + r[i] for i in range(n + 1)]
                if xi[0] == M:
                    out.append(((tuple(xi), tuple(zeta)), (list(r), list(g))))
    return out


hv = {k: Fr(random.randint(2, 99), random.randint(1, 13)) for k in range(-80, 120)}


def H(k):
    return Fr(0) if k < 0 else (Fr(1) if k == 0 else hv[k])


def schur_num(p):
    xi, ze = p
    return det([[H(x - z) for z in ze] for x in xi])


def rtrace(xi, ze, Q):
    n = len(xi)
    tot = Fr(0)
    for i in range(n):
        for j in range(n):
            rows = [a for a in range(n) if a != i]
            cols = [b for b in range(n) if b != j]
            mi = det([[H(xi[a] - ze[b]) for b in cols] for a in rows])
            tot += (-1) ** (i + j) * mi * H(xi[i] - ze[j] + Q)
    return tot


def main():
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    maxc = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    groups = defaultdict(list)
    for p, rg in profs_rg(M):
        groups[schur_num(p)].append((p, rg))
    pairs = [(a, b) for g in groups.values() for a in g for b in g if a != b]
    print('M', M, 'coequal ordered pairs', len(pairs))
    stat = defaultdict(int)
    for J in diagrams(maxc):
        for mk in marks(J):
            if not mk.lower or mk.case != 'a' or not legal(mk):
                continue
            X, Y = betas(J)
            v = mk.width
            rm = rotated_mark(mk)
            selfflag = (betas(rm.inner) == (X, Y))
            for w in range(0, v):
                row = []
                for (pa, rga), (pb, rgb) in pairs:
                    E = compose(from_profile(*rga), mk)
                    U = compose(from_profile(*rgb), mk)
                    xE, zE = betas(E)
                    xU, zU = betas(U)
                    Q = max(xE) - w
                    row.append(rtrace(xE, zE, Q) == rtrace(xU, zU, Q))
                key = ('J=J* as flags' if selfflag else 'J!=J* as flags',
                       'all pairs' if all(row) else ('some pairs' if any(row) else 'no pair'))
                stat[key] += 1
    for k in sorted(stat):
        print(k, stat[k])
    # the implication: every (J, mark, w) with a pair satisfying the current equality is self-flag
    bad = [k for k in stat if k[0] == 'J!=J* as flags' and k[1] != 'no pair']
    assert not bad, bad
    print('IMPLICATION HOLDS ON THE BOX')


main()
