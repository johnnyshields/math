r"""Order-one left record of J (case (a)) with a returned shift: the column-0 defect form.

Previous docstring follows.

Dual data as in check_opposite_duality_entries.py: flags (X^dag, Y^dag), phases swapped to (S, T) = (t, s),
point G^dag'_a = (-1)^(a-s) P'_a / R_0, P^dag'_a = (-1)^(a-s) G'_a / R_0, G^dag'_s = 1.  For the reader's
native lists B0 = (X^dag_W - {S}) u Bm, C0 = (Y^dag_W - {T}) u Cm, left record L = H_{S-C0} D^{-1}, the
script compares, with cf the left coframe of J^dag (left null vector of the Jacobi-Trudi matrix of
(X^dag, Y^dag) on the columns other than 0, cf_N = 1):
  order one:   [u^1] L_b   vs  -cf_b / cf_{r+S}
  order zero:  [u^0] L_b   vs  -cf_{r+b} / cf_{r+S}   (b <= v)
and reports counts of agreement, classified by whether the erased column T is 0 and whether S, T are the
(0, v) contacts.  Asserts both agree whenever cf_{r+S} != 0, and that cf_{r+S} != 0 in every instance.
"""
import random
import sys
from fractions import Fraction as Fr

import check_first_matrix as cfm
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 6
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rng = random.Random(23)


class Mk:
    def __init__(self, r, v, s, t):
        self.period, self.width, self.ph = r, v, (s, t)
        self.lower = True


cfm.betas = lambda J: J
cfm.phases = lambda mk: mk.ph


def nullcf(h, Xd, Yd):
    n = len(Xd) - 1
    f = lambda k: h[k] if 0 <= k < len(h) else Fr(0)
    A = [[f(Xd[i] - Yd[j]) for j in range(n)] for i in range(n + 1)]
    # unknown cf_1..cf_n: sum_{i>=1} cf_i A[i][j] = -A[0][j]
    M = [[A[i + 1][j] for i in range(n)] + [-A[0][j]] for j in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                M[i] = [a - M[i][c] * b for a, b in zip(M[i], M[c])]
    cf = {Xd[0]: Fr(1)}
    for i in range(n):
        cf[Xd[i + 1]] = M[i][n]
    return cf


EXTRA = {}


def moments_full(X, Y, mk, base, K):
    s, t = mk.ph
    r = mk.period
    G = {j: (Fr(1) if j == t else base['G', j]) for j in Y}
    P = {i: base['P', i] for i in range(1, X[0]) if i not in X}
    P[s] = base['R0']
    for j in (1, 2):
        P[s + j * r] = P.get(s + j * r, Fr(0)) + EXTRA.get(j, Fr(0))
    m = [Fr(1)]
    for k in range(1, K):
        m.append((P.get(k, 0) - sum(G.get(j, 0) * m[k - j] for j in range(1, k + 1))) / G[0])
    return m


def lists_and_records(X, Y, mk, base, K):
    r, v = mk.period, mk.width
    s, t = mk.ph
    N = X[0]
    h = moments_full(X, Y, mk, base, K)
    XW = sorted(x - r for x in X if x >= r)
    Bm = sorted(x for x in X if v < x < r)
    YW = sorted(y for y in Y if y <= v)
    Cm = sorted(y for y in Y if v < y < r)
    B0 = sorted((set(XW) - {s}) | set(Bm))
    C0 = sorted((set(YW) - {t}) | set(Cm))
    if len(B0) != len(C0):
        return None
    m = len(B0)
    if m == 0:
        return None
    Hm = lambda mm, n: h[n * r + mm] if 0 <= n * r + mm < K else Fr(0)
    D0 = [[Hm(b - c, 0) for c in C0] for b in B0]
    D1 = [[Hm(b - c, 1) for c in C0] for b in B0]
    D0i = cfm.solve(D0, [[Fr(int(i == j)) for j in range(m)] for i in range(m)])
    if D0i is None:
        return None
    L0 = cfm.mm([[Hm(s - c, 0) for c in C0]], D0i)[0]
    t1 = cfm.mm([L0], D1)[0]
    L1 = cfm.mm([[Hm(s - c, 1) - x for c, x in zip(C0, t1)]], D0i)[0]
    return h, B0, L0, L1


def inverse(A):
    n = len(A)
    return cfm.solve(A, [[Fr(int(i == j)) for j in range(n)] for i in range(n)])


def main():
    EXTRA[1] = Fr(3, 7)
    EXTRA[2] = Fr(-2, 5)
    inst = ok = nz = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(D)
            N = X[0]
            base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in range(1, N) if i not in X}
            base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
            base['G', t] = Fr(1)
            base['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
            K = 2 * r + N + 6
            res = lists_and_records(X, Y, Mk(r, v, s, t), base, K)
            if res is None:
                continue
            h, B0, L0, L1 = res
            cf = nullcf(h, X, Y)
            if cf is None or cf.get(r + s, Fr(0)) == 0:
                continue
            hh = lambda k: h[k] if 0 <= k < len(h) else Fr(0)
            XW = sorted(x - r for x in X if x >= r)
            YW = sorted(y for y in Y if y <= v)
            Cm = sorted(y for y in Y if v < y < r)
            C0 = sorted((set(YW) - {t}) | set(Cm))
            D0 = [[hh(b - c) for c in C0] for b in B0]
            Di = inverse(D0)
            if Di is None:
                continue
            Dcol = sum(cf[x] * hh(x) for x in X)
            kap = -1 / cf[r + s]
            inst += 1
            nz += Dcol != 0
            for i, b in enumerate(B0):
                pred = -cf.get(b, Fr(0)) / cf[r + s] - kap * sum(
                    (Dcol if c == 0 else 0) * Di[ci][i] for ci, c in enumerate(C0))
                assert L1[i] == pred, ('defect form fails', sorted(X), sorted(Y), r, v, s, t, b)
                ok += 1
    print('instances', inst, 'with nonzero column-0 defect', nz, 'entries checked', ok)
    assert inst > 0
    print('PASS')


if __name__ == '__main__':
    main()
