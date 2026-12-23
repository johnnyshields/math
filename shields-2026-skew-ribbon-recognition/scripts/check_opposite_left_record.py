r"""Order-zero and order-one left records of the dual finer J^dagger = antitranspose J (case (b) lists).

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


def lists_and_records(X, Y, mk, base, K):
    r, v = mk.period, mk.width
    s, t = mk.ph
    N = X[0]
    h = cfm._moments(X_Y := (X, Y), mk, base, K)
    XW = sorted(x - r for x in X if x >= r)
    Bm = sorted(x for x in X if v < x < r)
    YW = sorted(y for y in Y if y <= v)
    Cm = sorted(y for y in Y if v < y < r)
    B0 = sorted((set(XW) - {s}) | set(Bm))
    C0 = sorted((set(YW) - {t}) | set(Cm))
    if len(B0) != len(C0):
        return None
    m = len(B0)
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


def main():
    inst = 0
    st = {'one': [0, 0], 'zero': [0, 0]}
    cls = {}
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
            Xd = sorted(({k for k in range(1, N) if k not in Y} | {N}), reverse=True)
            Yd = sorted(({k for k in range(1, N) if k not in X} | {0}), reverse=True)
            if len(Xd) != len(Yd):
                continue
            base = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in range(1, N) if i not in X}
            base.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
            base['G', t] = Fr(1)
            R0 = Fr(rng.randint(1, 9), rng.randint(1, 5))
            base['R0'] = R0
            sg = lambda a: -1 if (a - s) % 2 else 1
            Pfull = {i: base['P', i] for i in range(1, N) if i not in X}
            Pfull[s] = R0
            Pfull[0] = base['G', 0]
            Gfull = {j: base['G', j] for j in Y}
            dual = {}
            for a in range(1, N):
                if a not in Xd:
                    dual['P', a] = sg(a) * Gfull.get(a, Fr(0)) / R0
            for a in Yd:
                dual['G', a] = sg(a) * Pfull.get(a, Fr(0)) / R0
            dual['G', s] = Fr(1)
            dual['R0'] = sg(t) * Gfull[t] / R0
            mk2 = Mk(r, v, t, s)
            K = 2 * r + N + 6
            res = lists_and_records(Xd, Yd, mk2, dual, K)
            if res is None:
                continue
            h, B0, L0, L1 = res
            cf = nullcf(h, Xd, Yd)
            if cf is None:
                continue
            S = t
            den = cf.get(r + S, Fr(0))
            key = ('T==0' if s == 0 else 'T!=0', 'S==0' if S == 0 else 'S!=0', 'den0' if den == 0 else 'denNZ')
            inst += 1
            for i, b in enumerate(B0):
                if den != 0:
                    ok1 = L1[i] == -cf.get(b, Fr(0)) / den
                    st['one'][0] += 1
                    st['one'][1] += ok1
                    c = cls.setdefault(('one',) + key, [0, 0])
                    c[0] += 1
                    c[1] += ok1
                    if b <= v:
                        ok0 = L0[i] == -cf.get(r + b, Fr(0)) / den
                        st['zero'][0] += 1
                        st['zero'][1] += ok0
                        c = cls.setdefault(('zero',) + key, [0, 0])
                        c[0] += 1
                        c[1] += ok0
    print('instances', inst, st)
    assert inst > 0 and st['one'][0] == st['one'][1] and st['zero'][0] == st['zero'][1]
    assert all(k[3] == 'denNZ' for k in cls), 'cf_{r+S} vanished'
    for k in sorted(cls):
        print(k, cls[k])
    print('PASS')


if __name__ == '__main__':
    main()
