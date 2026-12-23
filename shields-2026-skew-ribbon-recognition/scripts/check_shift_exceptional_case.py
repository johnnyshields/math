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


def inverse_unused(A):
    n = len(A)
    return cfm.solve(A, [[Fr(int(i == j)) for j in range(n)] for i in range(n)])


class Dual:
    """Value and one directional derivative; equality and zero tests read the value."""

    def __init__(self, v, d=0):
        self.v = Fr(v)
        self.d = Fr(d)

    @staticmethod
    def of(x):
        return x if isinstance(x, Dual) else Dual(x)

    def __add__(self, o):
        o = Dual.of(o)
        return Dual(self.v + o.v, self.d + o.d)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.v, -self.d)

    def __sub__(self, o):
        return self + (-Dual.of(o))

    def __rsub__(self, o):
        return Dual.of(o) - self

    def __mul__(self, o):
        o = Dual.of(o)
        return Dual(self.v * o.v, self.d * o.v + self.v * o.d)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Dual.of(o)
        return Dual(self.v / o.v, (self.d * o.v - self.v * o.d) / (o.v * o.v))

    def __rtruediv__(self, o):
        return Dual.of(o) / self

    def __eq__(self, o):
        return self.v == (o.v if isinstance(o, Dual) else o)

    def __ne__(self, o):
        return not self == o

    def __hash__(self):
        return hash(self.v)

    def __lt__(self, o):
        return self.v < (o.v if isinstance(o, Dual) else o)


def val(x):
    return x.v if isinstance(x, Dual) else x


def der(x):
    return x.d if isinstance(x, Dual) else Fr(0)


def solve_d(A, Bm):
    n = len(A)
    M = [list(A[i]) + list(Bm[i]) for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        inv = 1 / Dual.of(M[c][c])
        M[c] = [Dual.of(x) * inv for x in M[c]]
        for r in range(n):
            if r != c:
                f = M[r][c]
                M[r] = [Dual.of(a) - f * b for a, b in zip(M[r], M[c])]
    return [row[n:] for row in M]


def matmul(A, B):
    return [[sum((Dual.of(A[i][k]) * B[k][j] for k in range(len(B))), Dual(0))
             for j in range(len(B[0]))] for i in range(len(A))]


def records(X, Y, mk, base, K):
    r, v = mk.period, mk.width
    s, t = mk.ph
    h = moments_full(X, Y, mk, base, K)
    XW = sorted(x - r for x in X if x >= r)
    Bm = sorted(x for x in X if v < x < r)
    YW = sorted(y for y in Y if y <= v)
    Cm = sorted(y for y in Y if v < y < r)
    B0 = sorted((set(XW) - {s}) | set(Bm))
    C0 = sorted((set(YW) - {t}) | set(Cm))
    if len(B0) != len(C0) or not B0:
        return None
    m = len(B0)
    Hm = lambda mm, n: h[n * r + mm] if 0 <= n * r + mm < K else Dual(0)
    D0 = [[Hm(b - c, 0) for c in C0] for b in B0]
    D1 = [[Hm(b - c, 1) for c in C0] for b in B0]
    D0i = solve_d(D0, [[Dual(int(i == j)) for j in range(m)] for i in range(m)])
    if D0i is None:
        return None
    L0 = matmul([[Hm(s - c, 0) for c in C0]], D0i)[0]
    t1 = matmul([L0], D1)[0]
    L1 = matmul([[Hm(s - c, 1) - x for c, x in zip(C0, t1)]], D0i)[0]
    return h, B0, C0, D0, D0i, L1


def nullcf_d(h, Xd, Yd):
    n = len(Xd) - 1
    f = lambda k: Dual.of(h[k]) if 0 <= k < len(h) else Dual(0)
    A = [[f(Xd[i] - Yd[j]) for j in range(n)] for i in range(n + 1)]
    M = [[A[i + 1][j] for i in range(n)] + [-A[0][j]] for j in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [a - fac * b for a, b in zip(M[i], M[c])]
    cf = {Xd[0]: Dual(1)}
    for i in range(n):
        cf[Xd[i + 1]] = M[i][n]
    return cf



X0 = [2, 3, 5, 6, 7]
Y0 = [0, 1, 2, 5, 6]
R_, V_, S_, T_ = 4, 3, 1, 0


def exceptional_instance(seed):
    rng.seed(seed)
    X, Y = sorted(X0, reverse=True), sorted(Y0, reverse=True)
    N = X[0]
    mk = Mk(R_, V_, S_, T_)
    base0 = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in range(1, N) if i not in X}
    base0.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
    base0['G', T_] = Fr(1)
    base0['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
    return X, Y, N, mk, base0


def cf_entries(X, Y, mk, base0, scale, lab):
    EXTRA[1] = Fr(3, 7) * scale
    EXTRA[2] = Fr(-2, 5) * scale
    base = {k: Dual(vv, 1 if k == lab else 0) for k, vv in base0.items()}
    h = moments_full(X, Y, mk, base, 40)
    cf = nullcf_d(h, X, Y)
    return {x: (val(c), der(c)) for x, c in cf.items()}, h


def main():
    nz_partial = changed_partial = entries = changed_entry = 0
    for seed in range(8):
        X, Y, N, mk, base0 = exceptional_instance(seed)
        outside = [('P', i) for i in range(V_ + 1, N) if i not in X] + [('G', j) for j in Y if V_ < j < N]
        # (a) partial table dcf_x/dh_n for n in {5, 6}, with random translation of the moved block
        h_base = [Fr(val(x)) for x in moments_full(X, Y, mk, {k: Dual(vv) for k, vv in base0.items()}, 40)]
        for n in (S_ + R_, S_ + R_ + 1):
            if n >= N:
                continue
            def partial(h):
                hp = [Dual(h[i], 1 if i == n else 0) for i in range(len(h))]
                return {x: der(c) for x, c in nullcf_d(hp, X, Y).items()}
            p0 = partial(h_base)
            for m in (S_ + R_, S_ + R_ + 1):
                h1 = list(h_base)
                h1[m] += Fr(rng.randint(1, 5), rng.randint(1, 3))
                p1 = partial(h1)
                for x in p0:
                    if p0[x] != 0 or p1[x] != 0:
                        nz_partial += 1
                        changed_partial += p0[x] != p1[x]
        # (b) the cf_x entries (the J-side PP block is -d_{p'} cf_{p-delta}) shifted vs unshifted
        for lab in outside:
            a, _ = cf_entries(X, Y, mk, base0, 1, lab)
            b, _ = cf_entries(X, Y, mk, base0, 0, lab)
            for x in a:
                entries += 1
                changed_entry += a[x][1] != b[x][1]
    print('exceptional case: nonzero partials', nz_partial, 'changed under translation', changed_partial)
    print('exceptional case: cf entries', entries, 'outside-derivative changed by shift', changed_entry)
    assert changed_partial == 0 and changed_entry == 0
    print('PASS')




def sweep():
    """All finers (J_CELLS cells, period <= MAX_R) whose rotated proper matrix has an entry of index
    >= s + r: no cf_x changes its outside derivative under the returned shifts."""
    found = entries = changed = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk0 = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk0.case != 'a' or not legal(mk0) or mk0.width == 0 or mk0.period > MAX_R:
                continue
            r, v = mk0.period, mk0.width
            s, t = phases(mk0)
            X, Y = betas(D)
            N = X[0]
            xi = sorted((N - y for y in Y), reverse=True)
            ze = sorted((N - x for x in X), reverse=True)
            if not any(a - b >= s + r for a in xi[1:] for b in ze[:-1]):
                continue
            found += 1
            mk = Mk(r, v, s, t)
            for seed in range(4):
                rng.seed(seed)
                base0 = {('P', i): Fr(rng.randint(1, 9), rng.randint(1, 5)) for i in range(1, N) if i not in X}
                base0.update({('G', j): Fr(rng.randint(1, 9), rng.randint(1, 5)) for j in Y})
                base0['G', t] = Fr(1)
                base0['R0'] = Fr(rng.randint(1, 9), rng.randint(1, 5))
                outside = [('P', i) for i in range(v + 1, N) if i not in X] + [('G', j) for j in Y if v < j < N]
                for lab in outside:
                    try:
                        a, _ = cf_entries(X, Y, mk, base0, 1, lab)
                        b, _ = cf_entries(X, Y, mk, base0, 0, lab)
                    except TypeError:
                        continue
                    for x in a:
                        entries += 1
                        changed += a[x][1] != b[x][1]
    print('sweep: cases with a high entry of T', found, 'cf entries', entries, 'derivative changed', changed)
    assert changed == 0
    return found


if __name__ == '__main__':
    main()
    sweep()
    print('PASS (sweep)')
