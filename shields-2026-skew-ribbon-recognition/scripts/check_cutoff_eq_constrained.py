r"""`CutoffEq` at base-chart coordinates constrained by the row values (ph:gradient).

As `check_cutoff_eq_same_chart.py`, but the coordinates of the wave-free chart are not generic:
for each configuration (J, w) they are solved (brute force modulo the small prime 1009) so that
the row-value relations of `ph:row-value` hold (configurations violating the necessary flag
conditions of an actual upper, `flags_ok`, are skipped),
    T_0 = -G'_delta,   T_1 = -G'_{r+delta},
with G'_z = the coefficient of z^z in the chart denominator.  The first relation depends only on the
low coordinates and is solved for one of them (the denominator coordinate at delta when delta is a
column, else another low coordinate); the second is solved for one outside coordinate.  The same
constrained point is then used for the half-turn controls, the four non-half pairs and a
non-coequal control (the coordinates do not depend on the pair).  Reported: the number of
configurations with a constrained point, and per class the equations tested and holding.  Modulo a
small prime a failing equation is never a false failure; a passing one is false with probability
about 1/1009 each.
"""
import random
import sys

from _gluing_common import empty_mark, intersection_mark, legal
from check_activation_current import diagrams
from check_nonhalf_splice_counterexample import PAIRS, beta

P = 1009


def inv(a):
    return pow(a % P, P - 2, P)

from check_two_copy_flags import betas, phases

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
CONTROLS = [((2, 3, 2), (1, 0)), ((1, 2, 3), (0, 1)), ((2, 3, 3), (1, 1))]
NONCOEQUAL = [(((2, 3, 2), (1, 0)), ((2, 2, 3), (1, 0))), (((2, 3, 3), (1, 1)), ((3, 2, 3), (1, 1)))]
random.seed(2026)
FILTER = False


class D:
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a, self.b = a % P, b % P

    def __add__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return D(o) - self

    def __neg__(self):
        return D(-self.a, -self.b)

    def __mul__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.a * o.a, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def inv(self):
        ia = inv(self.a)
        return D(ia, -self.b * ia * ia)


ZERO = D(0)


def marks(E):
    yield empty_mark(E)
    for cell in E:
        try:
            yield intersection_mark(E, cell)
        except AssertionError:
            continue


def smul(a, b, n):
    out = [D(0) for _ in range(n)]
    for i, x in enumerate(a[:n]):
        for j, y in enumerate(b[:n - i]):
            out[i + j] = out[i + j] + x * y
    return out


def sinv(a, n):
    out = [D(0) for _ in range(n)]
    ia = a[0].inv()
    out[0] = ia
    for m in range(1, n):
        acc = D(0)
        for i in range(1, m + 1):
            acc = acc + a[i] * out[m - i]
        out[m] = -(ia * acc)
    return out


def minv(m):
    n = len(m)
    a = [row[:] + [D(1 if i == j else 0) for j in range(n)] for i, row in enumerate(m)]
    for c in range(n):
        p = next(i for i in range(c, n) if a[i][c].a)
        a[c], a[p] = a[p], a[c]
        iv = a[c][c].inv()
        a[c] = [x * iv for x in a[c]]
        for i in range(n):
            if i != c and (a[i][c].a or a[i][c].b):
                f = a[i][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[c])]
    return [row[n:] for row in a]


def det_int(m):
    n = len(m)
    m = [row[:] for row in m]
    d = 1
    for c in range(n):
        piv = next((i for i in range(c, n) if m[i][c] % P), None)
        if piv is None:
            return 0
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            d = -d
        d = d * m[c][c] % P
        iv = inv(m[c][c])
        for i in range(c + 1, n):
            f = m[i][c] * iv % P
            if f:
                for j in range(c, n):
                    m[i][j] = (m[i][j] - f * m[c][j]) % P
    return d % P


def adj_int(xs, ys, m, j, k):
    if j not in xs or k not in ys:
        return 0
    i, l = xs.index(j), ys.index(k)
    sub = [[m[a][b] for b in range(len(m)) if b != l] for a in range(len(m)) if a != i]
    return ((-1) ** (i + l)) * det_int(sub) % P if len(m) > 1 else 1


def chart(X, Y, r, v, M, coords, R, deriv):
    """Alphabet h (dual numbers); coords maps ('p'|'g'|'lp'|'lg', position) -> value."""
    N = X[0]
    top = M * r + N + 2
    xs, ys = set(X), set(Y)
    Pc = [D(0) for _ in range(top)]
    for k in range(v + 1):
        if k not in xs:
            Pc[k] = D(coords[('lp', k)])
    for p in range(v + 1, N):
        if p not in xs:
            Pc[p] = D(coords[('p', p)])
    for j in range(1, M + 1):
        Pc[v + j * r] = Pc[v + j * r] + D(R[j])
    Gc = [D(0) for _ in range(top)]
    Gc[0] = D(1)
    for k in range(1, N):
        if k in ys:
            Gc[k] = D(coords[('lg' if k <= v else 'g', k)])
    if deriv is not None:
        kind, pos = deriv
        tgt = Pc if kind == 'p' else Gc
        tgt[pos] = tgt[pos] + D(0, 1)
    return smul(Pc, sinv(Gc, top), top), top


def responses(h, top, X, Y, r, v, M, w):
    B0 = sorted(x for x in X if 0 < x < r)
    C0 = sorted(y for y in Y if 0 <= y < r and y != 0)
    num = M + 3
    k = len(B0)

    def resp(d):
        return [h[d + n * r] if 0 <= d + n * r < top else D(0) for n in range(num)]
    Dm = [[resp(B0[b] - C0[c]) for c in range(k)] for b in range(k)]
    D0i = minv([[Dm[b][c][0] for c in range(k)] for b in range(k)])
    rhs = [resp(v - C0[c]) for c in range(k)]
    Lrec = []
    for n in range(num):
        vec = []
        for c in range(k):
            acc = rhs[c][n]
            for m in range(n):
                for b in range(k):
                    acc = acc - Lrec[m][b] * Dm[b][c][n - m]
            vec.append(acc)
        row = []
        for b in range(k):
            s_ = D(0)
            for c in range(k):
                s_ = s_ + vec[c] * D0i[c][b]
            row.append(s_)
        Lrec.append(row)
    return B0, C0, Lrec, resp, num


def lam(B0, Lrec, num, r, v, b):
    """Lambda_b as a series (list of duals), b an integer."""
    if b < 0:
        return [D(0) for _ in range(num)]
    q, m = divmod(b, r)
    base = [D(0) for _ in range(num)]
    if m == v:
        base[0] = D(-1)
    elif m in B0:
        i = B0.index(m)
        base = [Lrec[n][i] for n in range(num)]
    return [D(0)] * q + base[:num - q] if q < num else [D(0) for _ in range(num)]


def theta(B0, Lrec, resp, num, v, d):
    out = resp(v - d)
    for i, bv in enumerate(B0):
        hb = resp(bv - d)
        prod = smul([Lrec[n][i] for n in range(num)], hb, num)
        out = [x - y for x, y in zip(out, prod)]
    return out


def make_point(X, Y, r, v, M):
    """Random coordinates of the wave-free chart: (coords, R, rho)."""
    xs, ys = set(X), set(Y)
    N = X[0]
    rho = random.randrange(1, P)
    R = [rho] + [random.randrange(1, P) for _ in range(3 * M)]
    coords = {}
    for k in range(v + 1):
        if k not in xs:
            coords[('lp', k)] = rho if k == v else random.randrange(1, P)
    for p in range(v + 1, N):
        if p not in xs:
            coords[('p', p)] = random.randrange(1, P)
    for k in range(1, N):
        if k in ys:
            coords[('lg' if k <= v else 'g', k)] = random.randrange(1, P)
    return coords, R, rho


def tvec(X, Y, r, v, M, coords, R, w):
    h, top = chart(X, Y, r, v, M, coords, R, None)
    B0, C0, Lrec, resp, num = responses(h, top, X, Y, r, v, M, w)
    if len(B0) != len(C0) or w not in B0:
        return None
    bi = B0.index(w)
    return [Lrec[n][bi].a for n in range(M + 1)]


def solve_point(X, Y, r, v, M, w):
    """A point of the chart with T_0 = -G'_delta and T_1 = -G'_{r+delta}, or None."""
    xs, ys = set(X), set(Y)
    N = X[0]
    delta = v - w
    coords, R, rho = make_point(X, Y, r, v, M)
    if tvec(X, Y, r, v, M, coords, R, w) is None:
        return None
    # first relation
    if delta in ys:
        key1, tgt1 = ('lg', delta), ('lg', delta)
    else:
        cand = [k for k in coords if k[0] == 'lg'] + [k for k in coords if k[0] == 'lp' and k[1] < v]
        if not cand:
            return None
        key1, tgt1 = cand[0], None
    found = False
    for val in range(1, P):
        coords[key1] = val
        T = tvec(X, Y, r, v, M, coords, R, w)
        want = (-(coords[tgt1]) if tgt1 else 0) % P
        if T[0] % P == want:
            found = True
            break
    if not found:
        return None
    # second relation
    z = r + delta
    if v < z < N and z in ys:
        key2, tgt2 = ('g', z), ('g', z)
    else:
        cand = [k for k in coords if k[0] in ('p', 'g')]
        if not cand:
            T = tvec(X, Y, r, v, M, coords, R, w)
            return (coords, R, rho) if T[1] % P == 0 else None
        key2, tgt2 = cand[0], None
    found = False
    for val in range(1, P):
        coords[key2] = val
        T = tvec(X, Y, r, v, M, coords, R, w)
        want = (-(coords[tgt2]) if tgt2 else 0) % P
        if T[1] % P == want:
            found = True
            break
    return (coords, R, rho) if found else None


def equations(a_pair, b_pair, X, Y, r, v, w, pt):
    xa, ya = beta(list(a_pair[0]), list(a_pair[1]))
    xb, yb = beta(list(b_pair[0]), list(b_pair[1]))
    M = xa[0]
    N = X[0]
    xs, ys = set(X), set(Y)
    if w not in xs:
        return None
    coords, R, rho = pt
    cm = lambda X_, Y_: [[R[X_[i] - Y_[j]] if X_[i] - Y_[j] >= 0 else 0 for j in range(len(Y_))]
                         for i in range(len(X_))]
    ma, mb = cm(xa, ya), cm(xb, yb)
    dA = {(j, k): (adj_int(xa, ya, ma, j, k) - adj_int(xb, yb, mb, j, k)) % P
          for j in range(M + 1) for k in range(M + 1)}

    def Jb(b):
        return sum(dA[j, k] * (((k < b) - (j > M - b)) % P) * R[j - k + b - 1]
                   for j in range(1, M + 1) for k in range(M) if j - k + b - 1 >= 1) % P
    delta = v - w
    ok = tot = 0
    outs = [('p', p) for p in range(v + 1, N) if p not in xs] + [('g', g) for g in range(v + 1, N) if g in ys]
    for o in outs:
        h, top = chart(X, Y, r, v, M, coords, R, o)
        B0, C0, Lrec, resp, num = responses(h, top, X, Y, r, v, M, w)
        if len(B0) != len(C0) or w not in B0:
            return None
        bi = B0.index(w)
        dT = [Lrec[n][bi].b for n in range(num)]
        if o[0] == 'p':
            F = lam(B0, Lrec, num, r, v, o[1] - delta)
        else:
            F = theta(B0, Lrec, resp, num, v, o[1] - delta)
        Fr = [x.a for x in F]
        for a in range(1, M + 1):
            s1 = 0
            for j in range(1, M + 1):
                for k in range(M):
                    n = j + a - k
                    wgt = ((k < a) - (M < j + a)) % P
                    if wgt and 0 <= n < num:
                        s1 += dA[j, k] * wgt * Fr[n]
            s2 = sum(dT[m] * Jb(a - m + 1) for m in range(a + 1))
            tot += 1
            ok += (s1 + s2) % P == 0
    return ok, tot


def flags_ok(X, Y, r, v, w):
    """Necessary flag conditions of an actual upper of width w: w in X iff delta in Y, the row mates
    (x in X, 0 < x < w gives r + delta + x in X) and the column mates (y in Y, delta < y < v gives
    y - delta in Y)."""
    xs, ys = set(X), set(Y)
    d = v - w
    return ((w in xs) == (d in ys)
            and all((r + d + x) in xs for x in xs if 0 < x < w)
            and all((y - d) in ys for y in ys if d < y < v))


def main():
    finers = []
    for J in diagrams(CELLS):
        X, Y = betas(J)
        for mu in marks(J):
            if mu.case == 'a' and mu.lower and legal(mu):
                v = mu.width
                if v >= 2 and phases(mu) == (v, 0):
                    finers.append((X, Y, mu.period, v))
    classes = {'half-turn controls': [(x, (x[0][::-1], x[1][::-1])) for x in CONTROLS],
               'non-half pairs': PAIRS, 'non-coequal control': NONCOEQUAL}
    cache = {}
    stats = {}
    for name, prs in classes.items():
        ok = tot = cfg = nosol = 0
        for a, b in prs:
            M = beta(list(a[0]), list(a[1]))[0][0]
            for X, Y, r, v in finers:
                for w in range(1, v):
                    if w not in set(X):
                        continue
                    if not flags_ok(X, Y, r, v, w):
                        continue
                    key = (tuple(X), tuple(Y), r, v, w, M)
                    if key not in cache:
                        cache[key] = solve_point(X, Y, r, v, M, w)
                    pt = cache[key]
                    if pt is None:
                        nosol += 1
                        continue
                    out = equations(a, b, X, Y, r, v, w, pt)
                    if out:
                        cfg += 1
                        ok += out[0]
                        tot += out[1]
        stats[name] = (cfg, tot, ok, nosol)
        print(name, ': constrained configurations', cfg, '; without a solution', nosol,
              '; CutoffEq tested', tot, '; holds', ok, flush=True)


if __name__ == '__main__':
    main()
