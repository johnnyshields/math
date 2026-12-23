"""Does `CurrentEq` transfer along the antitranspose?

Statement tested (what `CurrentEq (L.anti)` needs): for connected profiles P, P' of the same span
and equal Schur functions, T_Q(P) = T_Q(P') implies T_Q(P^dag) = T_Q(P'^dag), where
T_Q = tr(adj(A) K_Q), A = (h_{xi_i - zeta_j}), K_Q = (h_{Q + xi_i - zeta_j}), and P^dag has the flags
X^dag = ((0,N) \\ Y) + {N}, Y^dag = ((0,N) \\ X) + {0}.
Exact rational evaluation at several random points of (h_1, h_2, ...); profiles with at most 3 rows
and row lengths at most 3; Q = 0 .. N + 2.  A pass is evidence, not a proof.
"""
import itertools
import random
from fractions import Fraction

R = 3
HMAX = 40


def betas(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    xi = [zeta[i] + r[i] for i in range(n + 1)]
    return xi, zeta


def profiles(maxrows):
    for rows in range(1, maxrows + 1):
        for r in itertools.product(range(1, R + 1), repeat=rows):
            ranges = [range(0, min(r[j], r[j + 1])) for j in range(rows - 1)]
            for g in itertools.product(*ranges):
                yield list(r), list(g)


def det(M):
    n = len(M)
    M = [row[:] for row in M]
    d = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            for j in range(c, n):
                M[i][j] -= f * M[c][j]
    return d


def trace_q(h, xi, zeta, Q):
    """tr(adj(A) K) = coefficient of t in det(A + tK), by interpolation on t = 0..n."""
    n = len(xi)
    f = lambda k: h[k] if 0 <= k < HMAX else Fraction(0)
    A = [[f(xi[i] - zeta[j]) for j in range(n)] for i in range(n)]
    K = [[f(Q + xi[i] - zeta[j]) for j in range(n)] for i in range(n)]
    ts = list(range(n + 1))
    vals = [det([[A[i][j] + t * K[i][j] for j in range(n)] for i in range(n)]) for t in ts]
    tot = Fraction(0)
    for a, ta in enumerate(ts):
        w = Fraction(0)
        for b in ts:
            if b == ta:
                continue
            prod = Fraction(1)
            for c in ts:
                if c != ta and c != b:
                    prod *= Fraction(0 - c, ta - c)
            w += prod / (ta - b)
        tot += vals[a] * w
    return tot


hs = []
for sd in (1, 2, 3):
    rnd = random.Random(sd)
    hs.append([Fraction(1)] + [Fraction(rnd.randint(-6, 6), rnd.randint(1, 5))
                               for _ in range(1, HMAX)])

data = []
for r, g in profiles(3):
    xi, zeta = betas(r, g)
    N = xi[0]
    X, Y = set(xi), set(zeta)
    Xd = sorted(({k for k in range(1, N) if k not in Y} | {N}), reverse=True)
    Yd = sorted(({k for k in range(1, N) if k not in X} | {0}), reverse=True)
    if len(Xd) != len(Yd):
        continue
    schur = tuple(det([[h[xi[i] - zeta[j]] if xi[i] - zeta[j] >= 0 else Fraction(0)
                        for j in range(len(xi))] for i in range(len(xi))]) for h in hs)
    data.append((N, r, g, xi, zeta, Xd, Yd, schur))

pairs = checked = bad = 0
by = {}
for d in data:
    by.setdefault((d[0], d[7]), []).append(d)
for (N, sc), grp in by.items():
    for a, b in itertools.combinations(grp, 2):
        pairs += 1
        for Q in range(0, N + 3):
            ta = tuple(trace_q(h, a[3], a[4], Q) for h in hs)
            tb = tuple(trace_q(h, b[3], b[4], Q) for h in hs)
            if ta != tb:
                continue
            checked += 1
            da = tuple(trace_q(h, a[5], a[6], Q) for h in hs)
            db = tuple(trace_q(h, b[5], b[6], Q) for h in hs)
            if da != db:
                bad += 1
                if bad <= 5:
                    print("FAIL", a[1], a[2], b[1], b[2], "Q", Q)
print("equal-Schur pairs", pairs, "equal-trace instances", checked, "bad", bad)
assert bad == 0
print("PASS")
