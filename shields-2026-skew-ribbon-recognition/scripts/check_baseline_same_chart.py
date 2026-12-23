r"""The baseline identity on the base chart: the record vanishes above order one (ph:ordinary-baseline).

Lean `BaselineJ (landingArray L s) (landingR L) (landingRecord L s t r B0 C0 beta) M tau`:
    sum_{n=0..M} T_n * J_{M-n+1+tau}(dA, R) = 0,
J_b = sum_{j=1..M, k<M} dA(j,k) ([k<b] - [j>M-b]) R_{j-k+b-1} (R_l = 0 for l <= 0),
dA = A_V - A_V' the difference of the adjugate entries of the Jacobi-Trudi matrices with letters
h_0 = rho, h_n = R_n (1 <= n <= M), and T_n = [u^n] of the row record L_beta of the wave-free chart
(constructor below: P = sum_{k in lowP} x_k z^k + sum_{outside p} x_p z^p + sum_{j=1..M} R_j z^{s+jr},
the coordinate at k = s being rho; G = 1 + sum_{lowG} y_k z^k + sum_{outside g} y_g z^g; alphabet
h = P/G; L = H_{s - C0}(u) D(u)^{-1} on the native rows B0 = X_J cap (0, r) and columns
C0 = (Y_J cap [0, r)) minus {0}; contacts (s, t) = (v, 0), beta = w = v - delta, tau = 0), at random
coordinates modulo 2^61 - 1, for every ordinary finer (v, 0), v >= 2, of J with at most CELLS cells
and every 0 < w < v, for three half-turn controls and the four non-half pairs of
`check_firstsplice_nonhalf.py`.

Finding (asserted): in every case tested T_n = 0 for n >= 2 at generic coordinates, whatever the
pair, so BaselineJ holds because J_M = J_{M+1} = 0 (`jacobiForm_span`).  The identity is therefore
NOT a test of the same-chart reindexing of `ph:gradient`: it holds also for a pair that is not
coequal (the script reports that negative control).  The record T does not involve (V, V'), and the
content of the same-chart argument lies in the cutoff equations `CutoffEq` (the coordinate
derivatives of the wave equation), not in this scalar identity.
"""
import random
import sys

from _gluing_common import empty_mark, from_profile, intersection_mark, legal
from check_activation_current import diagrams
from check_nonhalf_splice_counterexample import PAIRS, P, absadj, beta, cmat, inv
from check_two_copy_flags import betas, phases

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 5
CONTROLS = [((2, 3, 2), (1, 0)), ((1, 2, 3), (0, 1)), ((2, 3, 3), (1, 1))]
random.seed(123)


def marks(E):
    yield empty_mark(E)
    for cell in E:
        try:
            yield intersection_mark(E, cell)
        except AssertionError:
            continue


def series_mul(a, b, n):
    out = [0] * n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[:n - i]):
                out[i + j] = (out[i + j] + x * y) % P
    return out


def series_inv(a, n):
    out = [0] * n
    out[0] = inv(a[0])
    for m in range(1, n):
        out[m] = (-inv(a[0]) * sum(a[i] * out[m - i] for i in range(1, m + 1))) % P
    return out


def mat_inv(m):
    n = len(m)
    a = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(m)]
    for c in range(n):
        p = next(i for i in range(c, n) if a[i][c] % P)
        a[c], a[p] = a[p], a[c]
        iv = inv(a[c][c])
        a[c] = [x * iv % P for x in a[c]]
        for i in range(n):
            if i != c and a[i][c]:
                f = a[i][c]
                a[i] = [(x - f * y) % P for x, y in zip(a[i], a[c])]
    return [row[n:] for row in a]


def record(X, Y, r, v, M, w, R, rho):
    """T_n, n = 0..M, of the row record at beta = w, or None if the fixed block is singular."""
    N = X[0]
    xs, ys = set(X), set(Y)
    num = M + 2
    top = M * r + N + 2
    Pc = [0] * top
    for k in range(v + 1):
        if k not in xs:
            Pc[k] = rho if k == v else random.randrange(1, P)
    for p in range(v + 1, N):
        if p not in xs:
            Pc[p] = random.randrange(1, P)
    for j in range(1, M + 1):
        Pc[v + j * r] = (Pc[v + j * r] + R[j]) % P
    Gc = [0] * top
    Gc[0] = 1
    for k in range(1, N):
        if k in ys:
            Gc[k] = random.randrange(1, P)
    h = series_mul(Pc, series_inv(Gc, top), top)
    B0 = sorted(x for x in X if 0 < x < r)
    C0 = sorted(y for y in Y if 0 <= y < r and y != 0)
    if len(B0) != len(C0) or not B0 or w not in B0:
        return None

    def resp(d):
        return [h[d + n * r] if 0 <= d + n * r < top else 0 for n in range(num)]
    k = len(B0)
    D = [[resp(B0[b] - C0[c]) for c in range(k)] for b in range(k)]
    D0 = [[D[b][c][0] for c in range(k)] for b in range(k)]
    try:
        D0i = mat_inv(D0)
    except StopIteration:
        return None
    rhs = [resp(v - C0[c]) for c in range(k)]
    Lrec = []
    for n in range(num):
        vec = []
        for c in range(k):
            acc = rhs[c][n]
            for m in range(n):
                for b in range(k):
                    acc -= Lrec[m][b] * D[b][c][n - m]
            vec.append(acc % P)
        Lrec.append([sum(vec[c] * D0i[c][b] for c in range(k)) % P for b in range(k)])
    bi = B0.index(w)
    return [Lrec[n][bi] for n in range(M + 1)]


def baseline(a, b, X, Y, r, v, w):
    xa, ya = beta(list(a[0]), list(a[1]))
    xb, yb = beta(list(b[0]), list(b[1]))
    M = xa[0]
    rho = random.randrange(1, P)
    R = [rho] + [random.randrange(1, P) for _ in range(3 * M)]
    T = record(X, Y, r, v, M, w, R, rho)
    if T is None:
        return None
    ma, mb = cmat(xa, ya, R), cmat(xb, yb, R)
    dA = {(j, k): (absadj(xa, ya, ma, j, k) - absadj(xb, yb, mb, j, k)) % P
          for j in range(M + 1) for k in range(M + 1)}
    assert all(T[n] == 0 for n in range(2, M + 1)), ('the record has an order-two part', T)
    tot = 0
    for n in range(M + 1):
        bb = M - n + 1
        J = sum(dA[j, k] * (((k < bb) - (j > M - bb)) % P) * R[j - k + bb - 1]
                for j in range(1, M + 1) for k in range(M) if j - k + bb - 1 >= 1) % P
        tot += T[n] * J
    return tot % P == 0


def main():
    classes = {'half-turn controls': [(x, (x[0][::-1], x[1][::-1])) for x in CONTROLS],
               'non-half pairs': PAIRS,
               'non-coequal negative control': [(((2, 3, 2), (1, 0)), ((2, 2, 3), (1, 0))),
                                                (((2, 3, 3), (1, 1)), ((3, 2, 3), (1, 1)))]}
    finers = []
    for J in diagrams(CELLS):
        X, Y = betas(J)
        for mu in marks(J):
            if mu.case == 'a' and mu.lower and legal(mu):
                v = mu.width
                if v >= 2 and phases(mu) == (v, 0):
                    finers.append((X, Y, mu.period, v))
    assert finers
    for name, prs in classes.items():
        tested = held = 0
        for a, b in prs:
            for X, Y, r, v in finers:
                for w in range(1, v):
                    res = baseline(a, b, X, Y, r, v, w)
                    if res is None:
                        continue
                    tested += 1
                    held += res
        print(name, ': (pair, finer, w) tested', tested, '; BaselineJ holds in', held, flush=True)
        assert tested > 0 and held == tested, ('BaselineJ fails on the base chart', name)


if __name__ == '__main__':
    main()
