r"""The tail identity of ph:endpoint-splice for a single connected diagram.

Paper section `app:endpoints`, `ph:endpoint-splice`.  For a connected diagram J of span N with row
betas X_0 = N > X_1 > ... > X_n and column betas Y_0 > ... > Y_n = 0, put T = (h_{X_i - Y_j}) over
the rows i >= 1 and columns j < n, G = 1 + sum_j G_j z^{Y_j} with G = -T^{-1}(h_{X_i})_i the right
coframe, and C = 1 + sum_i c_i z^{N - X_i} with c = -(h_{N - Y_j})_j T^{-1} the left coframe, at
exact random letters modulo a 61-bit prime.  The scalar tested is
    [z^{N + d}] H (G C_{<=d} - C G_{<=d}),    d = 0, 1, ..., N,
for every connected J of at most CELLS cells.  Reported: the number of (J, d) tested and the
number where it is nonzero, and the same restricted to the hypothesis of the lemma on J alone (an
ordinary mark with phases (v, 0), 0 < d <= v).  The identity fails there (it needs the landing, whose
returned row values supply the zero equation), and the script asserts that failure: the tail identity
is not a property of J alone.  Optional argument: the cell bound (default 7).
"""
import random
import sys

from check_self_inner_scalar import P, det_mod
from check_self_empty_scalar import inv
from check_two_copy_flags import betas, diagrams, marks, phases

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7


def solve(A, b):
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] % P), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        iv = inv(M[c][c])
        M[c] = [x * iv % P for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % P for x, y in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def main():
    rng = random.Random(3)
    h = [1] + [rng.randrange(1, P) for _ in range(400)]
    hh = lambda m: 0 if m < 0 else h[m]
    tested = nz = 0
    tested_h = [0]
    bad_h = []
    bad = []
    for J in diagrams(CELLS):
        X, Y = betas(J)
        n = len(X) - 1
        N = X[0]
        if n < 1 or Y[-1] != 0 or len(Y) != n + 1:
            continue
        T = [[hh(X[i] - Y[j]) for j in range(n)] for i in range(1, n + 1)]
        if det_mod(T) == 0:
            continue
        g = solve(T, [(-hh(X[i] - 0)) % P for i in range(1, n + 1)])
        Tt = [list(r) for r in zip(*T)]
        c = solve(Tt, [(-hh(N - Y[j])) % P for j in range(n)])
        if g is None or c is None:
            continue
        G = {0: 1}
        for j in range(n):
            G[Y[j]] = (G.get(Y[j], 0) + g[j]) % P
        C = {0: 1}
        for i in range(1, n + 1):
            C[N - X[i]] = (C.get(N - X[i], 0) + c[i - 1]) % P
        ph = set()
        for mu in marks(J):
            if mu.case == 'a' and mu.lower and mu.period + mu.width == N and phases(mu) == (mu.width, 0):
                ph.add(mu.width)
        for d in range(0, N + 1):
            K = N + d
            inhyp = any(0 < d <= v for v in ph)
            tot = 0
            for a, ga in G.items():
                for b_, cb in C.items():
                    if b_ <= d and K - a - b_ >= 0:
                        tot += ga * cb * hh(K - a - b_)
                    if a <= d and K - a - b_ >= 0:
                        tot -= ga * cb * hh(K - a - b_)
            tot %= P
            tested += 1
            if inhyp:
                tested_h[0] += 1
                if tot:
                    bad_h.append((sorted(J), d, N))
            if tot:
                nz += 1
                if len(bad) < 3:
                    bad.append((sorted(J), d, N))
    print('tested', tested, 'nonzero', nz, bad)
    print('in the hypothesis (ordinary mark, phases (v, 0), 0 < d <= v): tested', tested_h[0], 'nonzero', len(bad_h), bad_h[:3])
    assert tested_h[0] > 0 and bad_h, 'the tail identity holds on J alone'
    return tested, nz


if __name__ == '__main__':
    t, z = main()
    assert t > 0 and z > 0
