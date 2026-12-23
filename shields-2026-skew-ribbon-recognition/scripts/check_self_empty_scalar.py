r"""The empty-finer scalar formula of rt:self-inner (rt:self-empty-coordinates, rt:self-empty-kernel).

Paper section `app:endpoints`, `rt:self-inner`, "The empty finer".  For a self-rotational empty
finer J (period r, X_J = {r} u I, Y_J = C u {0}, I = r - C) and a coarse diagram V of span M, with
E = V o J, the whole global contraction G_Q(E), Q = S - w, S = M r, is tested against the
native-chart expression

    sum_{i,j<M} a_i b_j C_{M-i, M-j},   C_{nm} = [z^{(n+m) r - w}] H P_n P_m,

where P = 1 - sum_c g_c(T) z^c with g = K^{-1} Z, T = z^r, and (a_i), (b_j) are the coefficients of
the endpoint polynomials P_L(V; phi), P_R(V; phi) in the alphabet phi_j = h_{jr} - [T^{j-1}] U g,
normalized by the corner.  The statement tested: the ratio of the two is a function of the coarse
corner alone (here: it is constant after division by corner(V; phi)^2 over every V of one span;
the constant depends on the span M through det N).
Everything is computed exactly modulo a 61-bit prime at one random point; a failed identity is
refuted exactly.
"""
import random
import sys

from _gluing_common import compose, rotated_mark, span
from check_self_inner_scalar import P, contraction, det_mod, minor
from check_two_copy_flags import betas, diagrams, marks

COARSE = int(sys.argv[1]) if len(sys.argv) > 1 else 7
JCELLS = int(sys.argv[2]) if len(sys.argv) > 2 else 4


def inv(a):
    return pow(a % P, P - 2, P)


def solve(Mat, rhs):
    n = len(Mat)
    A = [Mat[i][:] + [rhs[i]] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] % P), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        iv = inv(A[c][c])
        A[c] = [x * iv % P for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % P for x, y in zip(A[r], A[c])]
    return [A[i][n] for i in range(n)]


def chart(h, r, C, Lmax):
    """g_{c,j} (c in C, j < Lmax), K(T), Z(T), U(T) by coefficients."""
    I = [r - c for c in C]
    hh = lambda m: 0 if m < 0 else h[m]
    Kc = [[[hh(j * r + i - c) for c in C] for i in I] for j in range(Lmax)]
    Z = [[hh(j * r + i) for i in I] for j in range(Lmax)]
    U = [[hh(j * r + r - c) for c in C] for j in range(Lmax)]
    g = []
    for j in range(Lmax):
        rhs = [(Z[j][a] - sum(Kc[l][a][b] * g[j - l][b] for l in range(1, j + 1)
                              for b in range(len(C)))) % P for a in range(len(I))]
        x = solve(Kc[0], rhs)
        if x is None:
            return None
        g.append(x)
    phi = [1]
    for j in range(1, Lmax):
        s = hh(j * r) - sum(U[l][b] * g[j - 1 - l][b] for l in range(j) for b in range(len(C)))
        phi.append(s % P)
    return g, phi


def endpoint(V, letters):
    X, Y = betas(V)
    n = len(X)
    lt = lambda m: 0 if m < 0 else letters[m]
    A = [[lt(X[i] - Y[j]) for j in range(n)] for i in range(n)]
    jm = Y.index(0)
    PL = {X[i]: (-1) ** (i + jm) * minor(A, i, jm) % P for i in range(n)}
    PR = {Y[j]: (-1) ** (j) * minor(A, 0, j) % P for j in range(n)}
    corner = PL[max(X)]
    return PL, PR, corner, X, Y


def main():
    rng = random.Random(5)
    h = [1] + [rng.randrange(1, P) for _ in range(6000)]
    tested = 0
    for J in diagrams(JCELLS):
        for mu in marks(J):
            if mu.case != 'a' or mu.lower or rotated_mark(mu) != mu:
                continue
            r = mu.period
            XJ, YJ = betas(J)
            if max(XJ) != r or 0 not in YJ:
                continue
            C = [c for c in YJ if c != 0]
            I = [x for x in XJ if x != r]
            if sorted(I) != sorted(r - c for c in C) or not C:
                continue
            for w in range(1, r):
                ratios = {}
                debugM = {} if len(I) == 1 and r == 3 else None
                for V in diagrams(COARSE):
                    M = span(V)
                    if M < 3:
                        continue
                    ch = chart(h, r, C, M + 2)
                    if ch is None:
                        continue
                    g, phi = ch
                    L = M + 1
                    zmax = (2 * M + 2) * r
                    # P(z) coefficients, truncated cut P_n
                    def Pn(n):
                        pz = [0] * (zmax + 1)
                        pz[0] = 1
                        for ci, c in enumerate(C):
                            for j in range(min(n, len(g))):
                                if c + j * r <= zmax:
                                    pz[c + j * r] = (pz[c + j * r] - g[j][ci]) % P
                        return pz
                    def prod(a, b, deg):
                        out = [0] * (deg + 1)
                        for i, x in enumerate(a[:deg + 1]):
                            if x:
                                for j, y in enumerate(b[:deg + 1 - i]):
                                    out[i + j] = (out[i + j] + x * y) % P
                        return out
                    H = h[:zmax + 1]
                    PL, PR, corner, X, Y = endpoint(V, phi)
                    if corner == 0:
                        continue
                    ci = inv(corner)
                    a = [PL.get(M - i, 0) * ci % P for i in range(M)]
                    b = [PR.get(j, 0) * ci % P for j in range(M)]
                    s = 0
                    for i in range(M):
                        for j in range(M):
                            if a[i] and b[j]:
                                n, m = M - i, M - j
                                deg = (n + m) * r - w
                                if deg < 0:
                                    continue
                                HP = prod(prod(H, Pn(n), deg), Pn(m), deg)
                                s = (s + a[i] * b[j] * HP[deg]) % P
                    E = compose(V, mu)
                    Q = M * r - w
                    gE, dE = contraction(E, Q, h)
                    if s == 0:
                        ratios[tuple(sorted(V))] = None
                        continue
                    rho = gE * inv(s) % P
                    ratios[tuple(sorted(V))] = (rho * inv(corner * corner) % P, rho, dE, corner, M)
                    if debugM is not None: debugM.setdefault(M, set()).add(rho * inv(corner * corner) % P)
                if debugM is not None: print('byM', {k: len(v) for k, v in debugM.items()})
                vals = [v for v in ratios.values() if v]
                if not vals:
                    continue
                tested += 1
                byspan = {}
                for v_ in vals:
                    byspan.setdefault(v_[4], set()).add(v_[0])
                assert all(len(x) == 1 for x in byspan.values()), (
                    'ratio / corner^2 is not constant over the V of one span', sorted(J), r, w, byspan)
                r1 = {v[0] for v in vals}
                r2 = {v[1] for v in vals}
                Dset=sorted(set(range(1,r))-set(I)); ks=[k for k in range(-3,5) if len({(v[1]*inv(pow(v[3],k % (P-1),P)))%P for v in vals})==1]
                print(f'D={Dset} ks={ks} J={sorted(J)} r={r} w={w}: {len(vals)} V; ratio/corner^2 values {len(r1)}; ratio values {len(r2)}')
    print('tested', tested)
    assert tested > 0


if __name__ == '__main__':
    main()
