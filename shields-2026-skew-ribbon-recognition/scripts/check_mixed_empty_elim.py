r"""Fixed-block elimination of an empty upper over a mixed inner (rt:mixed-empty).

Paper section `app:mixed-empty`, paragraph "Complete fixed-block elimination":
rt:mixed-empty-flags, rt:mixed-source-normalization, rt:mixed-terminal-reader.

On compositions E = V o_mu J through a legal case (d) mark of period r and width 0 < v < r, at
random positive rational letters h_j (h_0 = 1, h_j = 0 for j < 0), exact:

* the occupied residues B, the returned phases t_0 < s_0 <= v and the fixed residue set C_0 =
  (Y_J cap [0, r-1]) \ {t_0, s_0} reproduce the flags X_E, Y_E of rt:mixed-empty-flags;
* the fixed zero-order matrix D_0 (rows B \ {v}, columns C_0) and the cap block D_cap are
  nonsingular, and the fixed block of E, with rows B_0 x [0, M-1] and the cap rows, columns
  C_0 x [0, M-1] and the cap columns, has determinant (det D_0)^M det D_cap up to sign;
* G, A are the Schur-complement series; G_0, A_0 != 0, T = A/(tau G), T_0 = 1;
* rt:mixed-source-normalization: s_E = eps K_J G_0^{M+1} tau^{rows V} s_V(T), eps = +-1 the same
  at every choice of letters;
* the constant block splits, det D_0 = +-det D_cap det W, W the high-high block, with the low and
  high phases equinumerous and v not a fixed column phase (the hypotheses of `det_split_const`);
* rt:mixed-cyclic-kernel in components: g_t = 1, g_s = -tau T g_t, g_C = -D^{-1}(X g) is annihilated
  by every row b in B, and F_beta = tau g_t Delta_beta at every other phase;
* rt:mixed-terminal-reader: for every replacement row r j' + beta with j' = M - 1, or j' = M and
  beta <= v, Phi(r j' + beta) = c_V sum_y C_y(T) (u^{M-j'} Delta_beta + 1_{j'=M} Z^beta_0 T)_{M-y},
  c_V = eps K_J G_0^M tau^{rows V}.
"""
import random
from fractions import Fraction
from itertools import combinations

from _gluing_common import compose, intersection_mark, legal, span
from check_mixed_empty import JT, det, minor
from check_mixed_empty_window import data
from check_two_copy_flags import betas, diagrams

J_CELLS = 5
V_CELLS = 4
rng = random.Random(31)


def letters():
    vals = {n: Fraction(rng.randint(1, 7)) for n in range(1, 200)}
    vals[0] = Fraction(1)
    return lambda n, vals=vals: vals[n] if n >= 0 else Fraction(0)


# power series truncated at length K, lists of Fractions
def smul(a, b, K):
    out = [Fraction(0)] * K
    for i, x in enumerate(a[:K]):
        if x:
            for j, y in enumerate(b[:K - i]):
                out[i + j] += x * y
    return out


def sinv(a, K):
    out = [Fraction(0)] * K
    out[0] = 1 / a[0]
    for n in range(1, K):
        out[n] = -sum(a[k] * out[n - k] for k in range(1, n + 1)) / a[0]
    return out


def sadd(a, b, sign=1):
    return [x + sign * y for x, y in zip(a, b)]


def matinv_series(Dm, K):
    """inverse of a square matrix of series (lists of length K)."""
    n = len(Dm)
    D0 = [[Dm[i][j][0] for j in range(n)] for i in range(n)]
    # solve by Newton-free coefficient recursion: X = D0^-1 (I - sum_k D_k X_{n-k})
    inv0 = mat_inv(D0)
    X = [[[Fraction(0)] * K for _ in range(n)] for _ in range(n)]
    for m in range(K):
        rhs = [[Fraction(1 if (m == 0 and i == j) else 0) for j in range(n)] for i in range(n)]
        for k in range(1, m + 1):
            for i in range(n):
                for j in range(n):
                    rhs[i][j] -= sum(Dm[i][l][k] * X[l][j][m - k] for l in range(n))
        for i in range(n):
            for j in range(n):
                X[i][j][m] = sum(inv0[i][l] * rhs[l][j] for l in range(n))
    return X


def mat_inv(A):
    n = len(A)
    a = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)]
         for i, row in enumerate(A)]
    for c in range(n):
        piv = next(i for i in range(c, n) if a[i][c] != 0)
        a[c], a[piv] = a[piv], a[c]
        p = a[c][c]
        a[c] = [x / p for x in a[c]]
        for i in range(n):
            if i != c and a[i][c] != 0:
                f = a[i][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[c])]
    return [row[n:] for row in a]


def HJ(XJ, YJ, a):
    return sum(1 for y in YJ if y <= a) - sum(1 for x in XJ if x <= a)


def flags(J, XJ, YJ, r, v, B, M, XV, YV, t0, s0):
    C0 = [c for c in YJ if c < r and c not in (t0, s0)]
    XE = {r * j + b for j in range(M) for b in B} | {r * M + b for b in B if b <= v}
    LV = set(range(M)) - set(XV)
    YE = ({r * j + c for j in range(M) for c in YJ if c not in (t0, s0)}
          | {r * y + t0 for y in YV} | {r * j + s0 for j in LV})
    return XE, YE, C0


def main():
    outers = [V for V in diagrams(V_CELLS) if span(V) >= 2]
    marks = pairs = signs = readers = 0
    for J in diagrams(J_CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'd' or not legal(mk) or not 0 < mk.width < mk.period:
                continue
            r, v = mk.period, mk.width
            XJ, YJ = betas(mk.inner)
            Jc = None
            seen = False
            for V in outers:
                try:
                    E = compose(V, mk)
                except AssertionError:
                    continue
                M = span(V)
                XV, YV = betas(V)
                n = len(XV)
                X, Y = betas(E)
                B = sorted({x % r for x in X})
                assert 0 not in B
                found = []
                for t0, s0 in combinations(sorted(c for c in YJ if c <= v), 2):
                    XE, YE, C0 = flags(mk.inner, XJ, YJ, r, v, B, M, XV, YV, t0, s0)
                    if XE == set(X) and YE == set(Y):
                        found.append((t0, s0))
                assert len(found) >= 1, (sorted(J), r, v, sorted(V))
                feas = []
                for t0, s0 in found:
                    if t0 + r in YJ or s0 + r in YJ:
                        continue
                    if all(HJ(XJ, YJ, a) - (a >= t0) - (a >= s0) + (a >= v) >= 0
                           for a in range(r)):
                        feas.append((t0, s0))
                assert len(feas) == 1, (sorted(J), r, v, found, feas)
                t0, s0 = feas[0]
                C0 = [c for c in YJ if c < r and c not in (t0, s0)]
                assert len(C0) == len(B) - 1, (C0, B)
                B0 = [b for b in B if b != v]
                Bl = [b for b in B if b < v]
                Cl = [c for c in C0 if c < v]
                assert v in B and v not in C0, (v, C0)
                if not seen:
                    seen = True
                    marks += 1
                pairs += 1
                eps_seen = set()
                for trial in range(2):
                    h = letters()
                    K = M + 2

                    def Hs(d):
                        return [h(r * k + d) for k in range(K)]

                    def Lsym(b, c):
                        base = Hs((b - c) % r)
                        if b < c:
                            return [Fraction(0)] + base[:K - 1]
                        return base
                    # sanity: coefficient of u^m in L_bc is h(rm + b - c)
                    for b in B:
                        for c in YJ:
                            if c < r:
                                assert all(Lsym(b, c)[m] == h(r * m + b - c) for m in range(K))
                    D0 = [[h(b - c) for c in C0] for b in B0]
                    Dcap = [[h(b - c) for c in Cl] for b in Bl]
                    assert det(D0) != 0 and det(Dcap) != 0, (sorted(J), r, v, B, t0, s0, C0, Cl, Bl, D0, Dcap, YJ, XJ)
                    KJ = det(D0) ** M * det(Dcap)
                    Dm = [[Lsym(b, c) for c in C0] for b in B0]
                    Dinv = matinv_series(Dm, K)

                    def schur_series(beta, c):
                        out = Lsym(beta, c)
                        for i, b in enumerate(B0):
                            pass
                        acc = [Fraction(0)] * K
                        for ci, cc in enumerate(C0):
                            for bi, bb in enumerate(B0):
                                acc = sadd(acc, smul(Lsym(beta, cc), smul(Dinv[ci][bi], Lsym(bb, c), K), K))
                        return sadd(out, acc, -1)
                    G = schur_series(v, s0)
                    A = schur_series(v, t0)
                    assert G[0] != 0 and A[0] != 0
                    tau = A[0] / G[0]
                    tG = [tau * x for x in G]
                    T = smul(A, sinv(tG, K), K)
                    assert T[0] == 1
                    # the constant block splits
                    Bhi = [b for b in B0 if b > v]
                    Chi = [c for c in C0 if c > v]
                    assert len(Bl) == len(Cl) and len(Bhi) == len(Chi), (B0, C0, v)
                    Wd = det([[h(b - c) for c in Chi] for b in Bhi])
                    assert abs(det(D0)) == abs(det(Dcap) * Wd) != 0
                    # the cyclic kernel, in components
                    gt = [Fraction(1)] + [Fraction(0)] * (K - 1)
                    gs = [-tau * x for x in smul(T, gt, K)]
                    zero = [Fraction(0)] * K

                    def comb(x, y, a, b):
                        return sadd(smul(a, x, K), smul(b, y, K))
                    gC = []
                    for ci in range(len(C0)):
                        acc = zero
                        for bi, bb in enumerate(B0):
                            rhs = comb(Lsym(bb, t0), Lsym(bb, s0), gt, gs)
                            acc = sadd(acc, smul(Dinv[ci][bi], rhs, K))
                        gC.append([-x for x in acc])

                    def Frow(bb):
                        acc = comb(Lsym(bb, t0), Lsym(bb, s0), gt, gs)
                        for ci, cc in enumerate(C0):
                            acc = sadd(acc, smul(Lsym(bb, cc), gC[ci], K))
                        return acc
                    for bb in B:
                        assert Frow(bb) == zero, (sorted(J), sorted(V), bb)
                    for beta in range(r):
                        if beta in B:
                            continue
                        Zb = schur_series(beta, s0)
                        Wb = schur_series(beta, t0)
                        Db = sadd([x / tau for x in Wb], smul(Zb, T, K), -1)
                        assert Frow(beta) == [tau * x for x in smul(gt, Db, K)]
                    # source normalization
                    sE = det(JT(h, X, Y))
                    Tf = lambda m, T=T: T[m] if 0 <= m < K else Fraction(0)  # noqa: E731
                    sV = det(JT(Tf, XV, YV))
                    pred = KJ * G[0] ** (M + 1) * tau ** n * sV
                    assert (sE == 0) == (pred == 0), (sorted(J), sorted(V), r, v, sE, pred)
                    if sE == 0:
                        continue
                    q = sE / pred
                    assert q in (1, -1), (q, sorted(J), r, v, sorted(V))
                    eps_seen.add(q)
                    signs += 1
                    # terminal reader
                    X2, Y2, N, ell, R, co = data(E, h, r)
                    CV = {y: (-1) ** j * minor(JT(Tf, XV, YV), 0, j) for j, y in enumerate(YV)}
                    cV = q * KJ * G[0] ** M * tau ** n
                    for jp in (M - 1, M):
                        for beta in range(r):
                            if jp == M and beta > v:
                                continue
                            if jp == M - 1 and beta == 0 and False:
                                continue
                            Z = schur_series(beta, s0)
                            W = schur_series(beta, t0)
                            Wt = [x / tau for x in W]
                            ZT = smul(Z, T, K)
                            Delta = sadd(Wt, ZT, -1)
                            shifted = ([Fraction(0)] * (M - jp) + Delta)[:K + 2]
                            tail = [Fraction(0)] * len(shifted)
                            if jp == M:
                                tail = [Z[0] * x for x in T] + [Fraction(0)] * 2
                            ser = [a + b for a, b in zip(shifted, tail)]
                            S = lambda m, ser=ser: ser[m] if 0 <= m < len(ser) else Fraction(0)  # noqa: E731
                            rhs = cV * sum(CV[y] * S(M - y) for y in YV)
                            lhs = sum(R[y] * h(r * jp + beta - y) for y in Y2)
                            assert lhs == rhs, (sorted(J), sorted(V), jp, beta, lhs, rhs)
                            readers += 1
                assert len(eps_seen) == 1, eps_seen
    print(f'marks {marks}, pairs {pairs}, source normalizations {signs}, terminal rows {readers}')
    assert marks > 3 and signs > 20 and readers > 100
    print('ALL PASS')


if __name__ == '__main__':
    main()
