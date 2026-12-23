r"""The conventions of `PosRecordIdentity` against the literal Lean formulas (rt:self-positive-scalar).

Paper section `app:endpoints`, `rt:self-inner`, "The positive finer, intermediate width".

Statement tested, exactly modulo a 61-bit prime, for a self-rotational positive case-(a) mark `mu`
(`v < w < r`), a connected coarse `V` of span `M`, the chart `P = z^t - sum g_{c,l} z^{c+lr}`
(`g = -p`), `Q = H P`, `tau = 2 v - w`:
the coordinates are `q_{d,l} = [z^{d+lr}] Q` (`d` outside `B0`) and `g_{c,l}`; with the Lean definitions
`qSz`, `kerCP`, `capP`, `relP` transcribed literally (`PosKernel.lean`),
`c_{ij} = adj_V(M-i, 0) adj_V(M, j)`, `e_i = Phi_0 s_V (adj_V(M-i, 0) + adj_V(M, i))`, `Z` the cap,
 (K) `kerCP` equals `[z^{(n+m)r+tau}] H P_n P_m`;  (Cap) `capP` equals `[z^{nr+tau}] H Z P_n`;
 (G) `G_Q(E) p_{00}^2 corner_V^2 = corner_E^2 (relP + Phi_0^2 s_V^2 [z^tau] H Z^2)`;
 (D) for two coarse boards with the same Schur value and corner, the difference of the global scalars
 `(G(E) - G(U)) p_{00}^2 corner^2 = corner_E^2 relP(Delta)` with `Delta` weights `c_{ij} = Delta(adj adj)`,
 `e_i = Phi_0 s_V Delta(adj_L + adj_R)` and `corner_E^2 = corner_U^2`, so `G(E) = G(U)` iff `relP(Delta) = 0`.
 (F) the prefactor `corner_E^2 / corner_V^2` is the same for all coarse `V` of span `M` with the same
 Schur function value (same `J`, `w`), which is the situation of `V` and `V'`.
The last term `Phi_0^2 s_V^2 [z^tau] H Z^2` involves only the Schur function `s_V`, common to the two
coarse boards, so it cancels in the difference.
"""
import random
import sys

from check_self_inner_scalar import P, contraction, det_mod, minor
from check_self_empty_scalar import inv, solve
from check_self_positive_records import chart
from check_two_copy_flags import betas, diagrams, marks, phases
from _gluing_common import compose, rotated_mark, span

COARSE = int(sys.argv[1]) if len(sys.argv) > 1 else 5
JCELLS = int(sys.argv[2]) if len(sys.argv) > 2 else 8


def main():
    rng = random.Random(11)
    h = [1] + [rng.randrange(1, P) for _ in range(4000)]
    hh = lambda m: 0 if m < 0 else h[m]
    stats = {'K': 0, 'cap': 0, 'G': 0}
    for J in diagrams(JCELLS):
        for mu in marks(J):
            if mu.case != 'a' or not mu.lower or rotated_mark(mu) != mu:
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            X, Y = betas(J)
            Bp = sorted(x for x in X if 1 <= x <= v)
            Bm = sorted(x for x in X if v < x < r)
            Cp = sorted(c for c in Y if 0 <= c <= v and c != t)
            Cm = sorted(c for c in Y if v < c < r)
            B0, C0 = set(Bp + Bm), Bp and (Cp + Cm) or (Cp + Cm)
            for w in range(v + 1, r):
                tau = 2 * v - w
                for M in (2, 3):
                    Pz = chart(h, r, v, s, t, X, Y, M + 3)
                    if Pz is None:
                        continue
                    p00 = Pz.get(0, 0)
                    HPc = lambda n: sum(c * hh(n - e) for e, c in Pz.items()) % P
                    Phi0 = HPc(s)
                    if p00 == 0 or Phi0 == 0:
                        continue

                    def qco(d, l):
                        return HPc(d + l * r) if d not in B0 else 0

                    def gco(c, l):
                        return (-Pz.get(c + l * r, 0)) % P

                    def qSz(e):
                        return sum(qco(d, (e - d) // r) for d in range(r)
                                   if d not in B0 and 0 <= e - d and (e - d) % r == 0) % P

                    def inP(n, c, l):
                        return 1 if (l < n or (l == n and c < v)) else 0

                    def kerCP(n, m):
                        tot = qSz((n + m) * r + tau - t)
                        for c in C0:
                            for l in range(n + m + 2):
                                tot -= (inP(n, c, l) + inP(m, c, l) - 1) * gco(c, l) * qSz(
                                    (n + m) * r + tau - c - l * r)
                        return tot % P

                    Pn = lambda n: {e: c for e, c in Pz.items() if e < n * r + v}

                    def mul(a, b):
                        out = {}
                        for e1, c1 in a.items():
                            for e2, c2 in b.items():
                                out[e1 + e2] = (out.get(e1 + e2, 0) + c1 * c2) % P
                        return out

                    Hconv = lambda coeffs, deg: sum(c * hh(deg - e) for e, c in coeffs.items()
                                                    if e <= deg) % P
                    Zp = {}
                    if s < v:
                        rows = sorted([x for x in Bp if x != v] + [s])
                        cap = [[hh(b - c) for c in Cp] for b in rows]
                        if len(rows) != len(Cp) or det_mod(cap) == 0:
                            continue
                        Zc = solve(cap, [1 if b == s else 0 for b in rows])
                        Zp = {c: Zc[i] for i, c in enumerate(Cp)}

                    def capP(n):
                        return sum(Zp.get(k, 0) * qSz(n * r + tau - k) for k in range(v)) % P

                    for n in range(1, M + 1):
                        assert capP(n) == Hconv(mul(Zp, Pn(n)), n * r + tau), ('cap', n)
                        stats['cap'] += 1
                        for m in range(1, M + 1):
                            assert kerCP(n, m) == Hconv(mul(Pn(n), Pn(m)), (n + m) * r + tau), (
                                'K', sorted(J), r, v, w, s, t, n, m)
                            stats['K'] += 1
                    Phis = [HPc(s + j * r) for j in range(M + 2)]
                    phi = [x * inv(Phis[0]) % P for x in Phis]
                    ph = lambda m: 0 if m < 0 else phi[m]
                    ratios = {}
                    pool = {}
                    for V in diagrams(COARSE):
                        if span(V) != M:
                            continue
                        XV, YV = betas(V)
                        nV = len(XV)
                        A = [[ph(XV[i] - YV[j]) for j in range(nV)] for i in range(nV)]
                        corner = (-1) ** 0 * minor(A, 0, nV - 1) * (-1) ** (nV - 1) % P
                        if corner == 0:
                            continue
                        adjL = {}
                        for i in range(nV):
                            adjL[XV[i]] = (-1) ** (i + nV - 1) * minor(A, i, nV - 1) % P
                        adjR = {}
                        for j in range(nV):
                            adjR[YV[j]] = (-1) ** j * minor(A, 0, j) % P
                        L_ = lambda i: adjL.get(M - i, 0)
                        R_ = lambda j: adjR.get(j, 0)
                        sV = det_mod(A)
                        E = compose(V, mu)
                        S = M * r + v
                        gE, _ = contraction(E, S - w, h)
                        XE, YE = betas(E)
                        nE = len(XE)
                        AE = [[hh(XE[i] - YE[j]) for j in range(nE)] for i in range(nE)]
                        cE = (-1) ** (nE - 1) * minor(AE, 0, nE - 1) % P
                        rel = (sum(L_(i) * R_(j) * kerCP(M - i, M - j)
                                   for i in range(M) for j in range(M))
                               - sum(Phi0 * sV % P * (L_(i) + R_(i)) * capP(M - i)
                                     for i in range(M))) % P
                        S3 = Hconv(mul(Zp, Zp), tau) if Zp else 0
                        lhs = gE * p00 % P * p00 % P * corner % P * corner % P
                        rhs = cE * cE % P * ((rel + Phi0 * Phi0 % P * sV % P * sV % P * S3) % P) % P
                        assert lhs == rhs, ('G', sorted(J), sorted(V), r, v, w, s, t)
                        stats['G'] += 1
                        pool.setdefault((sV, corner), []).append((sorted(V), L_, R_, gE, cE))
                        ratios.setdefault((sV, corner), set()).add(cE * cE % P * inv(corner * corner % P) % P)
                    for key, lst in pool.items():
                        sV_, corner_ = key
                        for ia in range(len(lst)):
                            for ib in range(ia + 1, len(lst)):
                                _, La, Ra, ga, ca = lst[ia]
                                _, Lb, Rb, gb, cb = lst[ib]
                                relD = (sum((La(i) * Ra(j) - Lb(i) * Rb(j)) * kerCP(M - i, M - j)
                                            for i in range(M) for j in range(M))
                                        - sum(Phi0 * sV_ % P * (La(i) + Ra(i) - Lb(i) - Rb(i)) % P
                                              * capP(M - i) for i in range(M))) % P
                                assert (ga - gb) * p00 % P * p00 % P * corner_ % P * corner_ % P == \
                                    ca * ca % P * relD % P and ca * ca % P == cb * cb % P, (
                                    'DELTA', sorted(J), r, v, w, s, t, lst[ia][0], lst[ib][0])
                                stats['delta'] = stats.get('delta', 0) + 1
                    assert all(len(x) == 1 for x in ratios.values()), ('prefactor', sorted(J), r, v, w, M)
                    bySchur = {}
                    for (sv_, cr_), x in ratios.items():
                        bySchur.setdefault(sv_, set()).update(x)
                    assert all(len(x) == 1 for x in bySchur.values()), ('prefactor-schur', sorted(J), r, v, w, M)
                    stats['prefactor'] = stats.get('prefactor', 0) + len(bySchur)
    assert stats['G']
    print('ALL PASS', stats)


if __name__ == '__main__':
    main()
