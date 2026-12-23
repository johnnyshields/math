r"""The whole scalar comparison at a self-rotational positive finer (rt:self-positive-scalar).

Paper section `app:endpoints`, `rt:self-inner`, "The positive finer, intermediate width".

Statements tested, exactly modulo a 61-bit prime, for a self-rotational positive case-(a) mark mu
(v < w < r) and a connected coarse V of span M, with the chart `P`, `Q = H P`, `tau = 2v - w`,
`P_n = [P]_{< n r + v}`, `C_{nm} = [z^{(n+m) r + tau}] H P_n P_m`, the cap `Z` (zero if s = v), and the
endpoint polynomials `A_V = sum a_i T^i`, `B_V = sum b_j T^j` of V in the alphabet phi:

 (A) the whole contraction  G_Q(E) = corner_E^2 p_{00}^{-2} * ( sum a_i b_j C_{M-i, M-j}
       - c_V sum_i (a_i + b_i) [z^{(M-i) r + tau}] H Z P_{M-i} + c_V^2 [z^tau] H Z^2 );
 (B) [z^{n r + tau}] H Z P_n = [z^{n r + tau}] Q Z  for 1 <= n <= M;
 (C) C_{nm} = [z^{(n+m) r + tau}] Q (P_n + P_m - P)  for 1 <= n, m <= M.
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
    rng = random.Random(4)
    h = [1] + [rng.randrange(1, P) for _ in range(4000)]
    hh = lambda m: 0 if m < 0 else h[m]
    stats = {'A': 0, 'B': 0, 'C': 0, 'cap': 0}
    for J in diagrams(JCELLS):
        for mu in marks(J):
            if mu.case != 'a' or not mu.lower or rotated_mark(mu) != mu:
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            X, Y = betas(J)
            for w in range(v + 1, r):
                tau = 2 * v - w
                for M in (2, 3):
                    Pz = chart(h, r, v, s, t, X, Y, M + 2)
                    if Pz is None:
                        continue
                    p00 = Pz.get(0, 0)
                    HPc = lambda n: sum(c * hh(n - e) for e, c in Pz.items()) % P
                    Phi = [HPc(s + j * r) for j in range(M + 2)]
                    if p00 == 0 or Phi[0] == 0:
                        continue
                    phi = [x * inv(Phi[0]) % P for x in Phi]
                    ph = lambda m: 0 if m < 0 else phi[m]
                    Pn = lambda n: {e: c for e, c in Pz.items() if e < n * r + v}
                    Hconv = lambda coeffs, deg: sum(c * hh(deg - e) for e, c in coeffs.items()
                                                    if e <= deg) % P

                    def mul(a, b):
                        out = {}
                        for e1, c1 in a.items():
                            for e2, c2 in b.items():
                                out[e1 + e2] = (out.get(e1 + e2, 0) + c1 * c2) % P
                        return out

                    # cap
                    Bpp = sorted(x for x in X if 1 <= x <= v)
                    Cpp = sorted(c for c in Y if 0 <= c <= v and c != t)
                    Zp = {}
                    if s < v:
                        rows = sorted([x for x in Bpp if x != v] + [s])
                        cap = [[hh(b - c) for c in Cpp] for b in rows]
                        if len(rows) != len(Cpp) or det_mod(cap) == 0:
                            continue
                        Zc = solve(cap, [1 if b == s else 0 for b in rows])
                        Zp = {c: Zc[i] for i, c in enumerate(Cpp)}
                    for n in range(1, M + 1):
                        # (B)
                        lhs = Hconv(mul(Zp, Pn(n)), n * r + tau)
                        rhs = Hconv(mul(Zp, Pz), n * r + tau) if False else None
                        Qz = sum(Zp[c] * HPc(n * r + tau - c) for c in Zp) % P
                        assert lhs == Qz, ('B', sorted(J), r, v, w, n)
                        stats['B'] += 1
                        for m in range(1, M + 1):
                            d = (n + m) * r + tau
                            Cnm = Hconv(mul(Pn(n), Pn(m)), d)
                            tail = sum(HPc(e) * 0 for e in [0])  # placeholder
                            Pfull = Pz
                            comb = {}
                            for e, c in Pn(n).items():
                                comb[e] = (comb.get(e, 0) + c) % P
                            for e, c in Pn(m).items():
                                comb[e] = (comb.get(e, 0) + c) % P
                            for e, c in Pfull.items():
                                comb[e] = (comb.get(e, 0) - c) % P
                            Qcomb = sum(c * HPc(d - e) for e, c in comb.items() if e <= d) % P
                            assert Cnm == Qcomb, ('C', sorted(J), r, v, w, n, m)
                            stats['C'] += 1
                    for V in diagrams(COARSE):
                        if span(V) != M:
                            continue
                        XV, YV = betas(V)
                        nV = len(XV)
                        A = [[ph(XV[i] - YV[j]) for j in range(nV)] for i in range(nV)]
                        ell = [(-1) ** (i + nV - 1) * minor(A, i, nV - 1) % P for i in range(nV)]
                        Rj = [(-1) ** j * minor(A, 0, j) % P for j in range(nV)]
                        corner = Rj[nV - 1]
                        if corner == 0:
                            continue
                        a = [0] * M
                        b = [0] * M
                        for i in range(nV):
                            a[M - XV[i]] = ell[i] * inv(corner) % P
                        for j in range(nV):
                            b[YV[j]] = Rj[j] * inv(corner) % P
                        sV = det_mod(A)
                        cV = Phi[0] * sV % P * inv(corner) % P
                        E = compose(V, mu)
                        S = M * r + v
                        gE, _ = contraction(E, S - w, h)
                        XE, YE = betas(E)
                        nE = len(XE)
                        AE = [[hh(XE[i] - YE[j]) for j in range(nE)] for i in range(nE)]
                        cE = (-1) ** (nE - 1) * minor(AE, 0, nE - 1) % P
                        S1 = sum(a[i] * b[j] * Hconv(mul(Pn(M - i), Pn(M - j)), (2 * M - i - j) * r + tau)
                                 for i in range(M) for j in range(M)) % P
                        S2 = sum((a[i] + b[i]) * Hconv(mul(Zp, Pn(M - i)), (M - i) * r + tau)
                                 for i in range(M)) % P
                        S3 = Hconv(mul(Zp, Zp), tau) if Zp else 0
                        rhs = cE * cE % P * inv(p00 * p00 % P) % P * ((S1 - cV * S2 + cV * cV % P * S3) % P) % P
                        assert gE == rhs, ('A', sorted(J), sorted(V), r, v, w, s)
                        stats['A'] += 1
                        if s < v:
                            stats['cap'] += 1
    assert stats['A']
    print('ALL PASS', stats)


if __name__ == '__main__':
    main()
