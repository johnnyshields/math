r"""The global records of E = V o mu at a self-rotational positive finer (rt:self-global-records).

Paper section `app:endpoints`, `rt:self-inner`, "The positive finer, intermediate width".

Statement tested.  For a self-rotational positive case-(a) mark mu of J with `s = v` (so the cap `Z`
is 0), the chart `P`, `Phi_j = [z^{s + jr}] H P`, `phi_j = Phi_j / Phi_0`, and a connected coarse V of
span M with `A_V`, `B_V` its endpoint polynomials in the alphabet `phi` normalized by the corner:
the right record of E, `R_E(z) = sum_j R_j z^{Y_j} / corner_E`, equals `[B_V(z^r) P(z)]_{<S} / p_{0,0}`,
`S = M r + v`, and the left record `L_E(z) = sum_i ell_i z^{S - X_i} / corner_E` equals
`[A_V(z^r) P(z)]_{<S} / p_{0,0}` (the half-turn symmetry of mu swaps them).  Exact modulo a 61-bit
prime.
"""
import random
import sys

from check_self_inner_scalar import P, det_mod, minor
from check_self_empty_scalar import inv, solve
from check_two_copy_flags import betas, diagrams, marks, phases
from _gluing_common import compose, rotated_mark, span

COARSE = int(sys.argv[1]) if len(sys.argv) > 1 else 5
JCELLS = int(sys.argv[2]) if len(sys.argv) > 2 else 6


def chart(h, r, v, s, t, X, Y, LV):
    hh = lambda m: 0 if m < 0 else h[m]
    Bp = sorted(x for x in X if 1 <= x <= v)
    Bm = sorted(x for x in X if v < x < r)
    Cp = sorted(c for c in Y if 0 <= c <= v and c != t)
    Cm = sorted(c for c in Y if v < c < r)
    B0, C0 = Bp + Bm, Cp + Cm
    if not B0:
        return None
    K0 = [[hh(b - c) for c in C0] for b in B0]
    if det_mod(K0) == 0:
        return None
    p = {}
    for l in range(LV + 1):
        rhs = []
        for b in B0:
            val = -hh(l * r + b - t)
            for c in C0:
                for l2 in range(l):
                    val -= hh((l - l2) * r + b - c) * p[(c, l2)]
            rhs.append(val % P)
        sol = solve(K0, rhs)
        for ci, c in enumerate(C0):
            p[(c, l)] = sol[ci]
    Pz = {t: 1}
    for (c, l), val in p.items():
        Pz[c + l * r] = (Pz.get(c + l * r, 0) + val) % P
    return Pz


def main():
    rng = random.Random(9)
    h = [1] + [rng.randrange(1, P) for _ in range(3000)]
    hh = lambda m: 0 if m < 0 else h[m]
    tested = 0
    cap_cases = {}
    for J in diagrams(JCELLS):
        for mu in marks(J):
            if mu.case != 'a' or not mu.lower or rotated_mark(mu) != mu:
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            if s > v or v + 2 > r:
                continue
            X, Y = betas(J)
            for M in (3, 4):
                Pz = chart(h, r, v, s, t, X, Y, M + 2)
                if Pz is None:
                    continue
                p00 = Pz.get(0, 0)
                if p00 == 0:
                    continue
                HP = lambda n: sum(c * hh(n - e) for e, c in Pz.items()) % P
                Phi = [HP(s + j * r) for j in range(M + 2)]
                if Phi[0] == 0:
                    continue
                phi = [x * inv(Phi[0]) % P for x in Phi]
                ph = lambda m: 0 if m < 0 else phi[m]
                for V in diagrams(COARSE):
                    if span(V) != M:
                        continue
                    XV, YV = betas(V)
                    n = len(XV)
                    A = [[ph(XV[i] - YV[j]) for j in range(n)] for i in range(n)]
                    ell = [(-1) ** (i + n - 1) * minor(A, i, n - 1) % P for i in range(n)]
                    Rj = [(-1) ** j * minor(A, 0, j) % P for j in range(n)]
                    corner = Rj[n - 1]
                    if corner == 0:
                        continue
                    AV = {M - XV[i]: ell[i] * inv(corner) % P for i in range(n)}
                    BV = {YV[j]: Rj[j] * inv(corner) % P for j in range(n)}
                    S = M * r + v
                    E = compose(V, mu)
                    XE, YE = betas(E)
                    nE = len(XE)
                    AE = [[hh(XE[i] - YE[j]) for j in range(nE)] for i in range(nE)]
                    ellE = [(-1) ** (i + nE - 1) * minor(AE, i, nE - 1) % P for i in range(nE)]
                    RE = [(-1) ** j * minor(AE, 0, j) % P for j in range(nE)]
                    cE = RE[nE - 1]
                    if cE == 0:
                        continue
                    Rrec = {YE[j]: RE[j] * inv(cE) % P for j in range(nE)}
                    Lrec = {S - XE[i]: ellE[i] * inv(cE) % P for i in range(nE)}

                    def trunc_mul(Bpoly):
                        out = {}
                        for a, ca in Bpoly.items():
                            for e, ce in Pz.items():
                                d = a * r + e
                                if d < S:
                                    out[d] = (out.get(d, 0) + ca * ce) % P
                        return {d: c * inv(p00) % P for d, c in out.items() if c}

                    Rf = trunc_mul(BV)
                    Lf = trunc_mul(AV)
                    if s < v:
                        Bpp = sorted(x for x in X if 1 <= x <= v)
                        Cpp = sorted(c for c in Y if 0 <= c <= v and c != t)
                        rows = sorted([x for x in Bpp if x != v] + [s])
                        cap = [[hh(b - c) for c in Cpp] for b in rows]
                        if len(rows) != len(Cpp) or det_mod(cap) == 0:
                            continue
                        Zc = solve(cap, [1 if b == s else 0 for b in rows])
                        sV = det_mod(A)
                        cV = Phi[0] * sV % P * inv(corner) % P
                        seed = {}
                        for ci, c in enumerate(Cpp):
                            d = M * r + c
                            seed[d] = Zc[ci] * cV % P * inv(p00) % P
                        for dd, cc in seed.items():
                            Rf[dd] = (Rf.get(dd, 0) - cc) % P
                            Lf[dd] = (Lf.get(dd, 0) - cc) % P
                        Rf = {d: c for d, c in Rf.items() if c}
                        Lf = {d: c for d, c in Lf.items() if c}
                    Rrec = {d: c for d, c in Rrec.items() if c}
                    Lrec = {d: c for d, c in Lrec.items() if c}
                    assert Rf == Rrec, ('right record', sorted(J), sorted(V), r, v, w_dummy(Rf, Rrec))
                    assert Lf == Lrec, ('left record', sorted(J), sorted(V), r, v)
                    tested += 1
                    cap_cases[s < v] = cap_cases.get(s < v, 0) + 1
    assert tested
    print('ALL PASS', tested, 'cap-free (s=v):', cap_cases.get(False, 0), 'with cap (s<v):', cap_cases.get(True, 0))


def w_dummy(a, b):
    return sorted(set(a) ^ set(b))[:6]


if __name__ == '__main__':
    main()
