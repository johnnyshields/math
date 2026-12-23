r"""The restoration kernel of the empty finer is the chart kernel C_{nm} (rt:self-empty-kernel).

Paper section `app:endpoints`, `rt:self-inner`, "The empty finer"; Lean `eKernelH` at `W = empty`.

Statement tested.  Native block N = (h_{i + a r - c - b r}) (rows i in I, columns c in C, blocks
a, b <= M), K_Q = (h_{Q + row - col}) over the native rows and columns and the ports r x, r y,
Q = M r - w.  The restoration kernel ker(x, y) = (V0 K_Q U0)(x, y), V0 = (-P N^{-1} | e_x),
U0 = (-N^{-1} Q0 ; e_y), equals C_{x, M-y} = [z^{(x + M - y) r - w}] H P_x P_{M-y}, with
P_n = 1 - sum_{c, j<n} g_{c,j} z^{c + j r} the chart denominator cut before level n, for
0 <= x, y <= M and 1 <= w < r.  Exact modulo a 61-bit prime.
"""
import random

from check_self_empty_scalar import chart, inv, P, solve
from check_self_inner_scalar import det_mod
from check_two_copy_flags import betas, diagrams, marks
from _gluing_common import rotated_mark


def matvec_solve(Nm, vecs):
    return [solve(Nm, v) for v in vecs]


def main():
    rng = random.Random(3)
    h = [1] + [rng.randrange(1, P) for _ in range(4000)]
    hh = lambda m: 0 if m < 0 else h[m]
    tested = 0
    for J in diagrams(4):
        for mu in marks(J):
            if mu.case != 'a' or mu.lower or rotated_mark(mu) != mu:
                continue
            r = mu.period
            XJ, YJ = betas(J)
            if max(XJ) != r or 0 not in YJ:
                continue
            C = sorted(c for c in YJ if c != 0)
            I = sorted(x for x in XJ if x != r)
            if not I:
                continue
            M = 3
            rows = sorted(i + a * r for a in range(M) for i in I)
            cols = sorted(c + b * r for b in range(M) for c in C)
            Nm = [[hh(x - y) for y in cols] for x in rows]
            if det_mod(Nm) == 0:
                continue
            ch = chart(h, r, C, M + 2)
            if ch is None:
                continue
            g, phi = ch
            for w in range(1, r):
                Q = M * r - w
                Kq = lambda a, b: hh(Q + a - b)
                for x in range(M + 1):
                    for y in range(M + 1):
                        q0 = [hh(i - r * y) for i in rows]
                        sol = solve(Nm, q0)  # N^{-1} Q0 column
                        # P N^{-1}: solve N^T
                        pr = [hh(r * x - c) for c in cols]
                        NT = [list(col) for col in zip(*Nm)]
                        left = solve(NT, pr)  # (P N^{-1})^T
                        kpp = Kq(r * x, r * y)
                        kpn = sum(Kq(r * x, c) * s for c, s in zip(cols, sol))
                        knp = sum(l * Kq(rr, r * y) for rr, l in zip(rows, left))
                        knn = sum(left[a] * Kq(rows[a], cols[b]) * sol[b]
                                  for a in range(len(rows)) for b in range(len(cols)))
                        ker = (kpp - kpn - knp + knn) % P
                        n, m = x, M - y
                        deg = (n + m) * r - w
                        def Pn(nn):
                            pz = {0: 1}
                            for ci, c in enumerate(C):
                                for j in range(nn):
                                    pz[c + j * r] = (pz.get(c + j * r, 0) - g[j][ci]) % P
                            return pz
                        Pa, Pb = Pn(n), Pn(m)
                        tot = 0
                        for e1, a1 in Pa.items():
                            for e2, a2 in Pb.items():
                                if e1 + e2 <= deg:
                                    tot = (tot + a1 * a2 * hh(deg - e1 - e2)) % P
                        assert ker == tot, ('kernel', sorted(I), sorted(C), r, w, x, y, ker, tot)
                tested += 1
            print('ok', sorted(J), 'r', r)
    assert tested
    print('ALL PASS', tested)


if __name__ == '__main__':
    main()
