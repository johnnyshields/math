r"""The coarse alphabet of the empty finer is the chart alphabet (rt:self-inner, empty finer).

Paper section `app:endpoints`, `rt:self-inner`, "The empty finer"; Lean `schurZ_native_entry`
(Z = eta R T S) at s = t = 0, Bp = Cp = empty, Bm = I, Cm = C.

Statement tested.  Let N = (h_{i + a r - c - b r}) over the native blocks a, b < M+1 (rows i in I,
columns c in C), P = (h_{r x - c - b r}), Q0 = (h_{i + a r - r y}), H = (h_{r (x - y)}).  The Schur
complement Z = H - P N^{-1} Q0 satisfies Z_{xy} = phi_{x-y} exactly (Z_{00} = 1; the signs and powers of d in Lean's rho,
sigma, f are the normalization of f_j = G_j / A against phi_j), and phi_j = h_{jr} - [T^{j-1}] U K^{-1} Z the chart alphabet
(phi_0 = 1), for 0 <= y <= x <= M; checked exactly modulo a 61-bit prime.
"""
import random

from check_self_empty_scalar import chart, inv, P, solve
from check_self_inner_scalar import det_mod
from check_two_copy_flags import betas, diagrams, marks
from _gluing_common import rotated_mark


def main():
    rng = random.Random(11)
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
            k = len(I)
            if not k:
                continue
            M = 3
            rows = sorted(i + a * r for a in range(M) for i in I)
            cols = sorted(c + b * r for b in range(M) for c in C)
            N = [[hh(x - y) for y in cols] for x in rows]
            dN = det_mod(N)
            if dN == 0:
                continue
            Nm = [[hh(x - y) for y in cols] for x in rows]
            def Zxy(x, y):
                # H - P N^{-1} Q0
                q0 = [hh(i - r * y) for i in rows]
                sol = solve(Nm, q0)
                pr = [hh(r * x - c) for c in cols]
                return (hh(r * (x - y)) - sum(a * b for a, b in zip(pr, sol))) % P
            ch = chart(h, r, C, M + 2)
            if ch is None:
                continue
            g, phi = ch
            d = det_mod([[hh(i - c) for c in C] for i in I])
            if d == 0:
                continue
            for x in range(M + 1):
                for y in range(x + 1):
                    lhs = Zxy(x, y)
                    rhs = phi[x - y]
                    eta = 1
                    assert rhs and (lhs * inv(eta)) % P == rhs % P, (sorted(J), r, x, y)
            tested += 1
            print('ok', sorted(J), 'r', r, 'k', k)
    assert tested
    print('ALL PASS', tested)


if __name__ == '__main__':
    main()
