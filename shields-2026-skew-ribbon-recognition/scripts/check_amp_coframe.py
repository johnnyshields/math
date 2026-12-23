r"""Is the dense chart denominator G_full (normalized by its constant term) the right coframe of Z
in degrees below 2r?  (ph:ordinary-two-copy: G_{Z,r+j}/g_t = alpha_{G_j}, with g_t = G_full(0).)

Setup as check_amp_agreement.py: solve the extended linear system for G_full on random letters,
then compute the right coframe G_Z of Z = Row_2 o_mu J from its beta lists (G_Z = 1 + sum_j G_j z^{y_j},
G = -(T^-1 b)) with the same letters, and compare G_Z[e] with G_full[e] / G_full[0] for e < 2r and
e = r + j (private j)."""
import random
import time
from fractions import Fraction

from _gluing_common import compose, intersection_mark
from check_amp_agreement import solve_consistent
from check_two_copy_flags import betas, diagrams, phases

ROW2 = frozenset({(0, 0), (0, 1)})
CELLS = 6
rng = random.Random(9)


def hval(h, k):
    return Fraction(1) if k == 0 else (Fraction(0) if k < 0 else h[k])


def coframe(X, Y, h):
    rows, cols = X[1:], Y[:-1]
    A = [[hval(h, x - y) for y in cols] for x in rows]
    ok, sol = solve_consistent(A, [-hval(h, x) for x in rows], len(cols))
    assert ok
    return {c: g for c, g in zip(cols, sol)}


def main():
    t0 = time.time()
    n = good = 0
    for J in diagrams(CELLS):
        for cell in J:
            try:
                mu = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mu.case != 'a' or not mu.lower:
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            XJ, YJ = betas(J)
            XZ, YZ = betas(compose(ROW2, mu))
            if YJ[-1] != 0 or YZ[-1] != 0:
                continue
            NJ = XJ[0]
            X, Y = set(XJ), set(YJ)
            lowP = {k for k in range(v + 1) if k not in X}
            availR = {i for i in range(v + 1, NJ) if i not in X}
            availC = {j for j in range(v + 1, NJ) if j in Y}
            lowG = {k for k in range(v + 1) if k != t and k in Y}
            Sp = lowP | availR | {r + i for i in availR} | {r + s, 2 * r + s}
            Sg = lowG | availC | {r + j for j in availC}
            top = 2 * r + v
            h = {k: Fraction(rng.randint(2, 60)) for k in range(1, top + 3)}
            free = sorted(Sg)
            rows, rhs = [], []
            for e in range(top + 1):
                if e in Sp:
                    continue
                rows.append([hval(h, e - y) for y in free])
                rhs.append(-hval(h, e - t))
            ok, sol = solve_consistent(rows, rhs, len(free))
            if not ok:
                continue
            G = {y: c for y, c in zip(free, sol)}
            G[t] = G.get(t, 0) + 1
            g0 = G.get(0, 0)
            if g0 == 0:
                continue
            try:
                GZ = coframe(XZ, YZ, h)
            except AssertionError:
                continue
            n += 1
            ok2 = all(GZ.get(e, 0) == G.get(e, 0) / g0 for e in range(1, 2 * r))
            good += ok2
        if time.time() - t0 > 150:
            break
    print(f'finers {n}; G_Z = G_full/G_full(0) in degrees < 2r: {good}')


if __name__ == '__main__':
    main()
