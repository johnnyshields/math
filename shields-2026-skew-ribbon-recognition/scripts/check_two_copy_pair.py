r"""Instance test of the conclusion of OrdinaryTwoCopyPair (ph:ordinary-two-copy).

For every connected J up to CELLS cells and legal ordinary (a) mark mu of positive width (period r,
width v, phases (s, t), epsilon = v - s - t), Z = Row_2 o_mu J.  With random rational letters
h_1, h_2, ... (h_0 = 1), the coface G_c of a diagram at a proper column c is -(T^-1 b) there,
T = (h_{x_i - y_j}) on the proper rows and columns.  For every private column c of J
(v < c < r) the script compares  G_{Z*}(r + c + epsilon)  with  G_Z(r + c)  and counts how often
the ratio is +-1, both over all private columns and over those with the original pair relation
G_{J*}(c + eps) = +-G_J(c).  Reports the counts; ALL columns failing means the equation needs the
pair hypothesis, which is how the Lean Prop is stated.
"""
import random
import time
from fractions import Fraction

from _gluing_common import compose, intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

CELLS = 6
ROW2 = frozenset({(0, 0), (0, 1)})
rng = random.Random(5)
LIMIT = 200


def solve(A, b):
    n = len(A)
    M = [[Fraction(x) for x in row] + [Fraction(y)] for row, y in zip(A, b)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [v * inv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * bb for a, bb in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def hval(h, k):
    return 1 if k == 0 else (0 if k < 0 else h[k])


def coface_G(X, Y, h):
    rows, cols = X[1:], Y[:-1]
    A = [[hval(h, x - y) for y in cols] for x in rows]
    sol = solve(A, [hval(h, x) for x in rows])
    if sol is None:
        return None
    return {c: -g for c, g in zip(cols, sol)}


def rot(X, Y):
    N = X[0]
    return sorted((N - y for y in Y), reverse=True), sorted((N - x for x in X), reverse=True)


def main():
    t0 = time.time()
    allc = okc = pairc = pairok = 0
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
            eps = v - s - t
            Z = compose(ROW2, mu)
            XJ, YJ = betas(J)
            XZ, YZ = betas(Z)
            if YJ[-1] != 0 or YZ[-1] != 0:
                continue
            h = {k: Fraction(rng.randint(2, 50)) for k in range(1, 3 * (XZ[0] + 2))}
            GJ = coface_G(XJ, YJ, h)
            XJs, YJs = rot(XJ, YJ)
            GJs = coface_G(XJs, YJs, h)
            GZ = coface_G(XZ, YZ, h)
            XZs, YZs = rot(XZ, YZ)
            GZs = coface_G(XZs, YZs, h)
            if None in (GJ, GJs, GZ, GZs):
                continue
            for c in YJ[:-1]:
                if not (v < c < r) or (r + c) not in GZ or (r + c + eps) not in GZs:
                    continue
                a, b = GZs[r + c + eps], GZ[r + c]
                good = b != 0 and a in (b, -b)
                allc += 1
                okc += good
                if (c + eps) in GJs and GJ[c] != 0 and GJs[c + eps] in (GJ[c], -GJ[c]):
                    pairc += 1
                    pairok += good
        if time.time() - t0 > LIMIT:
            print('TIME LIMIT')
            break
    print(f'private columns: {allc}, equation holds: {okc}; with the pair relation: {pairc}, holds: {pairok}')
    assert pairc > 0 and pairok == pairc, 'the equation fails under the pair relation'


if __name__ == '__main__':
    main()
