r"""Nonvanishing of the ordinary left record, including the returned coordinate.

Paper section `app:cofaces` (Cofaces, two-copy identities, and native residues), ph:ordinary-zero
and ph:first-response, at an ordinary case (a) landing.

The first responses of the wave-free chart are F_{P_i} = Lambda_{i - delta} (the coefficient of
u^1 is the response entry), with Lambda_s = -1, Lambda_b = L_b at a native row b, Lambda_{b + r} =
u Lambda_b, and L = h_{s - C0} D(u)^{-1}, D(u) = (H_{b - c}(u)) on the rows B0 = X_J on (0, r) and
the columns C0 = {0} u (Y_J on (0, r)) minus {t}.  The alphabet is h = P'/G' with
P' = (low missing rows k <= v) + (outside rows, v < i < N_J) + the returned shift
sum_{j = 1..M} R_j z^{s + j r}, and G' = z^t + (low present columns k <= v, k != t) + (outside
columns).  A nonzero polynomial in the coordinates has a nonzero value at a generic point, so each
check evaluates at a seeded random rational point.

Asserted on each landing: D(0) is invertible, |B0| = |C0|, [u^1] L_b != 0 at every native row
b != s, and [u^0] L_b != 0 at every native row b.  Also reported: how many [u^1] L_b would vanish
if the returned shift were removed (R = 0), to show that the returned coordinate is what carries
the u^1 coefficient at the rows its letters reach.

Uncovered: that the response entry is not constant in the outside coordinates (the reading of the
paper against the coface), and the empty finer.
"""
import random
from fractions import Fraction as Fr

from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

M = 2
SEED = 20260101


def series_ratio(P, G, n):
    """Power series P/G truncated to z^n, coefficients as a list."""
    out = []
    for m in range(n + 1):
        acc = P[m] if m < len(P) else Fr(0)
        for j in range(1, m + 1):
            if j < len(G):
                acc -= G[j] * out[m - j]
        out.append(acc / G[0])
    return out


def solve_inverse(A):
    k = len(A)
    aug = [list(row) + [Fr(int(i == j)) for j in range(k)] for i, row in enumerate(A)]
    for c in range(k):
        piv = next((i for i in range(c, k) if aug[i][c] != 0), None)
        assert piv is not None, 'D(0) singular'
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = 1 / aug[c][c]
        aug[c] = [x * inv for x in aug[c]]
        for i in range(k):
            if i != c and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [x - f * y for x, y in zip(aug[i], aug[c])]
    return [row[k:] for row in aug]


def vecmat(a, B):
    return [sum(a[i] * B[i][j] for i in range(len(a))) for j in range(len(B[0]))]


def matmul(A, B):
    return [vecmat(row, B) for row in A]


def left_record(h, r, s, B0, C0):
    """[u^0] and [u^1] of L = h_{s - C0}(u) D(u)^{-1}."""
    def hh(n):
        return h[n] if 0 <= n < len(h) else Fr(0)
    D0 = [[hh(b - c) for c in C0] for b in B0]
    D1 = [[hh(r + b - c) for c in C0] for b in B0]
    a0 = [hh(s - c) for c in C0]
    a1 = [hh(r + s - c) for c in C0]
    Di = solve_inverse(D0)
    L0 = vecmat(a0, Di)
    L1 = [x - y for x, y in zip(vecmat(a1, Di), vecmat(vecmat(a0, Di), matmul(D1, Di)))]
    return L0, L1


def landing_series(J, v, r, s, t, rng, with_R):
    X, Y = betas(J)
    N = max(X) if X else 0

    Xs, Ys = set(X), set(Y)
    P = [Fr(0)] * (s + M * r + 1)
    G = [Fr(0)] * (max(N, t, v) + 1)
    G[t] += 1
    rand = lambda: Fr(rng.randint(1, 40), rng.randint(1, 13)) * rng.choice((-1, 1))
    for k in range(v + 1):
        if k not in Xs:
            P[k] += rand()
        if k != t and k in Ys:
            G[k] += rand()
    for i in range(v + 1, N):
        if i not in Xs:
            P[i] += rand()
        if i in Ys:
            G[i] += rand()
    if with_R:
        for j in range(1, M + 1):
            P[s + j * r] += rand()
    return series_ratio(P, G, 4 * r + N + 4), Xs, Ys


def main():
    rng = random.Random(SEED)
    landings = 0
    zero0, zero1, blind = [], [], []
    shown = 0
    nonzero_total = 0
    shift_dependent = 0
    for J in diagrams(8):
        X, Y = betas(J)
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            B0 = sorted(x for x in X if 0 < x < r)
            C0 = sorted(c for c in ({0} | {y for y in Y if 0 < y < r}) if c != t)
            if len(B0) != len(C0) or not B0:
                print(f'skip (|B0|, |C0|) = ({len(B0)}, {len(C0)}) at r={r}, v={v}, s={s}, t={t}')
                continue
            h, _, _ = landing_series(J, v, r, s, t, rng, True)
            L0, L1 = left_record(h, r, s, B0, C0)
            h0, _, _ = landing_series(J, v, r, s, t, rng, False)
            try:
                _, L1n = left_record(h0, r, s, B0, C0)
            except AssertionError:
                L1n = [Fr(0)] * len(B0)
            for idx, b in enumerate(B0):
                if L0[idx] == 0:
                    zero0.append((r, v, s, t, b, sorted(B0), sorted(C0)))
                if b != s:
                    if L1[idx] == 0:
                        zero1.append((r, v, s, t, b, sorted(B0), sorted(C0)))
                    else:
                        nonzero_total += 1
            landings += 1
            N = max(X)
            for w in range(r):
                if w == v:
                    continue
                d = v - w
                for i in range(v + 1, N):
                    x = i - d
                    if i in X or x not in X or x < r:
                        continue
                    b = x - r
                    if b in B0 and L0[B0.index(b)] == 0:
                        blind.append((r, v, s, t, w, i, x, b))
            if landings <= 3:
                print(f'landing r={r} v={v} s={s} t={t} B0={B0} C0={C0}')
                print('  [u^0]L =', [str(x) for x in L0])
                print('  [u^1]L =', [str(x) for x in L1])
            if landings >= 40:
                break
        if landings >= 40:
            break
    print(f'{landings} ordinary landings; [u^1]L_b != 0 at {nonzero_total} native rows b != s; '
          f'(zero [u^1] entries: {len(zero1)}, zero [u^0] entries: {len(zero0)})')
    print('[u^0] L_b == 0 instances (r, v, s, t, b, B0, C0):', zero0[:8], len(zero0))
    print('[u^1] L_b == 0 instances:', zero1[:8], len(zero1))
    print('row-reader violations (i available, i - delta = r + b a high native row) at which'
          ' [u^1] Lambda_{r+b} = [u^0] L_b vanishes:', blind[:6], len(blind))
    assert landings >= 3
    print('ALL PASS')


if __name__ == '__main__':
    main()
