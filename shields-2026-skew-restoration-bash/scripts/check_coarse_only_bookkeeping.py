"""Paper section: rs:packed-intervals, "Coarse-only product and an operator on actual inputs".

Index bookkeeping behind Lean `numerator_coarse_only_product`
(Exit/MultipleCoarseOnly.lean).  For a numerator of top K = m p + w, a selected span S = t p + w
and b = K - S, the raw h_{K-q} with q < b lies strictly above S, and differentiating gives

    [z^q] R_Z L_Z = sum_j c_j v_j [z^{q-(m-j)p}] R_j L_j,   t < j <= m,

where R_j L_j = gamma G_j through degree j p - 1.  This script checks, over all small (p, w, t, m, q):

  1. the degree of every contributing probe coefficient, r = q - (m-j)p, satisfies r < j p, so the
     probe is read inside its precision, and it is nonnegative exactly when pivot_j >= K - q;
  2. the shifted sum is the coefficient of gamma * G, G = sum_j a_j z^{(m-j)p} G_j, at q (exact
     rational arithmetic on random series), and G is supported on multiples of p when each G_j is.
It checks the bookkeeping only; the mathematics is the Lean statement.
"""
import random
from fractions import Fraction

random.seed(7)


def series(n, grid=None):
    return [Fraction(random.randint(-5, 5)) if (grid is None or i % grid == 0) else Fraction(0)
            for i in range(n)]


def mul(a, b, n):
    out = [Fraction(0)] * n
    for i, x in enumerate(a[:n]):
        if x == 0:
            continue
        for j, y in enumerate(b[:n - i]):
            out[i + j] += x * y
    return out


cases = 0
for p in range(2, 6):
    for w in range(0, p):
        for t in range(0, 4):
            for m in range(t + 2, t + 6):
                K, S = m * p + w, t * p + w
                b = K - S
                n = K + 2 * p
                gamma = series(n)
                gamma[0] = Fraction(1)
                js = list(range(t + 1, m + 1))
                G = {j: series(n, grid=p) for j in js}
                a = {j: Fraction(random.randint(1, 9), random.randint(1, 9)) for j in js}
                RL = {j: mul(gamma, G[j], n) for j in js}
                Gsum = [Fraction(0)] * n
                for j in js:
                    sh = (m - j) * p
                    for r in range(n - sh):
                        Gsum[r + sh] += a[j] * G[j][r]
                assert all(Gsum[r] == 0 for r in range(n) if r % p)
                lhs_series = mul(gamma, Gsum, n)
                for q in range(b):
                    s = K - q
                    assert s > S
                    total = Fraction(0)
                    for j in js:
                        r = q - (m - j) * p
                        assert r < j * p                    # inside the probe precision
                        assert (r >= 0) == (j * p + w >= s)   # contributes iff pivot_j >= K - q
                        if r >= 0:
                            total += a[j] * RL[j][r]
                    assert total == lhs_series[q], (p, w, t, m, q)
                    cases += 1
print("coarse-only bookkeeping:", cases, "cases")
print("ALL PASS")
