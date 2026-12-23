r"""The finite-depth reach of the strict rectangle criterion, and its sharpness.

Paper section: `app:spectral-tests`, `prop:app-strict-rectangles` with
`prop:app-finite-depth`; display \eqref{eq:app-Rrk}.

`prop:app-strict-rectangles` is stated globally --- `R_{r,k} > 0` for all
`r, k >= 1` gives `S_lambda > 0` for every partition --- while its proof runs
through one truncation `T_{mu,N}` and consumes only the rectangles that fit in
it.  The triangular criterion it cites needs
`A(i+1,...,i+k; 1,...,k) > 0` for `0 <= i <= N-k` and `1 <= k <= N`, the minor
at offset `i` and size `k` being `R_{k,i}`; the offset-zero ones are
unitriangular, so the nontrivial hypotheses are exactly

    R_{r,k} > 0   for  r, k >= 1  with  r + k <= N,

and by the row-set bookkeeping of `prop:app-finite-depth` the straight tests
inside `T_{mu,N}` are exactly those with `h_11(lambda) <= N-1`.  So the proof
delivers a graded statement:

    (D_N)   rectangles with r + k <= N positive  ==>  S_lambda > 0
            for every lambda with h_11(lambda) <= N-1.

Three things are checked, exactly over the rationals.

  1.  The index convention, so nothing below rests on `R_{i,k}` where the
      criterion wants `R_{k,i}`.

  2.  `(D_N)` is not a quantifier tidy: the supersymmetric-hook family with
      `a = b = M` equal parameter counts has `R_{r,k} = 0` exactly when
      `r > M` and `k > M`, so the *global* hypothesis of
      `prop:app-strict-rectangles` fails for every such symbol while the
      hypothesis of `(D_N)` holds for every `N <= 2M+1`.  The conclusion
      reached there --- strict positivity of every straight test with
      `h_11 <= 2M` --- is unavailable from the global proposition.

  3.  `(D_N)` is sharp in its depth on that same family: the rectangle
      `R_{M+1,M+1} = S_{((M+1)^{M+1})}` is a straight test of largest hook
      length exactly `2M+1`, and it vanishes.  So `h_11 <= N-1` cannot be
      relaxed to `h_11 <= N` at `N = 2M+1`, and the witness that shows the
      widening has content is the same one that pins its reach.

  4.  `(D_N)` on sequences that are not Schur specializations, so the
      implication is tested where it is not tautological.

Exact rational arithmetic throughout; no floating point.
"""

from __future__ import annotations

import random
from fractions import Fraction

# ---------------------------------------------------------------- determinants


def dget(d, j):
    """Coefficient sequence padded with zeros outside its range."""
    if j < 0 or j >= len(d):
        return Fraction(0)
    return d[j]


def det_frac(rows):
    """Exact determinant by Gaussian elimination over the rationals."""
    n = len(rows)
    if n == 0:
        return Fraction(1)
    a = [list(r) for r in rows]
    det = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if a[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            det = -det
        det *= a[c][c]
        inv = Fraction(1) / a[c][c]
        for i in range(c + 1, n):
            f = a[i][c] * inv
            if f != 0:
                for j in range(c, n):
                    a[i][j] -= f * a[c][j]
    return det


def rectangle(d, r, k):
    """R_{r,k} = S_{(k^r)} = det[d_{k+j-i}]_{i,j=0}^{r-1} of eq:app-Rrk."""
    return det_frac([[dget(d, k + j - i) for j in range(r)] for i in range(r)])


def jacobi_trudi(d, lam):
    """S_lambda = det[d_{lambda_i - i + j}]_{i,j=1}^{l(lambda)}."""
    r = len(lam)
    return det_frac([[dget(d, lam[i] - (i + 1) + (j + 1)) for j in range(r)]
                     for i in range(r)])


def sub_minor(d, rows, cols):
    """Minor of T = [d_{i-j}] on the given row and column index sets."""
    return det_frac([[dget(d, i - j) for j in cols] for i in rows])


def hook(lam):
    """h_11(lambda) = lambda_1 + l(lambda) - 1, and 0 for the empty partition."""
    return 0 if not lam else lam[0] + len(lam) - 1


def partitions_with_hook_le(H):
    """Nonempty partitions with h_11 <= H, from the beta-set bijection.

    A subset S = {i_1 < ... < i_r} of {1,...,H} gives lambda_u = i_{r+1-u} - r + u.
    There are 2^H - 1 of them, which is the count of prop:app-finite-depth at
    N = H + 1.
    """
    out = []
    for mask in range(1, 1 << H):
        S = [i + 1 for i in range(H) if mask >> i & 1]
        r = len(S)
        lam = [S[r - u] - r + u for u in range(1, r + 1)]
        assert lam == sorted(lam, reverse=True) and lam[-1] >= 1, (S, lam)
        assert hook(lam) <= H, (S, lam)
        out.append(tuple(lam))
    assert len(out) == (1 << H) - 1 == len(set(out)), (H, len(out))
    return out


# ------------------------------------------------- 1. the index convention


def check_index_convention(trials=200, seed=20260820):
    """The criterion's minor at offset i and size k is R_{k,i}, not R_{i,k}."""
    rng = random.Random(seed)
    asymmetric = 0
    for _ in range(trials):
        N = 8
        d = [Fraction(1)] + [Fraction(rng.randint(-6, 12), rng.randint(1, 5))
                             for _ in range(N)]
        for k in range(1, 5):
            for i in range(0, 5):
                lhs = sub_minor(d, range(i, i + k), range(0, k))
                assert lhs == rectangle(d, k, i), (k, i, lhs)
                if i >= 1 and rectangle(d, k, i) != rectangle(d, i, k):
                    asymmetric += 1
        for k in range(1, 5):
            assert rectangle(d, k, 0) == 1, k
    assert asymmetric > 0, "R_{k,i} = R_{i,k} on every draw; the order would not matter"
    print("1. minor(T; rows i..i+k-1, cols 0..k-1) = R_{k,i}, and R_{k,0} = 1  OK")
    print("   R_{k,i} != R_{i,k} on %d of the sampled cells, so the order is"
          " load-bearing" % asymmetric)


# --------------------------------------- 2/3. the supersymmetric-hook witness


def dhat_super(alpha, beta, n_max):
    """Coefficients of prod_i (1 + alpha_i z) / prod_j (1 - beta_j z).

    A finite rational Schoenberg--Edrei specialization with `a = len(alpha)`
    numerator and `b = len(beta)` denominator variables.
    """
    d = [Fraction(1)] + [Fraction(0)] * n_max
    for a in alpha:
        d = [d[n] + (a * d[n - 1] if n >= 1 else Fraction(0))
             for n in range(n_max + 1)]
    for b in beta:
        out = [Fraction(0)] * (n_max + 1)
        for n in range(n_max + 1):
            out[n] = d[n] + (b * out[n - 1] if n >= 1 else Fraction(0))
        d = out
    assert d[0] == 1
    return d


def check_supersymmetric_hook(Ms=(1, 2, 3)):
    """R_{r,k} = 0 exactly on r > M and k > M when a = b = M."""
    params = {
        1: ([Fraction(2)], [Fraction(3)]),
        2: ([Fraction(2), Fraction(5, 3)], [Fraction(3), Fraction(7, 4)]),
        3: ([Fraction(2), Fraction(5, 3), Fraction(9, 7)],
            [Fraction(3), Fraction(7, 4), Fraction(11, 9)]),
    }
    for M in Ms:
        alpha, beta = params[M]
        assert len(alpha) == len(beta) == M
        R_MAX = 2 * M + 3
        d = dhat_super(alpha, beta, 2 * R_MAX + 4)
        for r in range(1, R_MAX + 1):
            for k in range(1, R_MAX + 1):
                val = rectangle(d, r, k)
                if r > M and k > M:
                    assert val == 0, ("hook cell nonzero", M, r, k, val)
                else:
                    assert val > 0, ("off-hook cell not positive", M, r, k, val)
        # The global hypothesis of prop:app-strict-rectangles fails.
        assert rectangle(d, M + 1, M + 1) == 0, M
        # The hypothesis of (D_N) holds for every N <= 2M+1.
        N = 2 * M + 1
        for r in range(1, N + 1):
            for k in range(1, N + 1 - r + 1):
                if r + k <= N:
                    assert rectangle(d, r, k) > 0, ("depth hypothesis fails", M, r, k)
        # ... and fails at N = 2M+2, the first depth that reaches the hook.
        assert any(rectangle(d, r, k) == 0
                   for r in range(1, 2 * M + 3) for k in range(1, 2 * M + 3)
                   if r + k <= 2 * M + 2), M
        # The conclusion of (D_N) at N = 2M+1: every straight test with
        # h_11 <= 2M is strictly positive.  Nonempty, and unreachable from the
        # global proposition, whose hypothesis just failed.
        lams = partitions_with_hook_le(2 * M)
        for lam in lams:
            assert jacobi_trudi(d, lam) > 0, ("conclusion fails", M, lam)
        # Sharpness of the depth: h_11 = 2M+1 already carries a vanishing test.
        big = tuple([M + 1] * (M + 1))
        assert hook(big) == 2 * M + 1, (M, big, hook(big))
        assert jacobi_trudi(d, big) == 0, (M, big)
        assert jacobi_trudi(d, big) == rectangle(d, M + 1, M + 1), M
        print("2. a = b = %d:  R_{r,k} = 0 exactly on r,k > %d;"
              "  global hypothesis FAILS (R_{%d,%d} = 0)"
              % (M, M, M + 1, M + 1))
        print("   depth hypothesis HOLDS at N = %d and fails at N = %d;"
              "  %d straight tests with h_11 <= %d, all > 0"
              % (2 * M + 1, 2 * M + 2, len(lams), 2 * M))
        print("3. depth is sharp: S_{(%d^%d)} = 0 with h_11 = %d = N,"
              " so h_11 <= N-1 cannot be relaxed"
              % (M + 1, M + 1, 2 * M + 1))


# ------------------------------------------- 4. (D_N) off the Schur locus


def complete_homogeneous(x, n_max):
    """h_0, ..., h_{n_max} of the variables x, exactly."""
    h = [Fraction(1)] + [Fraction(0)] * n_max
    for v in x:
        for n in range(1, n_max + 1):
            h[n] += v * h[n - 1]
    return h


def check_graded_implication(N=6, trials=4000, seed=20260821):
    """(D_N) tested on perturbed sequences, which are not Schur specializations."""
    rng = random.Random(seed)
    lams = partitions_with_hook_le(N - 1)
    kept = 0
    perturbed = 0
    for _ in range(trials):
        LEN = N + 3
        x = [Fraction(rng.randint(1, 20), rng.randint(1, 8))
             for _ in range(rng.randint(N, N + 4))]
        d = complete_homogeneous(x, LEN)
        eps = [Fraction(1)] + [Fraction(rng.randint(985, 1015), 1000)
                               for _ in range(LEN)]
        d = [d[n] * eps[n] for n in range(LEN + 1)]
        if any(e != 1 for e in eps[1:]):
            perturbed += 1
        # The depth-N screen: only r + k <= N, nothing larger.
        if any(rectangle(d, r, k) <= 0
               for r in range(1, N) for k in range(1, N - r + 1)):
            continue
        kept += 1
        for lam in lams:
            s = jacobi_trudi(d, lam)
            assert s > 0, (lam, s, d)
    assert kept >= 20, "only %d sequences cleared the depth-%d screen" % (kept, N)
    print("4. depth-%d screen (r + k <= %d only)  =>  S_lambda > 0 for all"
          " %d shapes with h_11 <= %d   (%d of %d perturbed)  OK"
          % (N, N, len(lams), N - 1, kept, perturbed))


if __name__ == "__main__":
    check_index_convention()
    check_supersymmetric_hook()
    check_graded_implication()
    print()
    print("PASS")
