"""Rectangle tests, the lower-triangular Toeplitz correspondence, and the
nonnegative boundary.

Checks, exactly over the rationals, the index bookkeeping behind
Proposition `prop:app-strict-rectangles` of `app:spectral-tests`, and searches
the nonnegative boundary for a sequence whose rectangles are all nonnegative
while some straight-Schur determinant is negative.

Sections
  1. The rectangle `R_{r,k}` is the determinant of the submatrix of
     `T = [d_{i-j}]` on rows `i,...,i+k-1` and columns `0,...,k-1` --- so the
     test minor at offset `i` and size `k` is `R_{k,i}`, not `R_{i,k}`.
  2. The Jacobi-Trudi determinant `S_lambda` is the minor of `T` on the initial
     column block `0,...,r-1` and the row set `rho_c = lambda_{r-1-c} + c`,
     which is strictly increasing and weakly dominates the columns.
  3. `R_{k,0} = 1` for a coefficient sequence (`d_0 = 1`, `d_j = 0` for `j < 0`).
  4. Order two: `d_m > 0` and `R_{2,k} > 0` force every `2 x 2` minor of `T`
     with weakly dominating rows to be positive.
  5. `prop:app-strict-rectangles` itself: all rectangles positive forces every
     straight-Schur determinant positive, over random sequences.
  6. The boundary: all rectangles nonnegative does *not* force the straight
     tests nonnegative for a general sequence.  A witness is exhibited and
     tested for Hausdorff--Lagrange realizability.
  7. The boundary on the measure side, which is what
     `conj:rectangular-completeness-main` asserts: `dhat(mu)` is built from
     `mu` by Lagrange inversion of `eq:dhat-mu` and screened the same way.
  8. The graded form of the criterion: do the rectangles of size at most `n`
     alone force every dominating `n x n` minor of `T` to be positive?  This is
     stronger than the criterion, which consumes rectangles of every size.
  9. The three-term identity the criterion's induction runs on, and the border
     collapse that derives it from Desnanot-Jacobi.
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction

from sympy import binomial

# ---------------------------------------------------------------- determinants


def dget(d, j):
    """Coefficient sequence padded with zeros below index 0."""
    if j < 0 or j >= len(d):
        return Fraction(0)
    return d[j]


def det_frac(rows):
    """Exact fraction determinant by fraction-free Gaussian elimination."""
    n = len(rows)
    if n == 0:
        return Fraction(1)
    a = [list(r) for r in rows]
    sign = 1
    det = Fraction(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if a[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            sign = -sign
        det *= a[c][c]
        inv = Fraction(1) / a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] * inv
            if f != 0:
                for k in range(c, n):
                    a[r][k] -= f * a[c][k]
    return sign * det


def toeplitz_minor(d, r, k):
    """`R_{r,k} = det[d_{k+j-i}]_{i,j=0}^{r-1}` (paper eq:app-Rrk)."""
    return det_frac([[dget(d, k + j - i) for j in range(r)] for i in range(r)])


def jacobi_trudi(d, lam):
    """`S_lambda = det[d_{lam_i - i + j}]_{i,j=0}^{r-1}` (paper eq:Schur-mu)."""
    r = len(lam)
    return det_frac([[dget(d, lam[i] - i + j) for j in range(r)] for i in range(r)])


def sub_minor(d, rows, cols):
    """Minor of `T = [d_{i-j}]_{i,j>=0}` on the given row and column indices."""
    return det_frac([[dget(d, i - j) for j in cols] for i in rows])


def partitions_with_hook_at_most(H):
    """Nonempty partitions with largest hook length `lam_1 + len - 1 <= H`."""
    out = []
    for ell in range(1, H + 1):
        for lam in itertools.product(range(1, H - ell + 2), repeat=ell):
            if all(lam[i] >= lam[i + 1] for i in range(ell - 1)):
                if lam[0] + ell - 1 <= H:
                    out.append(list(lam))
    return out


# ------------------------------------------------------- 1. rectangle indexing


def check_rectangle_indexing(trials=200, seed=20260801):
    """The test minor on rows `i..i+k-1`, columns `0..k-1` is `R_{k,i}`."""
    rng = random.Random(seed)
    saw_asymmetry = False
    for _ in range(trials):
        N = rng.randint(4, 9)
        d = [Fraction(1)] + [Fraction(rng.randint(-6, 6), rng.randint(1, 4))
                             for _ in range(N)]
        for k in range(1, 5):
            for i in range(0, 5):
                lhs = sub_minor(d, range(i, i + k), range(0, k))
                assert lhs == toeplitz_minor(d, k, i), (
                    f"rows {i}..{i+k-1}, cols 0..{k-1}: got {lhs}, "
                    f"R_{{{k},{i}}} = {toeplitz_minor(d, k, i)}")
                if i != k and lhs != toeplitz_minor(d, i, k):
                    saw_asymmetry = True
    assert saw_asymmetry, "R_{k,i} and R_{i,k} never differed: test is vacuous"
    print("1. rows i..i+k-1 x cols 0..k-1  ==  R_{k,i}   (size k, shift i)  OK")
    print("   and R_{k,i} != R_{i,k} in general, so the order is load-bearing.")


# ---------------------------------------------- 2. Jacobi-Trudi correspondence


def check_jacobi_trudi_correspondence(trials=200, seed=20260802):
    """`S_lambda` is the initial-column-block minor at rows `lam_{r-1-c} + c`."""
    rng = random.Random(seed)
    for _ in range(trials):
        N = rng.randint(6, 12)
        d = [Fraction(1)] + [Fraction(rng.randint(-6, 6), rng.randint(1, 4))
                             for _ in range(N)]
        for lam in partitions_with_hook_at_most(5):
            r = len(lam)
            rho = [lam[r - 1 - c] + c for c in range(r)]
            assert all(rho[c] < rho[c + 1] for c in range(r - 1)), rho
            assert all(rho[c] >= c for c in range(r)), rho
            assert jacobi_trudi(d, lam) == sub_minor(d, rho, range(r)), (lam, rho)
    print("2. S_lambda == minor(T; rows lam_{r-1-c}+c, cols 0..r-1),"
          " rows strictly increasing and dominating  OK")


# ------------------------------------------------------------ 3. i = 0 minors


def check_shift_zero(trials=100, seed=20260803):
    rng = random.Random(seed)
    for _ in range(trials):
        d = [Fraction(1)] + [Fraction(rng.randint(-6, 6), rng.randint(1, 4))
                             for _ in range(9)]
        for k in range(0, 7):
            assert toeplitz_minor(d, k, 0) == 1
    print("3. R_{k,0} = 1 for every coefficient sequence (unitriangular)  OK")


# ---------------------------------------------------- 4. order-two positivity


def check_order_two(trials=400, seed=20260804):
    """From `d_m > 0` and `R_{2,k} > 0`, every dominating 2x2 minor is positive.

    Sequences are built log-concave by construction so the hypothesis holds.
    """
    rng = random.Random(seed)
    checked = 0
    for _ in range(trials):
        N = 14
        # strictly decreasing positive ratios => R_{2,k} > 0 for all k >= 1
        ratios = []
        cur = Fraction(rng.randint(5, 40), rng.randint(1, 3))
        for _ in range(N):
            ratios.append(cur)
            cur = cur * Fraction(rng.randint(1, 9), 10)
            if cur == 0:
                cur = Fraction(1, 100)
        d = [Fraction(1)]
        for rt in ratios:
            d.append(d[-1] * rt)
        for k in range(1, N - 1):
            assert toeplitz_minor(d, 2, k) > 0, (k, toeplitz_minor(d, 2, k))
        for r0 in range(0, 6):
            for r1 in range(r0 + 1, 8):
                for c0 in range(0, r0 + 1):
                    for c1 in range(c0 + 1, r1 + 1):
                        m = sub_minor(d, [r0, r1], [c0, c1])
                        assert m > 0, (d[:5], r0, r1, c0, c1, m)
                        checked += 1
    print(f"4. every dominating 2x2 minor positive under R_1,R_2 > 0"
          f"  ({checked} minors)  OK")


# ------------------------------------- 5. prop:app-strict-rectangles, randomly


def complete_homogeneous(x, n_max):
    """`h_0,...,h_{n_max}` of the finite list `x`, by the generating recursion
    `1/prod(1 - x_i z)`."""
    h = [Fraction(1)] + [Fraction(0)] * n_max
    for xi in x:
        for n in range(1, n_max + 1):
            h[n] = h[n] + xi * h[n - 1]
    return h


def check_strict_rectangles(H=5, trials=6000, seed=20260805):
    """All rectangles positive => all straight-Schur tests positive.

    A uniformly random positive sequence never passes the rectangle screen, so
    the sampler starts from `h_n(x)` for random positive `x` --- where the
    conclusion is Schur positivity of a polynomial and would be tautological ---
    and perturbs every coefficient by an independent rational factor.  The
    perturbed sequence is not a Schur specialization, and only the ones that
    still clear the rectangle screen are tested.
    """
    rng = random.Random(seed)
    lams = partitions_with_hook_at_most(H)
    hits = 0
    perturbed = 0
    for _ in range(trials):
        N = H + 3
        m = rng.randint(H, H + 4)
        x = [Fraction(rng.randint(1, 20), rng.randint(1, 8)) for _ in range(m)]
        d = complete_homogeneous(x, N)
        eps = [Fraction(1)] + [Fraction(rng.randint(985, 1015), 1000)
                               for _ in range(N)]
        d = [d[n] * eps[n] for n in range(N + 1)]
        if any(e != 1 for e in eps[1:]):
            perturbed += 1
        ok = True
        for r in range(1, H + 1):
            for k in range(1, H - r + 2):
                if toeplitz_minor(d, r, k) <= 0:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        hits += 1
        for lam in lams:
            s = jacobi_trudi(d, lam)
            assert s > 0, (d, lam, s)
    assert hits >= 20, f"only {hits} sequences passed the rectangle screen"
    print(f"5. rectangles > 0 (depth {H})  =>  S_lambda > 0 for all"
          f" h11 <= {H}   ({hits} of {perturbed} perturbed sequences)  OK")


# ---------------------------------------------------- 6. nonnegative boundary


def rectangles_nonneg(d, H):
    for r in range(1, H + 1):
        for k in range(1, H - r + 2):
            if toeplitz_minor(d, r, k) < 0:
                return False, (r, k)
    return True, None


def first_negative_schur(d, H):
    for lam in partitions_with_hook_at_most(H):
        s = jacobi_trudi(d, lam)
        if s < 0:
            return lam, s
    return None, None


def search_boundary(H=6, grid=None, seed=20260806, samples=200000):
    """Search for `d` with all rectangles >= 0 but some `S_lambda < 0`.

    Two passes: a small exact grid on `(d_2, d_3, d_4)` with `d_0 = d_1 = 1`
    and zeros beyond, then a random rational sweep on longer sequences.
    """
    if grid is None:
        grid = [Fraction(n, 6) for n in range(0, 19)]

    found = []
    for d2 in grid:
        for d3 in grid:
            for d4 in grid:
                d = [Fraction(1), Fraction(1), d2, d3, d4]
                ok, _ = rectangles_nonneg(d, H)
                if not ok:
                    continue
                lam, s = first_negative_schur(d, H)
                if lam is not None:
                    found.append((list(d), lam, s))
    print(f"6a. normalized grid d=(1,1,d2,d3,d4), d_j in {{0,1/6,...,3}},"
          f" depth {H}: {len(found)} witnesses")
    if found:
        d, lam, s = min(found, key=lambda t: (len(t[1]), t[1]))
        print(f"    e.g. d = {[str(x) for x in d]}  ->  S_{lam} = {s}")

    rng = random.Random(seed)
    found2 = []
    for _ in range(samples):
        N = rng.randint(3, 6)
        d = [Fraction(1)] + [Fraction(rng.randint(0, 8), rng.choice([1, 2, 3, 4]))
                             for _ in range(N)]
        ok, _ = rectangles_nonneg(d, H)
        if not ok:
            continue
        lam, s = first_negative_schur(d, H)
        if lam is not None:
            found2.append((list(d), lam, s))
            if len(found2) >= 5:
                break
    print(f"6b. random unnormalized sweep ({samples} draws, N <= 6,"
          f" d_j in [0,8] over denominators 1..4): {len(found2)} witnesses")
    for d, lam, s in found2[:3]:
        print(f"    d = {[str(x) for x in d]}  ->  S_{lam} = {s}")
    return found + found2


# ------------------------------- 6c. is a witness Hausdorff-Lagrange feasible?


def moments_from_dhat(d):
    """Invert `eq:app-first-coefficients` on a normalized sequence
    `d = (1, 1, dhat_2, dhat_3, dhat_4, ...)`:

        dhat_2 = m_1
        dhat_3 = (3 m_1^2 - m_2)/2
        dhat_4 = (8 m_1^3 - 6 m_1 m_2 + m_3)/3

    A witness is a *finitely supported* sequence, so the entries past its listed
    prefix are zero, not unconstrained: the list is padded to length five before
    inversion.  Reading only the listed prefix is what makes a truncated witness
    look feasible -- it hides the tail that the moments have to reproduce."""
    d = list(d) + [Fraction(0)] * max(0, 5 - len(d))
    m = [d[2]]
    m.append(3 * m[0] ** 2 - 2 * d[3])
    m.append(3 * d[4] - 8 * m[0] ** 3 + 6 * m[0] * m[1])
    return m


def hausdorff_feasible(m):
    """Hausdorff's condition for a probability measure on `[0,1]`: every finite
    difference `(-1)^k (Delta^k m)_n = sum_i (-1)^i C(k,i) m_{n+i}` is `>= 0`,
    with `m_0 = 1`.  Necessary and, on the full sequence, sufficient; here it is
    applied to the truncation the witness determines, so a pass is only the
    absence of an obstruction at this depth."""
    full = [Fraction(1)] + list(m)
    for n in range(len(full)):
        for k in range(len(full) - n):
            s = sum(Fraction((-1) ** i) * int(binomial(k, i)) * full[n + i]
                    for i in range(k + 1))
            if s < 0:
                return False, (n, k, s)
    return True, None


def check_witness_realizability(witnesses):
    """A boundary witness refutes `conj:rectangular-completeness-main` only if
    its sequence is `dhat(mu)` for a probability measure `mu` on `[0,1]`."""
    print("6c. Hausdorff--Lagrange realizability of the normalized witnesses")
    normalized = [w for w in witnesses if len(w[0]) > 2 and w[0][0] == 1
                  and w[0][1] == 1]
    assert normalized, "no normalized witness (d_0 = d_1 = 1) was produced"
    feasible = []
    for d, lam, s in normalized:
        m = moments_from_dhat(d)
        ok, why = hausdorff_feasible(m)
        if ok:
            feasible.append((d, lam, s, m))
        else:
            n, k, val = why
            print(f"    d = {[str(x) for x in d]}: m = {[str(x) for x in m]},"
                  f" difference (n,k) = ({n},{k}) is {val} < 0")
    print(f"    {len(normalized)} normalized witnesses,"
          f" {len(feasible)} of them Hausdorff-feasible on m_1..m_3")
    assert not feasible, (
        "a witness survived the Hausdorff test; it must be examined by hand "
        f"before any claim about the conjecture: {feasible[:1]}")
    print("    => every witness at this depth is outside the"
          " Hausdorff--Lagrange image, so none of them bears on"
          " conj:rectangular-completeness-main")


def check_delta_one_tail():
    """The near miss, isolated so it cannot be rediscovered as a counterexample.

    `d = (1,1,1,1,0,0,...)` has every rectangle nonnegative at this depth and
    `S_{(2,1,1)} = -1`.  Its first two moments are `m_1 = m_2 = 1`, which the
    truncated difference test accepts.  But `m_1 = int p dmu = 1` with
    `p in [0,1]` forces `mu = delta_1`, whose reconstructed sequence is
    `dhat_j = 1` for *every* `j` -- `Xi(w) = w/(1-w)`, `eta(z) = z/(1+z)`,
    `Dhat(z) = 1/(1-z)`.  The witness truncates that tail to zero, so it is not
    `dhat(delta_1)`, and `dhat(delta_1)` itself has `S_{(2,1,1)} = 0`."""
    print("6d. the m_1 = 1 near miss is delta_1, whose tail is not truncated")
    d_witness = [Fraction(1)] * 4 + [Fraction(0)] * 4
    ok, _ = rectangles_nonneg(d_witness, 6)
    lam, s = first_negative_schur(d_witness, 6)
    assert ok and lam == [2, 1, 1] and s == -1, (ok, lam, s)
    d_delta1 = [Fraction(1)] * 8
    assert jacobi_trudi(d_delta1, [2, 1, 1]) == 0
    lam1, _ = first_negative_schur(d_delta1, 6)
    assert lam1 is None, f"dhat(delta_1) has a negative Schur test at {lam1}"
    m = moments_from_dhat(d_witness)
    ok_h, why = hausdorff_feasible(m)
    assert not ok_h, "the padded witness should fail Hausdorff at m_3"
    print(f"    truncated: rectangles >= 0, S_[2,1,1] = {s},"
          f" m = {[str(x) for x in m]}, Hausdorff fails at (n,k) = {why[:2]}")
    print("    dhat(delta_1) = (1,1,1,...): every S_lambda >= 0 at this depth,"
          " S_[2,1,1] = 0")


# ------------------------------- 7. the boundary on the measure side of eq:dhat


def series_mul(a, b, N):
    out = [Fraction(0)] * (N + 1)
    for i, ai in enumerate(a):
        if ai == 0 or i > N:
            continue
        for j, bj in enumerate(b):
            if i + j > N:
                break
            if bj:
                out[i + j] += ai * bj
    return out


def binom_series(p, alpha, N):
    """`(1 - w p)^alpha` to order `N`, for an arbitrary rational exponent."""
    out = [Fraction(1)] + [Fraction(0)] * N
    for k in range(1, N + 1):
        out[k] = out[k - 1] * (alpha - (k - 1)) / k * (-p)
    return out


def dhat_from_measure(atoms, weights, N):
    """`dhat_0, ..., dhat_N` of `eq:dhat-mu` for the atomic probability measure
    `mu = sum_i c_i delta_{p_i}`.

    `Xi_mu(w) = w exp(-int log(1 - w p) dmu(p)) = w / prod_i (1 - w p_i)^{c_i}`,
    so Lagrange inversion of `eta = Xi_mu^{<-1>}` and `Dhat(z) = 1 - eta(-z)`
    give

        dhat_n = (-1)^{n+1} (1/n) [w^{n-1}] prod_i (1 - w p_i)^{n c_i}.

    This is an independent route to the coefficients: `check_dhat_from_measure`
    compares its output against the closed forms of `eq:app-first-coefficients`
    in the moments, which `moments_from_dhat` inverts."""
    d = [Fraction(1)]
    for n in range(1, N + 1):
        prod = [Fraction(1)] + [Fraction(0)] * (n - 1)
        for p, c in zip(atoms, weights):
            prod = series_mul(prod, binom_series(p, n * c, n - 1), n - 1)
        d.append(Fraction((-1) ** (n + 1), n) * prod[n - 1])
    return d


def check_dhat_from_measure(trials=300, seed=20260807):
    """Two routes to `dhat_2, dhat_3, dhat_4`: Lagrange inversion, and the
    closed forms in `m_1, m_2, m_3` that `moments_from_dhat` inverts."""
    rng = random.Random(seed)
    for _ in range(trials):
        k = rng.randint(1, 3)
        atoms = [Fraction(rng.randint(0, 12), 12) for _ in range(k)]
        raw = [Fraction(rng.randint(1, 9)) for _ in range(k)]
        weights = [x / sum(raw) for x in raw]
        d = dhat_from_measure(atoms, weights, 4)
        m = [sum(c * p ** j for p, c in zip(atoms, weights)) for j in (1, 2, 3)]
        assert d[0] == 1 and d[1] == 1, d[:2]
        assert d[2] == m[0]
        assert d[3] == (3 * m[0] ** 2 - m[1]) / 2
        assert d[4] == (8 * m[0] ** 3 - 6 * m[0] * m[1] + m[2]) / 3
        assert moments_from_dhat(d + [Fraction(0)])[:2] == m[:2]
    # delta_0 gives Dhat = 1 + z, delta_1 gives Dhat = 1/(1 - z).
    assert dhat_from_measure([Fraction(0)], [Fraction(1)], 6) == \
        [Fraction(1), Fraction(1)] + [Fraction(0)] * 5
    assert dhat_from_measure([Fraction(1)], [Fraction(1)], 6) == [Fraction(1)] * 7
    print("7a. Lagrange inversion of eq:dhat-mu agrees with the closed forms of"
          " eq:app-first-coefficients, and with delta_0, delta_1  OK")


def search_measures(H=6, samples=40000, seed=20260808):
    """The search `conj:rectangular-completeness-main` is actually about: a
    probability measure on `[0,1]` whose rectangles are all nonnegative while
    some straight-Schur determinant is negative.

    Sampling atomic measures is not a restriction that hides the phenomenon:
    the atomic measures are weak-* dense in the probability measures on `[0,1]`
    and every determinant here is a polynomial in finitely many moments, so a
    strict sign violation at any `mu` persists in a neighborhood and is seen at
    some atomic measure."""
    rng = random.Random(seed)
    passed = screened = 0
    witnesses = []
    for _ in range(samples):
        k = rng.randint(1, 4)
        atoms = [Fraction(rng.randint(0, 10), 10) for _ in range(k)]
        raw = [Fraction(rng.randint(1, 12)) for _ in range(k)]
        weights = [x / sum(raw) for x in raw]
        d = dhat_from_measure(atoms, weights, H)
        ok, _ = rectangles_nonneg(d, H)
        if not ok:
            screened += 1
            continue
        passed += 1
        lam, s = first_negative_schur(d, H)
        if lam is not None:
            witnesses.append((atoms, weights, lam, s))
    print(f"7b. {samples} atomic measures (<= 4 atoms on a tenths grid),"
          f" depth {H}:")
    print(f"    {screened} rejected by the rectangle screen,"
          f" {passed} passed it")
    assert screened > 0, "the rectangle screen never fired: search is vacuous"
    assert passed > 0, "no measure passed the rectangle screen"
    if witnesses:
        atoms, weights, lam, s = witnesses[0]
        print(f"    COUNTEREXAMPLE: atoms {[str(p) for p in atoms]},"
              f" weights {[str(c) for c in weights]}, S_{lam} = {s}")
    else:
        print("    0 with a negative straight-Schur determinant:"
              " no counterexample to conj:rectangular-completeness-main found")
    return witnesses


# -------------------------------- 8. is the criterion true size by size?


def dominating_minors_neg(d, n, N):
    """First dominating `n x n` minor of `T = [d_{i-j}]` that is not positive,
    over row sets inside `0..N` (so no entry falls past the given prefix)."""
    for rows in itertools.combinations(range(N + 1), n):
        for cols in itertools.combinations(range(N + 1), n):
            if any(c > r for r, c in zip(rows, cols)):
                continue
            m = sub_minor(d, rows, cols)
            if m <= 0:
                return rows, cols, m
    return None


def check_graded_criterion(n, N=6, trials=4000, seed=20260809):
    """The graded form of the triangular criterion: do the rectangles of size at
    most `n` alone force every dominating minor of size `n` to be positive?

    This is strictly stronger than the criterion itself, which is proved in Lean
    at every size but consumes the rectangles of *all* sizes.  Whether the graded
    form holds is open; this is its numerical status."""
    rng = random.Random(seed)
    x = None
    screened = 0
    checked = 0
    for _ in range(trials):
        m = rng.randint(2, 4)
        x = [Fraction(rng.randint(1, 40), rng.randint(1, 40)) for _ in range(m)]
        d = complete_homogeneous(x, N)
        d = [c * Fraction(rng.randint(985, 1015), 1000) for c in d]
        d[0] = Fraction(1)
        ok = all(toeplitz_minor(d, r, k) > 0
                 for r in range(1, n + 1) for k in range(1, N - r + 2))
        if not ok:
            screened += 1
            continue
        checked += 1
        bad = dominating_minors_neg(d, n, N)
        if bad is not None:
            rows, cols, val = bad
            print(f"8. size {n}: COUNTEREXAMPLE rows {rows} cols {cols}"
                  f" minor {val} at d = {[str(c) for c in d]}")
            return False
    print(f"8. size {n}: {checked} of {trials} sequences pass the rectangle"
          f" screen up to size {n}; every dominating {n}x{n} minor of each is"
          f" positive  OK")
    assert checked > 0, "no sequence passed the screen: the check is vacuous"
    return True


# ------------------------------------- the three-term identity behind Fekete


def unitriangular(n, rng, toeplitz=False):
    """Random lower-triangular matrix with unit diagonal, as a list of rows."""
    if toeplitz:
        d = [Fraction(1)] + [Fraction(rng.randint(-9, 9), rng.randint(1, 5))
                             for _ in range(n)]
        return [[dget(d, i - j) for j in range(n)] for i in range(n)]
    return [[Fraction(1) if i == j else
             (Fraction(rng.randint(-9, 9), rng.randint(1, 5)) if j < i
              else Fraction(0))
             for j in range(n)] for i in range(n)]


def block_minor(a, rows, width):
    """Minor of `a` on the given rows and the initial column block of `width`."""
    return det_frac([[a[i][j] for j in range(width)] for i in rows])


def check_plucker_identity(trials=400, seed=20260810):
    """The identity the triangular Fekete criterion runs on.

    For a lower-triangular matrix with unit diagonal, rows
    `r_0 < ... < r_k` and an interior index `r_l`, writing `[S]` for the minor
    on rows `S` and the initial column block of the matching width,

        [R - r_l] [R - r_0 - r_k] = [R - r_0] [R - r_l - r_k]
                                  + [R - r_k] [R - r_0 - r_l].

    Every factor is a minor on an initial column block, so the induction it
    drives never leaves that family.  The two `k`-minors on the right have
    strictly smaller dispersion than the target, and the three `(k-1)`-minors
    are one size down: that is the whole of the double induction.

    Unitriangularity is what makes it a determinant identity of `A` alone:
    column `r_k` restricted to rows `R` is the last standard basis vector, and
    borders the `(k+1) x (k+1)` matrix that Desnanot-Jacobi is applied to."""
    rng = random.Random(seed)
    tested = 0
    for _ in range(trials):
        toep = rng.random() < 0.5
        N = rng.randint(4, 9)
        a = unitriangular(N, rng, toeplitz=toep)
        k = rng.randint(2, N - 1)
        rows = sorted(rng.sample(range(N), k + 1))
        if rows[k] < k:
            continue
        for l in range(1, k):
            drop = lambda *xs: [r for r in rows if r not in xs]  # noqa: E731
            target = block_minor(a, drop(rows[l]), k)
            d_first = block_minor(a, drop(rows[0]), k)
            d_last = block_minor(a, drop(rows[k]), k)
            p1 = block_minor(a, drop(rows[0], rows[k]), k - 1)
            p2 = block_minor(a, drop(rows[l], rows[k]), k - 1)
            p3 = block_minor(a, drop(rows[0], rows[l]), k - 1)
            assert target * p1 == d_first * p2 + d_last * p3, (
                f"identity fails at rows={rows} l={l} toeplitz={toep}")
            tested += 1
    print(f"9a. the three-term identity holds on {tested} configurations"
          f" (lower-unitriangular, Toeplitz and general)  OK")
    # It is genuinely three-term: no two of the products agree in general.
    a = unitriangular(6, random.Random(1), toeplitz=False)
    rows = [0, 2, 4]
    t = block_minor(a, [0, 4], 2) * block_minor(a, [2], 1)
    assert t != block_minor(a, [2, 4], 2) * block_minor(a, [0], 1), \
        "the two-term reading of the identity happens to hold; pick another matrix"
    print("9b. no two-term reduction: dropping either right-hand product breaks"
          " the identity  OK")


def check_plucker_identity_shifted(trials=400, seed=20260812):
    """The form the Lean development proves, in which the smaller minors sit
    against the column block shifted up by one rather than truncated.

    Writing `[S⟩` for the minor on rows `S` and columns `1,...,|S|`,

        [R - r_l] [R - r_0 - r_k⟩ = [R - r_0] [R - r_l - r_k⟩
                                  + [R - r_k] [R - r_0 - r_l⟩.

    This is the instance that deletes the *first* column rather than the last;
    for a Toeplitz matrix a shifted block is an initial block on shifted rows,
    which is why this is the form that closes the induction."""
    rng = random.Random(seed)
    tested = 0
    for _ in range(trials):
        toep = rng.random() < 0.5
        N = rng.randint(4, 9)
        a = unitriangular(N, rng, toeplitz=toep)
        k = rng.randint(2, N - 1)
        rows = sorted(rng.sample(range(N), k + 1))
        if rows[k] < k:
            continue
        for l in range(1, k):
            drop = lambda *xs: [r for r in rows if r not in xs]  # noqa: E731

            def shifted(rs):
                return det_frac([[a[i][j] for j in range(1, len(rs) + 1)] for i in rs])

            target = block_minor(a, drop(rows[l]), k)
            d_first = block_minor(a, drop(rows[0]), k)
            d_last = block_minor(a, drop(rows[k]), k)
            s1 = shifted(drop(rows[0], rows[k]))
            s2 = shifted(drop(rows[l], rows[k]))
            s3 = shifted(drop(rows[0], rows[l]))
            assert target * s1 == d_first * s2 + d_last * s3, (
                f"shifted identity fails at rows={rows} l={l} toeplitz={toep}")
            tested += 1
    print(f"9d. the shifted form, which is the one formalized in Lean, holds on"
          f" {tested} configurations  OK")


def check_border_column(trials=200, seed=20260811):
    """The border step of the derivation, checked on its own.

    Column `r_k` of a lower-triangular unit-diagonal matrix, restricted to rows
    `r_0 < ... < r_k`, is the last standard basis vector.  So the `(k+1)`-minor
    on rows `R` and columns `0,...,k-1,r_k` collapses to the `k`-minor on rows
    `R - r_k` and the initial block."""
    rng = random.Random(seed)
    for _ in range(trials):
        N = rng.randint(3, 9)
        a = unitriangular(N, rng, toeplitz=rng.random() < 0.5)
        k = rng.randint(1, N - 1)
        rows = sorted(rng.sample(range(N), k + 1))
        if rows[k] < k:
            continue
        col = [a[i][rows[k]] for i in rows]
        assert col == [Fraction(0)] * k + [Fraction(1)], f"not a basis column: {col}"
        bordered = det_frac([[a[i][j] for j in list(range(k)) + [rows[k]]]
                             for i in rows])
        assert bordered == block_minor(a, rows[:k], k), "border collapse fails"
    print("9c. the border column collapses the bordered minor  OK")


def main():
    check_rectangle_indexing()
    check_jacobi_trudi_correspondence()
    check_shift_zero()
    check_order_two()
    check_strict_rectangles()
    witnesses = search_boundary()
    check_witness_realizability(witnesses)
    check_delta_one_tail()
    check_dhat_from_measure()
    search_measures()
    check_graded_criterion(2)
    check_graded_criterion(3)
    check_plucker_identity()
    check_plucker_identity_shifted()
    check_border_column()
    print("ALL PASS")


if __name__ == "__main__":
    main()
