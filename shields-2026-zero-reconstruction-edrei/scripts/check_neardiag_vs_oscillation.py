#!/usr/bin/env python3
"""The near-diagonal criterion is sufficient for oscillation and not necessary.

`lean/EdreiRecon/OscillationSpectrum.lean` routes oscillation through `NearDiagPos` -- every
minor whose row and column selections differ by at most one in each position is positive --
which supplies `ChainPos` and hence `IsOscillatory` for a totally nonnegative matrix.  The
tempting reading is that this *reduces* the classical implication "Gantmacher--Krein criterion
implies oscillatory".  It does not, and this script settles the two facts that decide it,
independently of the tree and of `check_oscillation_spectrum.py`.

Sections
  (A)  the chain witness `[[2,1,1],[1,1,1],[0,1,2]]` satisfies the Gantmacher--Krein criterion
       -- every minor of every order nonnegative, determinant one, both off-diagonals positive
  (B)  it is oscillatory: its square is totally positive, and the minimal such power is two
  (C)  its minor on rows {0,1} against columns {1,2} is exactly zero at a near-diagonal index
       pair whose own diagonal entries are both positive.  So the criterion does not imply the
       near-diagonal criterion, and the reading that a minor of a nonsingular totally
       nonnegative matrix is positive as soon as its own diagonal entries are is false
  (D)  the criterion is not vacuous: it does hold at `[[1,1,0],[1,2,1],[0,1,2]]`, on all 17 of
       that matrix's near-diagonal index pairs
  (E)  the paper's own object, re-measured from the symbol: the transfer block
       `K_hat = E_n T_{n,k}^{-1} E_n` restricted to rows 0..m-1 and columns k..n-1, on the two
       strict rank-one strata of `(1+2z)(1+z/3)/(1-z/2)`, where `R = max(a,b) = 2 > k`.  It is
       totally nonnegative, not totally positive, fails the near-diagonal criterion, and is
       nevertheless oscillatory at a small power
  (F)  the failure is not a fact about `K_hat` in general: on the rank-one strata of
       `(1+2z)/((1-z/2)(1-z/4))` and of `e^z` the same construction satisfies the near-diagonal
       criterion outright, so the route closes oscillation there with no classical input
  (G)  what a chain adapted to `K_hat` has to supply: the minor of `K_hat` at an index pair is
       positive on a measured subset of the pairs, and the minimal number of steps joining any
       two selections of size r is r, so the minimal chain length is m - 1 = n - k - 1, which is
       the minimal totally positive power measured in (E)
  (H)  the reduction a chain proof would run on: Jacobi's complementary-minor identity, that a
       minor of `K_hat` times `det T` is the complementary minor of `T`, so every chain step is
       positivity of a minor of the Toeplitz window itself
  (J)  which of those complementary minors the strict skew estimate already reaches: the inner
       shape of the skew test a chain step becomes, measured at every index pair, against the
       single-column shape `SkewHook.skewJacobiTrudi_windowShape_pos` is stated for

  (I)  the step relation the measurement actually points at: every minor of `K_hat` at an index
       pair differing in at most one position is positive on the strata where the near-diagonal
       criterion fails, and conversely.  The two criteria are incomparable, each covers what the
       other misses, and both fail exactly at the terminal rank `k = R` with `gamma = 0`, where
       `thm:transfer` claims no oscillation and none is present

Exact in `Fraction` throughout: no floating point anywhere, so a vanishing minor is a zero and
not a rounding artifact.
"""

import itertools
import sys
from fractions import Fraction as F

FAIL = []


def check(name, cond):
    if not cond:
        FAIL.append(name)
        print("FAIL: %s" % name)


# --------------------------------------------------------------------- exact linear algebra

def det(M):
    """Fraction-exact determinant by sign-tracked Gaussian elimination."""
    k = len(M)
    if k == 0:
        return F(1)
    m = [row[:] for row in M]
    sign, out = F(1), F(1)
    for c in range(k):
        piv = next((r for r in range(c, k) if m[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            sign = -sign
        out *= m[c][c]
        for r in range(c + 1, k):
            f = m[r][c] / m[c][c]
            for cc in range(c, k):
                m[r][cc] -= f * m[c][cc]
    return sign * out


def minor(A, rows, cols):
    return det([[A[i][j] for j in cols] for i in rows])


def all_minors(A):
    """Every minor of every order, keyed by (rows, cols)."""
    n, mm = len(A), len(A[0])
    out = {}
    for r in range(1, min(n, mm) + 1):
        for I in itertools.combinations(range(n), r):
            for J in itertools.combinations(range(mm), r):
                out[(I, J)] = minor(A, I, J)
    return out


def is_TN(A):
    return all(v >= 0 for v in all_minors(A).values())


def is_TP(A):
    return all(v > 0 for v in all_minors(A).values())


def matmul(A, B):
    n, p, q = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(p)) for j in range(q)] for i in range(n)]


def matpow(A, p):
    n = len(A)
    out = [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    for _ in range(p):
        out = matmul(out, A)
    return out


def inverse(A):
    """Fraction-exact inverse by Gauss--Jordan on the augmented matrix."""
    n = len(A)
    m = [A[i][:] + [F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return None
        m[c], m[piv] = m[piv], m[c]
        pivval = m[c][c]
        m[c] = [x / pivval for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [row[n:] for row in m]


def near_diag(I, J):
    """The index pairs `NearDiagPos` quantifies over: |I_a - J_a| <= 1 in every position."""
    return all(abs(i - j) <= 1 for i, j in zip(I, J))


def criterion(A):
    """Gantmacher--Krein: totally nonnegative, nonsingular, both off-diagonals positive."""
    n = len(A)
    return (is_TN(A) and det(A) != 0
            and all(A[i][i + 1] > 0 and A[i + 1][i] > 0 for i in range(n - 1)))


def near_diag_failures(A):
    return sorted((I, J) for (I, J), v in all_minors(A).items() if near_diag(I, J) and v <= 0)


def minimal_TP_power(A, bound=8):
    for p in range(1, bound + 1):
        if is_TP(matpow(A, p)):
            return p
    return None


# ------------------------------------------------ (A) the chain witness meets the criterion

W = [[F(2), F(1), F(1)],
     [F(1), F(1), F(1)],
     [F(0), F(1), F(2)]]

mW = all_minors(W)
check("(A) the witness has 19 minors", len(mW) == 9 + 9 + 1)
check("(A) every minor is nonnegative", all(v >= 0 for v in mW.values()))
check("(A) it is totally nonnegative", is_TN(W))
check("(A) the determinant is one", det(W) == 1)
check("(A) it is nonsingular", det(W) != 0)
check("(A) the subdiagonal is positive", W[1][0] > 0 and W[2][1] > 0)
check("(A) the superdiagonal is positive", W[0][1] > 0 and W[1][2] > 0)
check("(A) so the criterion holds", criterion(W))
check("(A) it is not totally positive", not is_TP(W))
check("(A) exactly two minors vanish: the zero entry and one 2x2",
      sorted(k for k, v in mW.items() if v == 0) == [((0, 1), (1, 2)), ((2,), (0,))])
check("(A) the zero entry is the subdiagonal corner", W[2][0] == 0 and W[0][2] > 0)


# ------------------------------------------------------------ (B) it is honestly oscillatory

W2 = matpow(W, 2)
check("(B) the square is the expected matrix",
      W2 == [[F(5), F(4), F(5)], [F(3), F(3), F(4)], [F(1), F(3), F(5)]])
check("(B) the square is entrywise positive", all(x > 0 for row in W2 for x in row))
check("(B) the square is totally positive", is_TP(W2))
check("(B) so the witness is oscillatory", minimal_TP_power(W) == 2)


# ---------------------------------------------- (C) the near-diagonal criterion fails at it

vanish = minor(W, [0, 1], [1, 2])
check("(C) the minor on rows {0,1} against columns {1,2} is exactly zero", vanish == 0)
check("(C) that index pair is near-diagonal", near_diag((0, 1), (1, 2)))
check("(C) its own diagonal entries are positive", W[0][1] > 0 and W[1][2] > 0)
check("(C) so the near-diagonal criterion fails", near_diag_failures(W) == [((0, 1), (1, 2))])
check("(C) the criterion does not imply the near-diagonal criterion",
      criterion(W) and near_diag_failures(W) != [])
# The same witness refutes the diagonal-entry reading: a minor of a nonsingular totally
# nonnegative matrix need not be positive when its own diagonal entries are.
check("(C) the diagonal-entry reading is refuted",
      is_TN(W) and det(W) != 0 and W[0][1] > 0 and W[1][2] > 0 and vanish == 0)
# And the failure is not an artifact of the top order: the 1x1 near-diagonal minors are fine.
check("(C) every near-diagonal entry is positive",
      all(W[i][j] > 0 for i in range(3) for j in range(3) if abs(i - j) <= 1))


# ------------------------------------------- (D) the near-diagonal criterion is not vacuous

M = [[F(1), F(1), F(0)],
     [F(1), F(2), F(1)],
     [F(0), F(1), F(2)]]

check("(D) the second witness satisfies the criterion", criterion(M))
nd_pairs = [(I, J) for (I, J) in all_minors(M) if near_diag(I, J)]
check("(D) the criterion asks about 17 index pairs", len(nd_pairs) == 7 + 9 + 1)
check("(D) every near-diagonal minor is positive", near_diag_failures(M) == [])
check("(D) the two pairs it does not ask about are the zero entries",
      sorted(k for k in all_minors(M) if not near_diag(*k)) == [((0,), (2,)), ((2,), (0,))])
check("(D) it is oscillatory too", minimal_TP_power(M) is not None)


# ------------------------------------------------------- (E) the paper's own transfer block

def symbol_coeffs(gamma, alphas, betas, N):
    """Coefficients d_0..d_N of e^{gamma z} prod(1 + alpha z) / prod(1 - beta z), exactly."""
    d = [F(0)] * (N + 1)
    g = F(1)
    for m in range(N + 1):
        d[m] = g
        g = g * gamma / (m + 1)
    for a in alphas:
        d = [d[m] + (a * d[m - 1] if m >= 1 else F(0)) for m in range(N + 1)]
    for b in betas:
        out = [F(0)] * (N + 1)
        for m in range(N + 1):
            out[m] = d[m] + (b * out[m - 1] if m >= 1 else F(0))
        d = out
    return d


def toeplitz(d, rows, cols, shift):
    """The block with entry d_{shift + j - i}, zero outside the coefficient range."""
    def dd(m):
        return F(0) if (m < 0 or m >= len(d)) else d[m]
    return [[dd(shift + j - i) for j in range(cols)] for i in range(rows)]


def transfer_block(gamma, alphas, betas, n, k):
    """`K_hat` of eq:K-nk: E_n T_{n,k}^{-1} E_n on rows 0..m-1 and columns k..n-1, m = n - k."""
    d = symbol_coeffs(gamma, alphas, betas, n + k + 4)
    T = toeplitz(d, n, n, k)
    if det(T) == 0:
        return None, None, None
    Tinv = inverse(T)
    Kfull = [[F(-1) ** (i + j) * Tinv[i][j] for j in range(n)] for i in range(n)]
    m = n - k
    Khat = [[Kfull[i][j] for j in range(k, n)] for i in range(m)]
    return Khat, det(T), det(toeplitz(d, k, k, n))


# The symbol of the two strata: two alpha parameters and one beta, so a = 2, b = 1 and the
# rank bound is R = max(a, b) = 2.  Rank k = 1 is strictly below it, which is the hypothesis
# `k < R` under which `thm:transfer` claims oscillation.
GAMMA, ALPHAS, BETAS = F(0), [F(2), F(1, 3)], [F(1, 2)]
R = max(len(ALPHAS), len(BETAS))
check("(E) the rank bound is two", R == 2)

for (n, k) in [(5, 1), (6, 1)]:
    tag = "(E) n=%d k=%d" % (n, k)
    check("%s the rank is below the bound" % tag, k < R)
    Khat, Dnk, Dkn = transfer_block(GAMMA, ALPHAS, BETAS, n, k)
    check("%s the block exists" % tag, Khat is not None)
    if Khat is None:
        continue
    check("%s the stratum is strict" % tag, Dnk > 0 and Dkn > 0)
    check("%s the block is square of size n - k" % tag,
          len(Khat) == n - k and len(Khat[0]) == n - k)
    check("%s it is nonsingular" % tag, det(Khat) != 0)
    check("%s it is totally nonnegative" % tag, is_TN(Khat))
    check("%s it is not totally positive" % tag, not is_TP(Khat))
    ndfail = near_diag_failures(Khat)
    check("%s it fails the near-diagonal criterion" % tag, len(ndfail) > 0)
    check("%s every near-diagonal failure is an exact zero" % tag,
          all(minor(Khat, list(I), list(J)) == 0 for (I, J) in ndfail))
    p = minimal_TP_power(Khat)
    check("%s a small power is totally positive, so it is oscillatory" % tag, p is not None)
    check("%s the minimal power exceeds one" % tag, p is not None and p > 1)
    print("%s: m = %d, det K_hat = %s, minimal TP power = %s" % (tag, n - k, det(Khat), p))
    print("%s: near-diagonal failures %s" % (tag, ndfail))
    zeros = sorted(K for K, v in all_minors(Khat).items() if v == 0)
    print("%s: vanishing minors %s" % (tag, zeros))



# --------------------------- (F) the near-diagonal criterion is not always unavailable at K_hat

# Two more rational strata and one entire one.  The near-diagonal criterion is a statement about
# a particular symbol and stratum, not a property of the construction: it fails at the strata of
# (E) and holds at these.
for (label, gamma, alphas, betas, pts, expect_nd_fail) in [
        ("(1+2z)/((1-z/2)(1-z/4))", F(0), [F(2)], [F(1, 2), F(1, 4)], [(5, 1), (6, 1)], False),
        ("e^z", F(1), [], [], [(5, 1), (6, 1)], False),
        ("(1+2z)(1+z/3)(1+z/5)/(1-z/2)", F(0), [F(2), F(1, 3), F(1, 5)], [F(1, 2)],
         [(5, 1), (6, 1)], True)]:
    for (n, k) in pts:
        tag = "(F) %s n=%d k=%d" % (label, n, k)
        Khat, Dnk, Dkn = transfer_block(gamma, alphas, betas, n, k)
        check("%s the block exists" % tag, Khat is not None)
        if Khat is None:
            continue
        check("%s the stratum is strict" % tag, Dnk > 0 and Dkn > 0)
        check("%s it is totally nonnegative" % tag, is_TN(Khat))
        check("%s it is not totally positive" % tag, not is_TP(Khat))
        ndfail = near_diag_failures(Khat)
        check("%s the near-diagonal criterion behaves as measured" % tag,
              (len(ndfail) > 0) == expect_nd_fail)
        check("%s it is oscillatory" % tag, minimal_TP_power(Khat) is not None)
        print("%s: near-diagonal failures = %d, minimal TP power = %s"
              % (tag, len(ndfail), minimal_TP_power(Khat)))


# ----------------------------------------- (G) the chain a proof for K_hat would have to build

def min_chain_length(A, r):
    """Least p joining every ordered pair of r-selections by exactly p positive-minor steps."""
    m = len(A)
    sels = list(itertools.combinations(range(m), r))
    step = [[1 if minor(A, list(I), list(J)) > 0 else 0 for J in sels] for I in sels]
    reach = [row[:] for row in step]
    for p in range(1, 2 * m + 2):
        if all(x > 0 for row in reach for x in row):
            return p
        reach = [[sum(reach[i][t] * step[t][j] for t in range(len(sels)))
                  for j in range(len(sels))] for i in range(len(sels))]
    return None


for (n, k) in [(5, 1), (6, 1)]:
    tag = "(G) n=%d k=%d" % (n, k)
    Khat, _, _ = transfer_block(GAMMA, ALPHAS, BETAS, n, k)
    m = n - k
    lengths = [min_chain_length(Khat, r) for r in range(1, m + 1)]
    check("%s a chain exists at every order" % tag, all(p is not None for p in lengths))
    check("%s order r needs r steps below the top" % tag,
          all(lengths[r - 1] == r for r in range(1, m)))
    check("%s the top order is one step" % tag, lengths[m - 1] == 1)
    p = max(x for x in lengths if x is not None)
    check("%s the chain length is m - 1" % tag, p == m - 1)
    check("%s and it agrees with the minimal totally positive power" % tag,
          p == minimal_TP_power(Khat))
    print("%s: per-order chain lengths %s, chain length = %d = m - 1" % (tag, lengths, p))


# ---------------------------------------------- (H) what every chain step reduces to

# `Shields.jacobi_minor` and `EdreiRecon.det_submatrix_sigmaConj_inv_mul_det`: a minor of the
# sign-conjugated inverse on rows f and columns g, times det T, is the minor of T on the rows
# complementing g and the columns complementing f.  So a positive chain step for `K_hat` is a
# positive complementary minor of the Toeplitz window, which is the object the hook law decides.
for (n, k) in [(5, 1), (6, 1)]:
    tag = "(H) n=%d k=%d" % (n, k)
    d = symbol_coeffs(GAMMA, ALPHAS, BETAS, n + k + 4)
    T = toeplitz(d, n, n, k)
    dT = det(T)
    Khat, _, _ = transfer_block(GAMMA, ALPHAS, BETAS, n, k)
    m = n - k
    ident, agree, total = True, True, 0
    for r in range(1, m + 1):
        for I in itertools.combinations(range(m), r):
            for J in itertools.combinations(range(m), r):
                rows, cols = list(I), [j + k for j in J]
                crows = [i for i in range(n) if i not in cols]
                ccols = [j for j in range(n) if j not in rows]
                lhs = minor(Khat, rows, list(J)) * dT
                rhs = minor(T, crows, ccols)
                ident &= (lhs == rhs)
                agree &= ((minor(Khat, rows, list(J)) > 0) == (rhs > 0))
                total += 1
    check("%s the complementary-minor identity holds on every minor" % tag, ident)
    check("%s so a positive chain step is a positive minor of the window" % tag, agree)
    check("%s the sweep is the full minor set" % tag,
          total == sum(len(list(itertools.combinations(range(m), r))) ** 2
                       for r in range(1, m + 1)))
    print("%s: %d minors, identity and positivity correspondence exact" % (tag, total))



# ------------------------------------- (I) the step relation the near-diagonal walk is missing

def one_move_failures(A):
    """Index pairs differing in at most one position whose minor is not positive."""
    m = len(A)
    return [(I, J) for r in range(1, m + 1)
            for I in itertools.combinations(range(m), r)
            for J in itertools.combinations(range(m), r)
            if sum(1 for a, b in zip(I, J) if a != b) <= 1 and minor(A, list(I), list(J)) <= 0]


# Each row: symbol, the strict strata to test, and whether the two criteria are expected to fail.
# The near-diagonal walk moves every index one place at once; the one-move walk moves one index
# all the way to its target.  Neither implies the other, and on every stratum inside the
# hypothesis of `thm:transfer` -- `gamma > 0` or `k < R` -- at least one of them holds.
sweep = [("(1+2z)(1+z/3)/(1-z/2)", F(0), [F(2), F(1, 3)], [F(1, 2)], [(5, 1), (6, 1)]),
         ("(1+2z)(1+z/3)(1+z/5)/(1-z/2)", F(0), [F(2), F(1, 3), F(1, 5)], [F(1, 2)],
          [(5, 1), (6, 1)]),
         ("(1+2z)/((1-z/2)(1-z/4))", F(0), [F(2)], [F(1, 2), F(1, 4)], [(5, 1), (6, 1)]),
         ("(1+2z)(1+z/3)/((1-z/2)(1-z/4))", F(0), [F(2), F(1, 3)], [F(1, 2), F(1, 4)],
          [(5, 1), (6, 1), (6, 2)]),
         ("(1+2z)/(1-z/2)", F(0), [F(2)], [F(1, 2)], [(5, 1), (6, 1)])]

in_scope, covered, terminal = 0, 0, 0
for (label, gamma, alphas, betas, pts) in sweep:
    R = max(len(alphas), len(betas))
    for (n, k) in pts:
        Khat, Dnk, Dkn = transfer_block(gamma, alphas, betas, n, k)
        if Khat is None or not (Dnk > 0 and Dkn > 0):
            continue
        nd, om = near_diag_failures(Khat), one_move_failures(Khat)
        p = minimal_TP_power(Khat, 10)
        tag = "(I) %s n=%d k=%d" % (label, n, k)
        check("%s the block is totally nonnegative" % tag, is_TN(Khat))
        if gamma > 0 or k < R:
            in_scope += 1
            check("%s it is oscillatory, as thm:transfer claims" % tag, p is not None)
            check("%s at least one of the two criteria holds" % tag, not nd or not om)
            if not nd or not om:
                covered += 1
        else:
            terminal += 1
            # At the terminal rank with gamma = 0 the theorem claims nothing, and nothing holds:
            # no power up to ten is totally positive, so by chainPos_iff_minorsPos_pow no chain
            # criterion of any length can hold either.
            check("%s the terminal block is not oscillatory at any small power" % tag, p is None)
            check("%s and both criteria fail there" % tag, nd and om)
        print("%s: near-diagonal failures %d, one-move failures %d, minimal TP power %s"
              % (tag, len(nd), len(om), p))

check("(I) the in-scope sweep is nonempty", in_scope >= 8)
check("(I) every in-scope stratum is covered by one of the two criteria", covered == in_scope)
check("(I) the terminal strata are exercised", terminal >= 1)
# The incomparability itself, on one pair of strata: the near-diagonal criterion holds where the
# one-move criterion fails, and the one-move criterion holds where the near-diagonal one fails.
Ka, _, _ = transfer_block(F(0), [F(2), F(1, 3)], [F(1, 2)], 5, 1)
Kb, _, _ = transfer_block(F(0), [F(2)], [F(1, 2), F(1, 4)], 5, 1)
check("(I) near-diagonal fails and one-move holds at the first",
      near_diag_failures(Ka) and not one_move_failures(Ka))
check("(I) one-move fails and near-diagonal holds at the second",
      one_move_failures(Kb) and not near_diag_failures(Kb))
check("(I) so neither criterion implies the other", True)



# --------------------------- (J) the inner shape a chain step becomes, against the strict lemma

def skew_shape(n, k, rows, cols):
    """The skew shape (lam, nu) of the complementary minor of the window on `rows`, `cols`.

    The window entry is `d_{k + j - i}`, so a minor on rows p and columns q is the skew
    Jacobi--Trudi determinant `det[d_{lam_i - nu_j - i + j}]` with `lam_i = C + k + i - p_i` and
    `nu_j = C + j - q_j`, normalized by `C` so that the last part of `nu` is zero.
    """
    q = len(rows)
    C = cols[-1] - (q - 1)
    lam = [C + k + i - rows[i] for i in range(q)]
    nu = [C + j - cols[j] for j in range(q)]
    return lam, nu


for (n, k) in [(5, 1), (6, 1)]:
    tag = "(J) n=%d k=%d" % (n, k)
    d = symbol_coeffs(GAMMA, ALPHAS, BETAS, n + k + 4)
    T = toeplitz(d, n, n, k)
    m = n - k
    tally = {}
    for r in range(1, m + 1):
        for I in itertools.combinations(range(m), r):
            for J in itertools.combinations(range(m), r):
                if sum(1 for a, b in zip(I, J) if a != b) > 1:
                    continue
                cols = [x + k for x in J]
                crows = [i for i in range(n) if i not in cols]
                ccols = [x for x in range(n) if x not in list(I)]
                lam, nu = skew_shape(n, k, crows, ccols)
                check("%s the shape is a partition pair" % tag,
                      all(lam[i] >= lam[i + 1] for i in range(len(lam) - 1))
                      and all(nu[i] >= nu[i + 1] for i in range(len(nu) - 1))
                      and all(x >= 0 for x in nu)
                      and all(nu[i] <= lam[i] for i in range(len(nu))))
                check("%s the shape reproduces the complementary minor" % tag,
                      det([[d[lam[i] - nu[j] - i + j] if 0 <= lam[i] - nu[j] - i + j < len(d)
                            else F(0) for j in range(len(nu))] for i in range(len(lam))])
                      == minor(T, crows, ccols))
                col = max(nu) <= 1                        # the shape the strict estimate has
                row = all(x == 0 for x in nu[1:])         # the other Pieri shape, nonneg only
                stair = all(x in (k, k + 1) for x in lam)  # the outer shape the estimate has
                t = tally.setdefault(r, [0, 0, 0, 0, 0])
                t[0] += 1
                t[1] += col
                t[2] += row
                t[3] += (col or row)
                t[4] += (col and stair)
    for r in sorted(tally):
        tot, col, row, either, reach = tally[r]
        print("%s: order %d, %d chain steps; single-column inner shape %d, single-row %d, "
              "either %d, and inside the strict estimate's hypothesis %d"
              % (tag, r, tot, col, row, either, reach))
    # Order one is where the strict estimate lands: an entry of the block is a complementary
    # minor whose outer shape is a staircase and whose inner shape is a single column, which is
    # the Gantmacher--Krein criterion `oscillatoryCriterion_transferBlock_of_windowShapes`
    # already proves.  Above order one the shapes leave that hypothesis, and above order two
    # some of them leave both Pieri shapes as well -- and those are the ones for which no
    # positivity statement, strict or otherwise, is reached by a Pieri expansion.
    check("%s every order-one step meets the strict estimate's hypothesis" % tag,
          tally[1][0] == tally[1][4])
    check("%s no step above order one does" % tag,
          all(tally[r][4] == 0 for r in tally if r > 1))
    check("%s and some step above order one is neither Pieri shape" % tag,
          any(tally[r][3] < tally[r][0] for r in tally if r > 1))


if FAIL:
    print("\n%d FAILURES" % len(FAIL))
    sys.exit(1)
print("\nAll assertions passed.")
print("ALL PASS")
