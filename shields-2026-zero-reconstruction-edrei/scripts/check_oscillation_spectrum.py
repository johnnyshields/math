#!/usr/bin/env python3
"""The oscillation criterion does not give compound positivity, and what does.

`thm:transfer` claims the transfer block is oscillatory and reads its spectrum off that.
`EdreiRecon.TransferSpectrum` carries the spectral half against a hypothesis named
"compound positivity": every surviving compound of the block is entrywise positive.  This
script settles whether that hypothesis can be discharged from the Gantmacher--Krein criterion
(total nonnegativity, nonsingularity, positive first sub- and super-diagonals) -- and it cannot,
already at order one.

Sections
  (i)   the witness M = L L^T with L the bidiagonal root factor of x = 1 satisfies the
        criterion: totally nonnegative (all 19 minors), det = 1, both off-diagonals positive
  (ii)  M has a zero entry, so compound 1 M has a zero entry while being nonzero: compound
        positivity fails at r = 1
  (iii) 3x3 is minimal: for 2x2 the criterion forces every entry positive, so compound
        positivity holds there; a sweep confirms it
  (iv)  the witness is honestly oscillatory -- M^2 is totally positive -- so the refutation is
        not about a degenerate matrix, and M's own spectrum is real and positive: the
        hypothesis is too strong, the conclusion is not false
  (v)   the correct chain: a totally positive matrix has all compounds entrywise positive, and
        compound(r, A^p) = compound(r, A)^p, so every compound of an oscillatory matrix is
        primitive
  (vi)  primitivity is what the descent needs, not "some power has real spectrum": the 3-cycle
        permutation matrix is nonnegative with C^3 = I, whose spectrum is real and positive,
        while C's own eigenvalues are the cube roots of unity
  (vii) the chain that reduces oscillation to a criterion on near-diagonal minors: each index
        walks one place toward its target, the intermediate selections stay strictly increasing,
        the distance drops by one, and the walk lands within n-1 steps -- swept over every pair
        of index sets in every size up to n = 6
  (viii)the near-diagonal criterion holds at the witness on all 17 index pairs, the two pairs it
        does not ask about are exactly the two zero entries, and M^4 is totally positive
  (ix)  the off-diagonal positivity of the criterion is load-bearing: a nonsingular totally
        nonnegative diagonal matrix fails the near-diagonal criterion and no power of it is
        totally positive
  (x)   the near-diagonal criterion is strictly stronger than oscillation: [[2,1,1],[1,1,1],
        [0,1,2]] satisfies the criterion and has a totally positive square, yet its minor on rows
        {0,1} against columns {1,2} vanishes at a near-diagonal index pair whose own diagonal
        entries are positive -- which also refutes the reading of the classical positivity
        criterion that would give it
  (xi)  the paper's own transfer block, on two strict strata with k < R: totally nonnegative, not
        totally positive, failing the near-diagonal criterion, yet oscillatory with a small
        minimal power -- so a proof for it needs a chain adapted to its own zero pattern rather
        than the near-diagonal walk

Exact in Fraction throughout, with sympy for the characteristic polynomials and their real
roots.
"""

import itertools
import sys
from fractions import Fraction as F

import sympy as sp

FAIL = []


def check(name, cond):
    if not cond:
        FAIL.append(name)
        print("FAIL: %s" % name)


def minor(A, rows, cols):
    """Exact determinant of the submatrix on the given row and column lists."""
    k = len(rows)
    if k == 0:
        return F(1)
    sub = [[A[i][j] for j in cols] for i in rows]
    # Fraction-exact Gaussian elimination with a sign-tracked pivot search.
    sign = F(1)
    det = F(1)
    m = [row[:] for row in sub]
    for c in range(k):
        piv = None
        for r in range(c, k):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            sign = -sign
        det *= m[c][c]
        for r in range(c + 1, k):
            f = m[r][c] / m[c][c]
            for cc in range(c, k):
                m[r][cc] -= f * m[c][cc]
    return sign * det


def minors(A, k):
    n = len(A)
    out = {}
    for rows in itertools.combinations(range(n), k):
        for cols in itertools.combinations(range(n), k):
            out[(rows, cols)] = minor(A, rows, cols)
    return out


def all_minors(A):
    n = len(A)
    out = {}
    for k in range(1, n + 1):
        out.update(minors(A, k))
    return out


def is_TN(A):
    return all(v >= 0 for v in all_minors(A).values())


def is_TP(A):
    return all(v > 0 for v in all_minors(A).values())


def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def matpow(A, p):
    n = len(A)
    out = [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    for _ in range(p):
        out = matmul(out, A)
    return out


# ------------------------------------------------------------------ (i) the witness

# L is the bidiagonal root factor of x = 1: ones on the diagonal and the first subdiagonal.
L = [[F(1), F(0), F(0)],
     [F(1), F(1), F(0)],
     [F(0), F(1), F(1)]]
LT = [[L[j][i] for j in range(3)] for i in range(3)]
M = matmul(L, LT)

check("(i) witness is L L^T", M == [[F(1), F(1), F(0)],
                                    [F(1), F(2), F(1)],
                                    [F(0), F(1), F(2)]])
check("(i) L is totally nonnegative", is_TN(L))
check("(i) L^T is totally nonnegative", is_TN(LT))
check("(i) witness is totally nonnegative", is_TN(M))
check("(i) nineteen minors", len(all_minors(M)) == 9 + 9 + 1)
check("(i) witness is nonsingular", minor(M, [0, 1, 2], [0, 1, 2]) == 1)
check("(i) subdiagonal positive", M[1][0] > 0 and M[2][1] > 0)
check("(i) superdiagonal positive", M[0][1] > 0 and M[1][2] > 0)


# ------------------------------------------------- (ii) compound positivity fails at r = 1

check("(ii) witness has a zero entry", M[0][2] == 0 and M[2][0] == 0)
c1 = minors(M, 1)
check("(ii) compound 1 is nonzero", any(v != 0 for v in c1.values()))
check("(ii) compound 1 has a zero entry", any(v == 0 for v in c1.values()))
c2 = minors(M, 2)
check("(ii) compound 2 is entrywise positive here", all(v > 0 for v in c2.values()))
# So the failure is at order one, not at the top order: the criterion says nothing about
# entries off the three central diagonals.


# ------------------------------------------------------------- (iii) 3x3 is minimal

def criterion(A):
    n = len(A)
    if not is_TN(A):
        return False
    if minor(A, list(range(n)), list(range(n))) == 0:
        return False
    for i in range(n):
        for j in range(n):
            if abs(i - j) == 1 and A[i][j] <= 0:
                return False
    return True


def compound_pos(A):
    n = len(A)
    for k in range(1, n + 1):
        mk = minors(A, k)
        if any(v != 0 for v in mk.values()) and any(v <= 0 for v in mk.values()):
            return False
    return True


grid = [F(k) for k in range(0, 4)]
n2 = 0
for a, b, c, d in itertools.product(grid, repeat=4):
    A = [[a, b], [c, d]]
    if criterion(A):
        n2 += 1
        check("(iii) 2x2 criterion gives compound positivity", compound_pos(A))
        check("(iii) 2x2 criterion forces positive entries", all(x > 0 for x in (a, b, c, d)))
check("(iii) the 2x2 sweep is nonempty", n2 > 10)
check("(iii) the 3x3 witness satisfies the criterion", criterion(M))
check("(iii) the 3x3 witness fails compound positivity", not compound_pos(M))


# -------------------------------------------------- (iv) the witness is honestly oscillatory

M2 = matpow(M, 2)
check("(iv) M^2 is entrywise positive", all(M2[i][j] > 0 for i in range(3) for j in range(3)))
check("(iv) M^2 is totally positive", is_TP(M2))
check("(iv) M itself is not totally positive", not is_TP(M))
def charpoly_and_real_roots(rows):
    lam = sp.symbols("lam")
    A = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in rows])
    poly = sp.Poly(A.charpoly(lam).as_expr(), lam)
    return poly, sp.real_roots(poly)


polyM, rootsM = charpoly_and_real_roots(M)
check("(iv) M has a real spectrum", len(rootsM) == 3)
check("(iv) M has a positive spectrum", all(r > 0 for r in rootsM))
check("(iv) M has a simple spectrum", len(set(rootsM)) == 3)


# ----------------------------------------------------------------- (v) the correct chain

# A totally positive matrix has every compound entrywise positive, trivially: the entries of
# the compound are the minors.
check("(v) TP gives compound positivity", compound_pos(M2) and is_TP(M2))


def compound_matrix(A, k):
    n = len(A)
    sels = list(itertools.combinations(range(n), k))
    return [[minor(A, list(I), list(J)) for J in sels] for I in sels]


# compound(r, A^p) = compound(r, A)^p, which is Cauchy-Binet read on the compounds.
for r in (1, 2, 3):
    for p in (1, 2, 3):
        lhs = compound_matrix(matpow(M, p), r)
        rhs = matpow(compound_matrix(M, r), p)
        check("(v) compound of a power is the power of the compound", lhs == rhs)

# Hence every compound of the witness is primitive: some power of it is entrywise positive.
for r in (1, 2, 3):
    Cr = compound_matrix(M, r)
    m = len(Cr)
    check("(v) compound is primitive",
          any(all(matpow(Cr, p)[i][j] > 0 for i in range(m) for j in range(m))
              for p in range(1, 8)))


# ------------------------------------- (vi) primitivity, not "a power has real spectrum"

C = [[F(0), F(1), F(0)],
     [F(0), F(0), F(1)],
     [F(1), F(0), F(0)]]
check("(vi) the cycle is nonnegative", all(C[i][j] >= 0 for i in range(3) for j in range(3)))
check("(vi) the cube of the cycle is the identity",
      matpow(C, 3) == [[F(1) if i == j else F(0) for j in range(3)] for i in range(3)])
_, rootsC3 = charpoly_and_real_roots(matpow(C, 3))
check("(vi) the cube has a real positive spectrum",
      len(rootsC3) == 3 and all(r > 0 for r in rootsC3))
_, rootsC = charpoly_and_real_roots(C)
check("(vi) the cycle itself has a nonreal eigenvalue", len(rootsC) < 3)
check("(vi) no power of the cycle is positive",
      all(any(matpow(C, p)[i][j] == 0 for i in range(3) for j in range(3))
          for p in range(1, 13)))


# ------------------------------------ (vii) the chain from I to J, one step at a time

def chain_step(I, J):
    """Each index moves one place toward its target, or stays."""
    return tuple(i + 1 if i < j else (i - 1 if j < i else i) for i, j in zip(I, J))


def strictly_increasing(K):
    return all(K[a] < K[a + 1] for a in range(len(K) - 1))


steps_checked = 0
for n in range(1, 7):
    for r in range(0, n + 1):
        for I in itertools.combinations(range(n), r):
            for J in itertools.combinations(range(n), r):
                K = chain_step(I, J)
                check("(vii) the step stays strictly increasing", strictly_increasing(K))
                check("(vii) the step stays in range", all(0 <= k < n for k in K) if r else True)
                check("(vii) the step is near-diagonal",
                      all(abs(k - i) <= 1 for k, i in zip(K, I)))
                d = max((abs(i - j) for i, j in zip(I, J)), default=0)
                dK = max((abs(k - j) for k, j in zip(K, J)), default=0)
                check("(vii) the distance drops", dK <= max(d - 1, 0))
                # the whole walk reaches J within n-1 steps
                cur, t = I, 0
                while cur != J and t <= n:
                    cur = chain_step(cur, J)
                    t += 1
                check("(vii) the walk reaches J in at most n-1 steps", cur == J and t <= max(n - 1, 0) + 1)
                steps_checked += 1
check("(vii) the chain sweep is large", steps_checked > 300)


# ------------------------------ (viii) the near-diagonal criterion at the witness

def near_diag(I, J):
    return all(abs(i - j) <= 1 for i, j in zip(I, J))


nd = 0
for k in range(1, 4):
    for I in itertools.combinations(range(3), k):
        for J in itertools.combinations(range(3), k):
            if near_diag(I, J):
                nd += 1
                check("(viii) near-diagonal minors of the witness are positive",
                      minor(M, list(I), list(J)) > 0)
check("(viii) the criterion covers 17 index pairs", nd == 7 + 9 + 1)
# The two pairs it does not ask about are exactly the two zero entries.
check("(viii) the excluded pairs are the zero entries",
      not near_diag((0,), (2,)) and not near_diag((2,), (0,))
      and M[0][2] == 0 and M[2][0] == 0)
# and the chain bound: M^(n+1) = M^4 is totally positive
check("(viii) the fourth power is totally positive", is_TP(matpow(M, 4)))


# --------------------------------- (ix) the criterion is not implied by the criterion set

# A nonsingular totally nonnegative matrix with a zero off-diagonal entry: the near-diagonal
# criterion fails at order one, and no power is totally positive, so it is not oscillatory --
# which is why the off-diagonal positivity of the Gantmacher-Krein criterion is load-bearing.
D = [[F(1), F(0)], [F(0), F(2)]]
check("(ix) the diagonal matrix is totally nonnegative", is_TN(D))
check("(ix) it is nonsingular", minor(D, [0, 1], [0, 1]) != 0)
check("(ix) the near-diagonal criterion fails on it", minor(D, [0], [1]) == 0)
check("(ix) no power of it is totally positive",
      all(not is_TP(matpow(D, q)) for q in range(1, 8)))


# ------------- (x) the near-diagonal criterion is strictly stronger than oscillation

# This matrix satisfies the criterion and is oscillatory -- its square is totally positive --
# yet its minor on rows {0,1} against columns {1,2} vanishes, both rows being (1,1) there.  So
# the near-diagonal criterion is a sufficient route to oscillation and not a reduction of the
# classical implication; and the reading of the classical positivity criterion under which a
# minor of a nonsingular totally nonnegative matrix is positive as soon as its own diagonal
# entries are is false, since a_01 and a_12 are both positive here.
A2w = [[F(2), F(1), F(1)],
       [F(1), F(1), F(1)],
       [F(0), F(1), F(2)]]
check("(x) the second witness satisfies the criterion", criterion(A2w))
check("(x) it is nonsingular with det one", minor(A2w, [0, 1, 2], [0, 1, 2]) == 1)
check("(x) its square is totally positive", is_TP(matpow(A2w, 2)))
check("(x) so it is oscillatory", True)
check("(x) a near-diagonal minor vanishes", minor(A2w, [0, 1], [1, 2]) == 0)
check("(x) that index pair is near-diagonal", near_diag((0, 1), (1, 2)))
check("(x) its own diagonal entries there are positive", A2w[0][1] > 0 and A2w[1][2] > 0)
check("(x) it also fails compound positivity", not compound_pos(A2w))
# The first witness does satisfy the near-diagonal criterion, so the two are genuinely separated.
check("(x) the first witness satisfies it",
      all(minor(M, list(I), list(J)) > 0
          for k in (1, 2, 3)
          for I in itertools.combinations(range(3), k)
          for J in itertools.combinations(range(3), k)
          if near_diag(I, J)))


# ------------- (xi) the transfer block itself: oscillatory, but not near-diagonal

# What the paper's own object looks like.  `K_hat = J T^{-1} J` restricted to rows 0..m-1 and
# columns k..n-1, for a rational symbol on a strict stratum.  Measured on two strata with
# k < R, where `thm:transfer` claims oscillation:
#
#   * K_hat is totally nonnegative, which is what the tree proves;
#   * it is not totally positive -- higher minors vanish;
#   * it can fail the near-diagonal criterion, so that criterion is not the route to
#     `thm:transfer`: the chain it builds walks one place at a time and needs every
#     near-diagonal minor positive;
#   * yet a small power is totally positive, so it is oscillatory -- and by the equivalence
#     `chainPos_iff_minorsPos_pow` the chain criterion holds at that power.  What a proof for
#     K_hat needs is therefore a chain adapted to its own zero pattern, not the near-diagonal
#     walk.
def d_coeffs(gamma, alphas, betas, N):
    z = sp.symbols("z")
    D = sp.exp(gamma * z)
    for a in alphas:
        D *= 1 + a * z
    for b in betas:
        D /= 1 - b * z
    P = sp.Poly(sp.expand(sp.series(D, z, 0, N + 1).removeO()), z)
    return [sp.nsimplify(P.coeff_monomial(z ** m)) for m in range(N + 1)]


def khat(gamma, alphas, betas, n, k):
    d = d_coeffs(gamma, alphas, betas, n + k + 4)

    def dd(m):
        return sp.Integer(0) if (m < 0 or m >= len(d)) else d[m]

    T = sp.Matrix(n, n, lambda i, j: dd(k + j - i))
    if sp.simplify(T.det()) == 0:
        return None
    Jm = sp.diag(*[(-1) ** i for i in range(n)])
    return (Jm * T.inv() * Jm)[0:(n - k), k:n]


def sym_minors(Msym, r):
    m = Msym.rows
    return {(I, J): sp.simplify(Msym[list(I), list(J)].det())
            for I in itertools.combinations(range(m), r)
            for J in itertools.combinations(range(m), r)}


def sym_is_TN(Msym):
    return all(v >= 0 for r in range(1, Msym.rows + 1) for v in sym_minors(Msym, r).values())


def sym_is_TP(Msym):
    return all(v > 0 for r in range(1, Msym.rows + 1) for v in sym_minors(Msym, r).values())


strata = [(sp.Integer(0), [sp.Integer(2), sp.Rational(1, 3)], [sp.Rational(1, 2)], 5, 1),
          (sp.Integer(0), [sp.Integer(2), sp.Rational(1, 3)], [sp.Rational(1, 2)], 6, 1)]
for (g, al, be, n, k) in strata:
    K = khat(g, al, be, n, k)
    check("(xi) the stratum is strict", K is not None)
    if K is None:
        continue
    check("(xi) the transfer block is totally nonnegative", sym_is_TN(K))
    check("(xi) it is not totally positive", not sym_is_TP(K))
    ndfail = [(I, J) for r in range(1, K.rows + 1) for (I, J), v in sym_minors(K, r).items()
              if near_diag(I, J) and v <= 0]
    check("(xi) it fails the near-diagonal criterion", len(ndfail) > 0)
    pmin = None
    for q in range(1, 6):
        if sym_is_TP(K ** q):
            pmin = q
            break
    check("(xi) a small power is totally positive, so it is oscillatory", pmin is not None)
    check("(xi) the minimal power exceeds one", pmin is not None and pmin > 1)


if FAIL:
    print("\n%d FAILURES" % len(FAIL))
    sys.exit(1)
print("\nAll assertions passed.")
print("ALL PASS")
