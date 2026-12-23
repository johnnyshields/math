"""The Gaussian smoothing kernel, and the compound dichotomy it produces.

Backs the reality half of the Gantmacher-Krein statement the paper leans on at
prop:degree-parity (cited there as Pinkus, Cor. 5.5).  The Lean development
proves that statement in `Smoothing.charpoly_roots_card_of_minorsNonneg`, and
this script is the independent check of the two facts the proof turns on.

    (1) G_t = [t^{(i-j)^2}] is strictly totally positive for 0 < t < 1:
        EVERY minor, of every order, is strictly positive.  The proof factors
        it as a positive diagonal conjugate of the generalized Vandermonde
        matrix [(q^i)^j] with q = t^{-2} > 1, and that factorization is checked
        here entry by entry.

    (2) For A totally nonnegative, every compound of G_t A G_t is entrywise
        POSITIVE as soon as it is nonzero.  Cauchy-Binet writes the r-th
        compound as (^r G)(^r A)(^r G), whose outer factors are entrywise
        positive and whose middle factor is entrywise nonnegative; such a
        product is entrywise positive exactly when the middle factor is
        nonzero, and entrywise zero otherwise.

Fact (2) is what lets the classical argument skip Whitney's density theorem.
The textbook route needs G A G to be totally POSITIVE, which forces A to be
nonsingular and leaves the singular case to a density theorem.  The dichotomy
holds at every rank, so the singular case -- the one the paper needs, since
K_{n,k} S_n^k has rank n-k -- is not a separate case at all.  The samples below
are therefore deliberately weighted toward singular and rank-deficient A.

Two negative controls are checked, because they are the reason the cheap routes
do not work and the reason (2) has to be proved rather than assumed:

    * A + delta*I is not totally nonnegative in general, so one cannot perturb a
      singular TN matrix to a nonsingular one by a shift;
    * total nonnegativity is not preserved by averaging, so the TN matrices are
      not convex and a segment argument is unavailable.

All arithmetic is exact over Fraction.  Total nonnegativity of every sample is
CHECKED by computing every minor, never assumed from the construction.

Run: python3 check_smoothing_dichotomy.py
"""

from fractions import Fraction
from itertools import combinations, permutations

# --- exact linear algebra --------------------------------------------------


def eye(n):
    return [[Fraction(i == j) for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(m)), Fraction(0))
             for j in range(p)] for i in range(n)]


def perm_sign(perm):
    sign, seen = 1, [False] * len(perm)
    for i in range(len(perm)):
        if seen[i]:
            continue
        length, j = 0, i
        while not seen[j]:
            seen[j] = True
            j = perm[j]
            length += 1
        if length % 2 == 0:
            sign = -sign
    return sign


def exact_det(rows):
    n = len(rows)
    if n == 0:
        return Fraction(1)
    total = Fraction(0)
    for perm in permutations(range(n)):
        term = Fraction(perm_sign(perm))
        for i in range(n):
            term *= rows[i][perm[i]]
            if term == 0:
                break
        total += term
    return total


def minor(M, rows, cols):
    return exact_det([[M[i][j] for j in cols] for i in rows])


def all_minors(M, r):
    """Every r-by-r minor, indexed by (increasing rows, increasing columns)."""
    n = len(M)
    return {(f, g): minor(M, f, g)
            for f in combinations(range(n), r)
            for g in combinations(range(n), r)}


def is_tn(M):
    n = len(M)
    return all(v >= 0 for r in range(1, n + 1) for v in all_minors(M, r).values())


def is_tp(M):
    n = len(M)
    return all(v > 0 for r in range(1, n + 1) for v in all_minors(M, r).values())


# --- the kernel ------------------------------------------------------------


def gauss_kernel(n, t):
    return [[t ** ((i - j) ** 2) for j in range(n)] for i in range(n)]


def gen_vandermonde(x, k):
    return [[xi ** kj for kj in k] for xi in x]


# --- totally nonnegative samples -------------------------------------------


def lower_elem(n, i, x):
    """I + x E_{i+1,i}, a nonnegative elementary bidiagonal factor."""
    M = eye(n)
    M[i + 1][i] = Fraction(x)
    return M


def upper_elem(n, i, x):
    M = eye(n)
    M[i][i + 1] = Fraction(x)
    return M


def diag(vals):
    n = len(vals)
    M = [[Fraction(0)] * n for _ in range(n)]
    for i, v in enumerate(vals):
        M[i][i] = Fraction(v)
    return M


def build_samples():
    """Totally nonnegative samples, most of them singular.

    Loewner-Whitney products of nonnegative elementary bidiagonal factors and a
    nonnegative diagonal give total nonnegativity; a zero on the diagonal drops
    the rank, which is the case the dichotomy has to survive.
    """
    S = []

    # rank 4 of 4: nonsingular, the case the textbook route already covers
    A = mat_mul(mat_mul(lower_elem(4, 0, 2), diag([1, 2, 1, 3])), upper_elem(4, 2, 1))
    S.append(("nonsingular bidiagonal product", A, 4))

    # rank 3 of 4: one vanishing diagonal entry
    A = mat_mul(mat_mul(lower_elem(4, 1, 3), diag([2, 0, 1, 1])), upper_elem(4, 0, 2))
    S.append(("rank 3, zero on the diagonal", A, 3))

    # rank 2 of 4
    A = mat_mul(mat_mul(lower_elem(4, 0, 1), diag([1, 1, 0, 0])), upper_elem(4, 1, 4))
    S.append(("rank 2", A, 2))

    # rank 1 of 4: an outer product of nonnegative vectors
    u = [Fraction(1), Fraction(2), Fraction(3), Fraction(1)]
    v = [Fraction(2), Fraction(1), Fraction(1), Fraction(4)]
    S.append(("rank 1 outer product", [[a * b for b in v] for a in u], 1))

    # rank 0: the zero matrix is totally nonnegative
    S.append(("zero matrix", [[Fraction(0)] * 4 for _ in range(4)], 0))

    # the shift: rank 3, but nilpotent, so its whole spectrum is 0 with
    # algebraic multiplicity 4.  Rank and spectrum come apart here, and the
    # dichotomy is a statement about rank, not about the spectrum.
    N = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(3):
        N[i][i + 1] = Fraction(1)
    S.append(("shift (nilpotent, rank 3)", N, 3))

    # lower triangular Toeplitz of (1+t)^3, rank 4 but defective
    c = [Fraction(1), Fraction(3), Fraction(3), Fraction(1)]
    T = [[c[i - j] if 0 <= i - j < 4 else Fraction(0) for j in range(4)]
         for i in range(4)]
    S.append(("Toeplitz of (1+t)^3", T, 4))

    return S


# --- checks ----------------------------------------------------------------


def check_kernel_factorization():
    """t^{(i-j)^2} = t^{i^2} * (q^i)^j * t^{j^2} with q = t^{-2}.

    This is the Lean lemma `Smoothing.gaussKernel_eq_diagConj`, and the exponent
    identity under it is (i-j)^2 + 2ij = i^2 + j^2.
    """
    for t in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 5), Fraction(9, 10)):
        q = 1 / t ** 2
        for n in (1, 2, 3, 4, 5):
            G = gauss_kernel(n, t)
            V = gen_vandermonde([q ** i for i in range(n)], list(range(n)))
            for i in range(n):
                for j in range(n):
                    assert G[i][j] == t ** (i * i) * V[i][j] * t ** (j * j), \
                        f"factorization failed at t={t}, n={n}, ({i},{j})"
                    assert (i - j) ** 2 + 2 * i * j == i * i + j * j
    print("  kernel factorization G = D V D                       OK")


def check_kernel_totally_positive():
    """Every minor of G_t is strictly positive for 0 < t < 1."""
    for t in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 5), Fraction(9, 10)):
        for n in (1, 2, 3, 4, 5):
            G = gauss_kernel(n, t)
            assert is_tp(G), f"G_t not totally positive at t={t}, n={n}"
    # t >= 1 is outside the range: at t = 1 every entry is 1 and every minor of
    # order >= 2 vanishes, so strictness genuinely needs t < 1.
    G1 = gauss_kernel(3, Fraction(1))
    assert not is_tp(G1), "t = 1 should not give a totally positive kernel"
    assert is_tn(G1)
    print("  G_t totally positive for 0 < t < 1 (and not at t = 1) OK")


def check_dichotomy():
    """Each compound of G A G is entrywise positive, or entrywise zero."""
    samples = build_samples()
    for t in (Fraction(1, 2), Fraction(1, 3)):
        for name, A, rank in samples:
            n = len(A)
            assert is_tn(A), f"sample {name!r} is not totally nonnegative"
            G = gauss_kernel(n, t)
            B = mat_mul(mat_mul(G, A), G)
            assert is_tn(B), f"G A G not totally nonnegative for {name!r}"
            for r in range(1, n + 1):
                mA = all_minors(A, r)
                mB = all_minors(B, r)
                a_nonzero = any(v != 0 for v in mA.values())
                # the rank of A is exactly the largest order with a nonzero minor
                assert a_nonzero == (r <= rank), \
                    f"rank of {name!r} is not {rank} at order {r}"
                if a_nonzero:
                    assert all(v > 0 for v in mB.values()), \
                        f"compound {r} of G A G not positive for {name!r}"
                else:
                    assert all(v == 0 for v in mB.values()), \
                        f"compound {r} of G A G not zero for {name!r}"
            # G A G is totally POSITIVE exactly when A has full rank -- which is
            # why the textbook route stops at the nonsingular case.
            assert is_tp(B) == (rank == n), \
                f"total positivity of G A G should track full rank for {name!r}"
    print("  compound dichotomy at every rank                     OK")


def check_shift_is_not_tn():
    """A + delta*I need not be totally nonnegative, so one cannot perturb a
    singular TN matrix to a nonsingular one by a shift."""
    A = [[Fraction(0), Fraction(0), Fraction(1)],
         [Fraction(0), Fraction(0), Fraction(0)],
         [Fraction(0), Fraction(0), Fraction(0)]]
    assert is_tn(A)
    for delta in (Fraction(1), Fraction(1, 10), Fraction(1, 1000)):
        B = [[A[i][j] + (delta if i == j else 0) for j in range(3)] for i in range(3)]
        # rows {0,1}, columns {1,2}: det [[0, 1], [delta, 0]] = -delta < 0
        assert minor(B, (0, 1), (1, 2)) == -delta
        assert not is_tn(B), f"A + {delta} I should not be totally nonnegative"
    print("  A + delta*I is not totally nonnegative                OK")


def check_tn_not_convex():
    """Total nonnegativity is not preserved by averaging."""
    A = [[Fraction(1), Fraction(3)], [Fraction(0), Fraction(1)]]
    B = [[Fraction(1), Fraction(0)], [Fraction(3), Fraction(1)]]
    assert is_tn(A) and is_tn(B)
    M = [[(A[i][j] + B[i][j]) / 2 for j in range(2)] for i in range(2)]
    assert exact_det(M) == Fraction(-5, 4)
    assert not is_tn(M), "the average of two TN matrices should not be TN here"
    print("  the totally nonnegative matrices are not convex       OK")


def main():
    print("Gaussian smoothing kernel and the compound dichotomy (section 3)")
    check_kernel_factorization()
    check_kernel_totally_positive()
    check_dichotomy()
    check_shift_is_not_tn()
    check_tn_not_convex()
    print("PASS")


if __name__ == "__main__":
    main()
