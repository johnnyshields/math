#!/usr/bin/env python3
"""The Gantmacher--Krein criterion implies oscillation, along the classical route.

`thm:transfer` quotes the classical implication: a totally nonnegative nonsingular matrix
positive on the first sub- and super-diagonals has a totally positive power.  The route
formalized in `lean/EdreiRecon/{FischerInequality,RankTotNonneg,OscillationSpectrum}.lean` runs
Fischer's inequality -> positivity of the contiguous principal minors -> the rank lemma for a
vanishing minor with positive borders -> positivity of every quasi-principal minor -> a chain of
positive minors joining any two selections -> a totally positive power.  This script measures
every link of that chain in exact rational arithmetic.

Sections
  (i)   Fischer's inequality det A <= det A[0..s) * det A[s..n) on totally nonnegative matrices
  (ii)  every contiguous principal minor of a nonsingular totally nonnegative matrix is positive
  (iii) the rank lemma: a vanishing minor whose two bordering minors are positive empties every
        minor of that order across the enclosing row and column ranges
  (iv)  the criterion forces every quasi-principal minor to be positive
  (v)   the criterion forces a totally positive power, at exponent at most n - 1
  (vi)  the off-diagonal hypothesis is load-bearing exactly at order one: the identity matrix is
        nonsingular and totally nonnegative with a vanishing quasi-principal minor of order two,
        so the induction of (iv) cannot bottom out below the entries
"""

import random
from fractions import Fraction
from itertools import combinations

# --------------------------------------------------------------------------- helpers


def det(rows):
    """Exact determinant by fraction-free elimination."""
    n = len(rows)
    if n == 0:
        return Fraction(1)
    m = [list(r) for r in rows]
    sign = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            sign = -sign
        for r in range(c + 1, n):
            if m[r][c] != 0:
                f = Fraction(m[r][c], 1) / m[c][c]
                for k in range(c, n):
                    m[r][k] -= f * m[c][k]
    out = Fraction(sign)
    for c in range(n):
        out *= m[c][c]
    return out


def minor(A, I, J):
    return det([[A[i][j] for j in J] for i in I])


def matmul(A, B):
    n, p, q = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(p)), Fraction(0)) for j in range(q)]
            for i in range(n)]


def matpow(A, e):
    n = len(A)
    out = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for _ in range(e):
        out = matmul(out, A)
    return out


def is_tn(A, tol_free=True):
    n, m = len(A), len(A[0])
    for r in range(1, min(n, m) + 1):
        for I in combinations(range(n), r):
            for J in combinations(range(m), r):
                if minor(A, I, J) < 0:
                    return False
    return True


def is_tp(A):
    n, m = len(A), len(A[0])
    for r in range(1, min(n, m) + 1):
        for I in combinations(range(n), r):
            for J in combinations(range(m), r):
                if minor(A, I, J) <= 0:
                    return False
    return True


def bidiagonal_lower(n, i, c):
    """I + c * e_{i, i-1}, totally nonnegative for c >= 0."""
    M = [[Fraction(1) if a == b else Fraction(0) for b in range(n)] for a in range(n)]
    M[i][i - 1] = Fraction(c)
    return M


def bidiagonal_upper(n, i, c):
    M = [[Fraction(1) if a == b else Fraction(0) for b in range(n)] for a in range(n)]
    M[i - 1][i] = Fraction(c)
    return M


def random_tn(n, rng, factors=6, upper=None):
    """A product of nonnegative elementary bidiagonal factors and a positive diagonal.

    Every factor is totally nonnegative and Cauchy--Binet propagates that across the product.
    """
    M = [[Fraction(rng.randint(1, 3)) if a == b else Fraction(0) for b in range(n)]
         for a in range(n)]
    for _ in range(factors):
        i = rng.randrange(1, n)
        c = Fraction(rng.randint(0, 3))
        pick_upper = rng.random() < 0.5 if upper is None else upper
        F = bidiagonal_upper(n, i, c) if pick_upper else bidiagonal_lower(n, i, c)
        M = matmul(M, F)
    return M


def random_criterion(n, rng):
    """An LDU product of positive bidiagonal factors, one at every position.

    Each factor is totally nonnegative, so the product is; the diagonal is positive, so the
    product is nonsingular; and covering every position makes both off-diagonals positive.
    """
    M = [[Fraction(rng.randint(1, 3)) if a == b else Fraction(0) for b in range(n)]
         for a in range(n)]
    for i in range(n - 1, 0, -1):
        M = matmul(bidiagonal_lower(n, i, rng.randint(1, 3)), M)
    for i in range(1, n):
        M = matmul(M, bidiagonal_upper(n, i, rng.randint(1, 3)))
    return M


def quasi_principal_pairs(n, r):
    """Index pairs (I, J) of size r with |I_a - J_a| <= 1 and consecutive positions separating."""
    out = []
    for I in combinations(range(n), r):
        for J in combinations(range(n), r):
            if any(abs(I[a] - J[a]) > 1 for a in range(r)):
                continue
            if any(not (I[a] < J[a + 1] and J[a] < I[a + 1]) for a in range(r - 1)):
                continue
            out.append((I, J))
    return out


def satisfies_criterion(A):
    n = len(A)
    if not is_tn(A):
        return False
    if det(A) == 0:
        return False
    for i in range(n):
        for j in range(n):
            if abs(i - j) == 1 and A[i][j] <= 0:
                return False
    return True


# --------------------------------------------------------------------------- (i)

rng = random.Random(20260820)

fischer_cases = 0
for n in (2, 3, 4, 5):
    for _ in range(40):
        A = random_tn(n, rng)
        for s in range(1, n):
            lo = minor(A, tuple(range(s)), tuple(range(s)))
            hi = minor(A, tuple(range(s, n)), tuple(range(s, n)))
            assert det(A) <= lo * hi, ("Fischer fails", n, s, A)
            fischer_cases += 1
assert fischer_cases >= 400, fischer_cases
print(f"(i)   Fischer's inequality holds on {fischer_cases} splits of totally nonnegative matrices")

# --------------------------------------------------------------------------- (ii)

contig_cases = 0
nonsing = 0
for n in (2, 3, 4, 5):
    for _ in range(40):
        A = random_tn(n, rng)
        if det(A) == 0:
            continue
        nonsing += 1
        for s in range(n):
            for r in range(1, n - s + 1):
                I = tuple(range(s, s + r))
                assert minor(A, I, I) > 0, ("contiguous minor vanishes", A, I)
                contig_cases += 1
assert nonsing >= 100, nonsing
print(f"(ii)  {contig_cases} contiguous principal minors positive over {nonsing} nonsingular "
      f"totally nonnegative matrices")

# --------------------------------------------------------------------------- (iii)

# The rank lemma: rows I, columns K of size p + 2 with det A(I|K) = 0 while the two bordering
# minors are positive.  Then every minor of order p + 2 with rows in [I_0, I_last] and columns
# in [K_0, K_last] vanishes.
rank_witnesses = 0
rank_strict = 0
rank_checks = 0
for n in (3, 4, 5):
    for _ in range(200):
        A = random_tn(n, rng, factors=4)
        for size in range(2, n + 1):
            for I in combinations(range(n), size):
                for K in combinations(range(n), size):
                    if minor(A, I, K) != 0:
                        continue
                    if minor(A, I[:-1], K[:-1]) <= 0 or minor(A, I[1:], K[1:]) <= 0:
                        continue
                    rank_witnesses += 1
                    rows = [i for i in range(n) if I[0] <= i <= I[-1]]
                    cols = [j for j in range(n) if K[0] <= j <= K[-1]]
                    if len(rows) > size or len(cols) > size:
                        rank_strict += 1
                    for I2 in combinations(rows, size):
                        for K2 in combinations(cols, size):
                            assert minor(A, I2, K2) == 0, ("rank lemma fails", A, I, K, I2, K2)
                            rank_checks += 1
assert rank_witnesses >= 20, rank_witnesses
assert rank_strict >= 5, rank_strict
print(f"(iii) the rank lemma holds at {rank_witnesses} vanishing corners, {rank_strict} of them "
      f"enclosing a strictly larger range, emptying {rank_checks} minors")

# --------------------------------------------------------------------------- (iv)

qp_matrices = 0
qp_checks = 0
for n in (2, 3, 4, 5):
    got = 0
    tried = 0
    while got < 12 and tried < 4000:
        tried += 1
        A = random_criterion(n, rng)
        if not satisfies_criterion(A):
            continue
        got += 1
        qp_matrices += 1
        for r in range(1, n + 1):
            for I, J in quasi_principal_pairs(n, r):
                assert minor(A, I, J) > 0, ("quasi-principal minor not positive", A, I, J)
                qp_checks += 1
assert qp_matrices >= 40, qp_matrices
print(f"(iv)  {qp_checks} quasi-principal minors positive over {qp_matrices} matrices "
      f"satisfying the criterion")

# --------------------------------------------------------------------------- (v)

osc_matrices = 0
max_power = 0
for n in (2, 3, 4, 5):
    got = 0
    tried = 0
    while got < 8 and tried < 4000:
        tried += 1
        A = random_criterion(n, rng)
        if not satisfies_criterion(A):
            continue
        got += 1
        osc_matrices += 1
        p = None
        for e in range(1, n):
            if is_tp(matpow(A, e)):
                p = e
                break
        assert p is not None, ("no totally positive power below n", n, A)
        max_power = max(max_power, p)
assert osc_matrices >= 30, osc_matrices
print(f"(v)   every one of {osc_matrices} matrices satisfying the criterion has a totally "
      f"positive power, largest exponent needed {max_power}")

# --------------------------------------------------------------------------- (vi)

ident = [[Fraction(1) if a == b else Fraction(0) for b in range(4)] for a in range(4)]
assert is_tn(ident)
assert det(ident) == 1
assert ((0, 2), (1, 3)) in [(I, J) for I, J in quasi_principal_pairs(4, 2)]
assert minor(ident, (0, 2), (1, 3)) == 0
assert minor(ident, (0,), (1,)) == 0
for e in range(1, 12):
    assert not is_tp(matpow(ident, e))
print("(vi)  the identity is nonsingular and totally nonnegative with a vanishing quasi-principal "
      "minor of order two, so order one is where the off-diagonal hypothesis enters")

print("ALL PASS")
