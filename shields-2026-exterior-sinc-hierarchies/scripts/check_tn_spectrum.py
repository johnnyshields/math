"""Eigenvalues of a totally nonnegative matrix are real and nonnegative.

This is the Gantmacher-Krein statement the paper leans on at prop:degree-parity,
cited there as Pinkus, Cor. 5.5: the parameter zeros of P_{n,k} are
p = mu/(1+mu) at the eigenvalues mu of A_{n,k}, so real-rootedness of P_{n,k}
rests on reality of that spectrum.

The Lean development proves both halves: NONNEGATIVITY in
TotallyNonneg.charpoly_roots_nonneg (the coefficients of det(1 + sA) are the
sums of principal minors, so det(tI + A) > 0 for t > 0), and REALITY in
Smoothing.charpoly_roots_card_of_minorsNonneg.  This script is the independent
check of the statement on concrete totally nonnegative matrices, computed by a
route -- exact Sturm sequences -- that shares nothing with the Lean proof.

Everything here is EXACT rational arithmetic -- characteristic polynomials by
Leibniz expansion over Fraction, real-root counts by Sturm sequences.  A float
eigensolver is the wrong instrument for this question: the lower triangular
Toeplitz sample below is defective (one eigenvalue of multiplicity 5), and
mpmath's `eig` returns an imaginary part of 4e-8 for it, which would read as a
counterexample to the very statement under test.

Totally nonnegative matrices are generated the way the structure theory says
they arise -- products of nonnegative elementary bidiagonal factors and a
nonnegative diagonal (Loewner-Whitney).  Total nonnegativity of each sample is
then CHECKED by computing every minor, not assumed from the construction.  The
hypothesis is shown load-bearing by a non-TN control with no real eigenvalue.

Run: python3 check_tn_spectrum.py
"""

from fractions import Fraction
from itertools import combinations, permutations

# --- matrices over Fraction ------------------------------------------------


def eye(n):
    return [[Fraction(i == j) for j in range(n)] for i in range(n)]


def zeros(n):
    return [[Fraction(0)] * n for _ in range(n)]


def mat_mul(A, B):
    n = len(A)
    return [[sum((A[i][k] * B[k][j] for k in range(n)), Fraction(0))
             for j in range(n)] for i in range(n)]


def lower_elem(n, i, x):
    """I + x e_{i, i-1}, a nonnegative lower bidiagonal elementary factor."""
    M = eye(n)
    M[i][i - 1] = Fraction(x)
    return M


def upper_elem(n, i, x):
    """I + x e_{i-1, i}, a nonnegative upper bidiagonal elementary factor."""
    M = eye(n)
    M[i - 1][i] = Fraction(x)
    return M


def diag(vals):
    M = zeros(len(vals))
    for i, v in enumerate(vals):
        M[i][i] = Fraction(v)
    return M


# --- polynomials as coefficient lists, constant term first -----------------


def p_trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def p_add(p, q):
    out = [Fraction(0)] * max(len(p), len(q))
    for i, c in enumerate(p):
        out[i] += c
    for i, c in enumerate(q):
        out[i] += c
    return p_trim(out)


def p_scale(p, s):
    return p_trim([c * s for c in p])


def p_mul(p, q):
    if not p or not q:
        return []
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return p_trim(out)


def p_deriv(p):
    return p_trim([p[i] * i for i in range(1, len(p))])


def p_divmod(p, q):
    """Exact quotient and remainder of p by q."""
    r = list(p)
    dq = len(q) - 1
    quot = [Fraction(0)] * max(1, len(p) - dq)
    while r and len(r) - 1 >= dq:
        shift = len(r) - 1 - dq
        factor = r[-1] / q[-1]
        quot[shift] = factor
        for i, c in enumerate(q):
            r[i + shift] -= factor * c
        p_trim(r)
    return p_trim(quot), r


def p_rem(p, q):
    return p_divmod(p, q)[1]


def p_eval(p, x):
    out = Fraction(0)
    for c in reversed(p):
        out = out * x + c
    return out


def p_gcd(p, q):
    a, b = list(p), list(q)
    while b:
        a, b = b, p_rem(a, b)
    return p_scale(a, 1 / a[-1]) if a else a


def squarefree_part(p):
    return p_divmod(p, p_gcd(p, p_deriv(p)))[0]


def sign_of(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)


def p_sign_at_inf(p, at_neg):
    """Sign of p(x) beyond every root, on either side."""
    if not p:
        return 0
    s = sign_of(p[-1])
    if at_neg and (len(p) - 1) % 2 == 1:
        s = -s
    return s


def sturm_chain(p):
    chain = [list(p), p_deriv(p)]
    while chain[-1]:
        r = p_rem(chain[-2], chain[-1])
        if not r:
            break
        chain.append(p_scale(r, Fraction(-1)))
    return chain


def sign_changes(signs):
    nz = [s for s in signs if s != 0]
    return sum(1 for a, b in zip(nz, nz[1:]) if a != b)


def count_real_roots(p, lo=None, hi=None):
    """Distinct real roots of a squarefree p in (lo, hi]; None is infinity."""
    chain = sturm_chain(p)
    v_lo = (sign_changes([p_sign_at_inf(q, True) for q in chain]) if lo is None
            else sign_changes([sign_of(p_eval(q, lo)) for q in chain]))
    v_hi = (sign_changes([p_sign_at_inf(q, False) for q in chain]) if hi is None
            else sign_changes([sign_of(p_eval(q, hi)) for q in chain]))
    return v_lo - v_hi


# --- determinants and the characteristic polynomial ------------------------


def perm_sign(perm):
    sign = 1
    k = len(perm)
    for i in range(k):
        for j in range(i + 1, k):
            if perm[i] > perm[j]:
                sign = -sign
    return sign


def exact_det(rows):
    """Leibniz determinant over Fraction -- exact, and unlike an LU it does not
    choke on a singular matrix, which is the case of interest: the paper's
    K_{n,k} S_n^k has rank n-k."""
    k = len(rows)
    if k == 0:
        return Fraction(1)
    total = Fraction(0)
    for perm in permutations(range(k)):
        term = Fraction(perm_sign(perm))
        for i in range(k):
            term *= rows[i][perm[i]]
        total += term
    return total


def submatrix_det(M, rows, cols):
    return exact_det([[M[i][j] for j in cols] for i in rows])


def min_minor(M):
    n = len(M)
    worst = Fraction(1)
    for k in range(1, n + 1):
        for rows in combinations(range(n), k):
            for cols in combinations(range(n), k):
                worst = min(worst, submatrix_det(M, rows, cols))
    return worst


def charpoly(M):
    """det(x I - M), by Leibniz over polynomial entries -- exact."""
    n = len(M)
    total = []
    for perm in permutations(range(n)):
        term = [Fraction(perm_sign(perm))]
        for i in range(n):
            entry = ([-M[i][perm[i]], Fraction(1)] if i == perm[i]
                     else [-M[i][perm[i]]])
            term = p_mul(term, entry)
        total = p_add(total, term)
    return total


def build_samples():
    samples = []

    n = 4
    A = eye(n)
    for i, x in [(1, 2), (2, 1), (3, 3)]:
        A = mat_mul(A, lower_elem(n, i, x))
    A = mat_mul(A, diag([1, 2, 1, 4]))
    for i, x in [(3, 1), (2, 5), (1, 2)]:
        A = mat_mul(A, upper_elem(n, i, x))
    samples.append(("4x4 full LDU", A))

    n = 5
    B = eye(n)
    for i, x in [(1, 1), (2, 2), (3, 1), (4, 1), (2, 3)]:
        B = mat_mul(B, lower_elem(n, i, x))
    B = mat_mul(B, diag([2, 1, 3, 1, 1]))
    for i, x in [(4, 2), (3, 1), (2, 1), (1, 4)]:
        B = mat_mul(B, upper_elem(n, i, x))
    samples.append(("5x5 full LDU", B))

    # Singular: the rank drops, which is the case the paper's K_{n,k} S_n^k
    # sits in -- totally nonnegative but never totally positive.
    n = 4
    C = eye(n)
    for i, x in [(1, 1), (2, 2), (3, 1)]:
        C = mat_mul(C, lower_elem(n, i, x))
    C = mat_mul(C, diag([1, 1, 0, 2]))
    for i, x in [(3, 1), (2, 1), (1, 1)]:
        C = mat_mul(C, upper_elem(n, i, x))
    samples.append(("4x4 singular", C))

    # A nilpotent shift, closest in shape to S_n^k: every eigenvalue is 0.
    n = 4
    S = zeros(n)
    for i in range(2, n):
        S[i][i - 2] = Fraction(1)
    samples.append(("4x4 shift-squared", S))

    # Defective: lower triangular Toeplitz of (1+t)^3, one eigenvalue of
    # multiplicity 5.  This is the sample a float eigensolver gets wrong.
    n = 5
    P = zeros(n)
    coeffs = [Fraction(1), Fraction(3), Fraction(3), Fraction(1), Fraction(0)]
    for i in range(n):
        for j in range(i + 1):
            P[i][j] = coeffs[i - j]
    samples.append(("5x5 Toeplitz of (1+t)^3", P))

    # Oscillatory type: a tridiagonal-built sample with a spread spectrum.
    n = 4
    J = eye(n)
    for i, x in [(1, 1), (2, 1), (3, 1)]:
        J = mat_mul(J, lower_elem(n, i, x))
    J = mat_mul(J, diag([4, 3, 2, 1]))
    for i, x in [(3, 1), (2, 1), (1, 1)]:
        J = mat_mul(J, upper_elem(n, i, x))
    samples.append(("4x4 oscillatory-type", J))

    return samples


def main():
    checked = 0
    for name, M in build_samples():
        n = len(M)
        worst = min_minor(M)
        assert worst >= 0, (name, "not totally nonnegative", worst)

        cp = charpoly(M)
        assert len(cp) - 1 == n, (name, "charpoly degree", len(cp) - 1)

        # REALITY: the squarefree part has as many distinct
        # real roots as its degree, so the charpoly splits over R.
        sf = squarefree_part(cp)
        distinct = count_real_roots(sf)
        assert distinct == len(sf) - 1, (
            name, "charpoly does not split over R", distinct, len(sf) - 1)

        # NONNEGATIVITY: no real root below 0.
        # A Sturm count on (lo, hi] includes a root sitting exactly at hi, and
        # the singular samples do have the eigenvalue 0, so subtract it back.
        neg = count_real_roots(sf, None, Fraction(0))
        if p_eval(sf, Fraction(0)) == 0:
            neg -= 1
        assert neg == 0, (name, "negative eigenvalue", neg)

        checked += 1
        print(f"PASS: {name:24s} min minor {str(worst):>4s}  "
              f"{distinct} distinct real eigenvalues, none negative")

    assert checked == 6, checked

    # The hypothesis is load-bearing: drop total nonnegativity and reality goes.
    R = zeros(2)
    R[0][0], R[0][1] = Fraction(0), Fraction(-1)
    R[1][0], R[1][1] = Fraction(1), Fraction(0)
    assert min_minor(R) < 0, min_minor(R)
    cpR = charpoly(R)
    assert cpR == [Fraction(1), Fraction(0), Fraction(1)], cpR
    assert count_real_roots(squarefree_part(cpR)) == 0, cpR
    print("PASS: non-TN control        x^2 + 1 has no real root at all")

    # The n = 2 case, also proved directly in Lean (charpoly_roots_card_two):
    # bc >= 0 forces a nonnegative discriminant.
    for (a, b, c, d) in [(0, 1, 4, 0), (-5, 2, 3, 7), (1, 0, 0, 2)]:
        assert (Fraction(a) - Fraction(d)) ** 2 + 4 * Fraction(b) * Fraction(c) >= 0
    print("PASS: n = 2 discriminant    (a-d)^2 + 4bc >= 0 whenever bc >= 0")

    print("ALL PASS")


if __name__ == "__main__":
    main()
