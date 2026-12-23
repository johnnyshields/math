#!/usr/bin/env python3
r"""Paper section 6 (Oscillatory exterior transfer matrices) -- sec:transfer, thm:transfer.

The proof asserts "For k<R the entries on the first sub- and super-diagonals are
positive" with no formula.  Two questions the assertion needs settled:

(1) WHICH minors are they?  Jacobi's complementary-minor identity gives, with
    m = n-k and 0-based indices,

        (K_{n,k})_{u,c} = det T_{n,k}[ rows != c, cols != u ] / Delta_{n,k},

    so the (u,v) entry of \what K_{n,k} = K_{n,k}[0..m-1, k..n-1] is that minor
    at c = k+v.  Its row and column sets are intervals with ONE HOLE, so it is
    rectangular only when the hole sits at an end: thm:hook, stated for
    rectangular minors, does not cover it.  The applicable criterion is
    lem:app-skew-hook / eq:app-skew-hook-criterion, which is what the proof of
    thm:transfer now cites; rem:Karlin-hook is where the printed form of
    Karlin's condition is reported as misprinted, not where the criterion is
    stated.  This script records the coupling.

(2) Is the claim TRUE for a RATIONAL symbol with k < R?  verify_K_total_positivity.py
    tests gamma>0 (nonrational) and one rational a=b=2 symbol at k=1 only.  A failure at some
    rational (n,k) with k<R would be a correctness defect, not a missing
    formula.  Swept here over a,b <= 4 and EVERY k < R -- thm:transfer states
    oscillation for all k < R with no parity restriction -- and k+2 <= n <= 9.

Also recorded: for a NONRATIONAL symbol the skew hook condition of
verify_appB_skew_hook_criterion.py is vacuous (a = infinity, or b = infinity, or
gamma > 0 which is Karlin's part (b), unaffected by the misprint), so the
off-diagonal positivity is immediate there.  Only the rational k < R case needs
the corrected general criterion.
"""

import itertools
from fractions import Fraction


def d_coeffs(gamma_terms, alphas, betas, N):
    """d_0..d_N of e^{gamma z} prod(1+alpha z)/prod(1-beta z), exact rationals.

    gamma_terms is the rational gamma; the exponential is expanded to order N.
    """
    c = [Fraction(0)] * (N + 1)
    g = Fraction(gamma_terms)
    fact = Fraction(1)
    for n in range(N + 1):
        c[n] = g ** n / fact if n else Fraction(1)
        fact *= (n + 1)
    for a in alphas:
        for m in range(N, 0, -1):
            c[m] += a * c[m - 1]
    for b in betas:
        for m in range(1, N + 1):
            c[m] += b * c[m - 1]
    return c


def det_frac(M):
    n = len(M)
    M = [row[:] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        det *= M[col][col]
        inv = Fraction(1) / M[col][col]
        for r in range(col + 1, n):
            f = M[r][col] * inv
            if f:
                for c2 in range(col, n):
                    M[r][c2] -= f * M[col][c2]
    return det


def sub(d, I, J, k):
    return [[(d[k + j - i] if 0 <= k + j - i < len(d) else Fraction(0))
             for j in J] for i in I]


def entry_minor(d, n, k, u, v):
    """det T_{n,k}[rows != k+v, cols != u]."""
    rows = [i for i in range(n) if i != k + v]
    cols = [j for j in range(n) if j != u]
    return det_frac(sub(d, rows, cols, k)), rows, cols


def is_interval(s):
    return s == list(range(s[0], s[-1] + 1))


def inverse_block(d, n, k):
    r"""\what K_{n,k} entries via Jacobi, as exact Fractions."""
    T = sub(d, list(range(n)), list(range(n)), k)
    Delta = det_frac(T)
    assert Delta != 0, f"Delta_{{{n},{k}}} = 0"
    m = n - k
    out = [[None] * m for _ in range(m)]
    for u in range(m):
        for v in range(m):
            minor, _, _ = entry_minor(d, n, k, u, v)
            out[u][v] = minor / Delta
    return out, Delta


def check_against_true_inverse(d, n, k):
    """Jacobi identity check: compare with an exact matrix inverse."""
    T = sub(d, list(range(n)), list(range(n)), k)
    # exact Gauss-Jordan inverse
    A = [row[:] + [Fraction(1) if i == j else Fraction(0) for j in range(n)]
         for i, row in enumerate(T)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    Tinv = [row[n:] for row in A]
    m = n - k
    K, _ = inverse_block(d, n, k)
    for u in range(m):
        for v in range(m):
            # K_{n,k} = E_n T^{-1} E_n, then rows 0..m-1, cols k..n-1
            want = (-1) ** u * (-1) ** (k + v) * Tinv[u][k + v]
            assert K[u][v] == want, (
                f"n={n},k={k} entry ({u},{v}): Jacobi {K[u][v]} != {want}")


if __name__ == '__main__':
    print("=" * 74)
    print("(1) the Jacobi identity for the entries, and whether the index sets")
    print("    are rectangular")
    print("=" * 74)
    d = d_coeffs(Fraction(1), [Fraction(1, 2)], [Fraction(1, 3)], 24)   # gamma>0
    holes = interval_holes = 0
    for (n, k) in [(5, 1), (6, 1), (7, 3), (8, 3), (9, 5)]:
        check_against_true_inverse(d, n, k)
        m = n - k
        noninterval = []
        for u in range(m):
            for v in range(m):
                # thm:transfer's claim is about the FIRST sub- and
                # super-diagonals, v = u +- 1.  Including v = u would let the
                # tally below be satisfied by diagonal entries alone.
                if abs(u - v) != 1:
                    continue
                minor, rows, cols = entry_minor(d, n, k, u, v)
                assert minor > 0, f"n={n},k={k} ({u},{v}) minor = {minor}"
                holes += 1
                if is_interval(rows) and is_interval(cols):
                    interval_holes += 1
                else:
                    noninterval.append((u, v))
        print(f"  n={n},k={k}: Jacobi identity verified for every entry; "
              f"all {2*m-2} off-diagonal minors > 0")
        print(f"    non-rectangular index sets among them: "
              f"{len(noninterval)} of {2*m-2}")
    print(f"  overall: {holes - interval_holes} of {holes} off-diagonal entries "
          f"(v = u +- 1) are NOT rectangular minors")
    assert holes - interval_holes > 0, (
        "if every tridiagonal entry were rectangular, thm:hook would suffice")

    print()
    print("=" * 74)
    print("(2) rational symbols, every k < R = max(a,b), both parities: are")
    print("    sub- and super-diagonal entries positive?")
    print("=" * 74)
    ALPHAS = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(1, 7)]
    BETAS = [Fraction(2), Fraction(3), Fraction(5), Fraction(7)]
    fails = []
    rows_reported = 0
    parity = {}
    for a in range(0, 5):
        for b in range(0, 5):
            R = max(a, b)
            if R == 0:
                continue
            d = d_coeffs(Fraction(0), ALPHAS[:a], BETAS[:b], 30)
            for k in range(1, R):                       # every k < R, both parities
                for n in range(k + 2, 10):
                    T = sub(d, list(range(n)), list(range(n)), k)
                    if det_frac(T) == 0:
                        continue                        # not a strict stratum
                    m = n - k
                    bad = []
                    for u in range(m - 1):
                        for (uu, vv) in ((u, u + 1), (u + 1, u)):
                            minor, _, _ = entry_minor(d, n, k, uu, vv)
                            if minor <= 0:
                                bad.append((uu, vv, minor))
                    if bad:
                        fails.append((a, b, k, n, bad[:2]))
                    rows_reported += 1
                    parity[k % 2] = parity.get(k % 2, 0) + 1
    print(f"  {rows_reported} strict rational strata (a,b,k,n) swept, "
          f"every k < R (both parities), k+2 <= n <= 9")
    print(f"    by parity: {parity.get(1,0)} odd k, {parity.get(0,0)} even k")
    # thm:transfer places no parity restriction on k < R, so a sweep that
    # reached only odd k would leave half the statement untested.
    assert parity.get(0, 0) > 0, "no even k < R was exercised"
    assert parity.get(1, 0) > 0, "no odd k < R was exercised"
    if fails:
        print(f"  FAILURES: {len(fails)}")
        for a, b, k, n, bad in fails[:8]:
            print(f"    a={a} b={b} k={k} n={n}: {bad}")
    else:
        print("  no failure: every first sub- and super-diagonal minor is > 0")
    assert not fails, "thm:transfer's off-diagonal positivity fails for a rational symbol"

    print()
    print("=" * 74)
    print("(3) at the terminal rank k = R the claim is correctly excluded")
    print("=" * 74)
    # thm:transfer's terminal statement is about a BALANCED terminal rank,
    # a = b = R.  Unbalanced (3,2) and (2,3) are not strict rank-R strata at all
    # -- at a=3, b=2, R=3, n=6 one has Delta_{6,3} > 0 but Delta_{3,6} = 0, so
    # \what K_{6,3} is singular.  Guarding on Delta_{n,R} alone would let those
    # through, so both hook minors are formed.
    n_balanced = 0
    for a, b in [(3, 2), (2, 3), (2, 2), (3, 3)]:
        R = max(a, b)
        d = d_coeffs(Fraction(0), ALPHAS[:a], BETAS[:b], 30)
        n = R + 3
        Dn = det_frac(sub(d, list(range(n)), list(range(n)), R))
        Dkn = det_frac(sub(d, list(range(R)), list(range(R)), n))
        if Dn == 0 or Dkn == 0:
            which = "Delta_{%d,%d}" % (n, R) if Dn == 0 else "Delta_{%d,%d}" % (R, n)
            print(f"  a={a} b={b} k=R={R}: {which} = 0 (not a strict stratum)")
            continue
        if a != b:
            print(f"  a={a} b={b} k=R={R}: unbalanced, outside the claim")
            continue
        m = n - R
        upper = [(u, v) for u in range(m) for v in range(u + 1, m)
                 if entry_minor(d, n, R, u, v)[0] != 0]
        print(f"  a={a} b={b} k=R={R}, n={n}: entries above the diagonal that "
              f"are nonzero: {len(upper)} of {m*(m-1)//2}")
        # the paper's claim is LOWER TRIANGULAR, i.e. the whole strictly upper
        # part vanishes -- not merely that some superdiagonal entry does
        assert not upper, (
            "thm:transfer: at a balanced terminal rank \\what K_{n,R} is lower "
            f"triangular, but these entries above the diagonal are nonzero: {upper}")
        n_balanced += 1
    assert n_balanced > 0, "no balanced terminal case was exercised"

    print()
    print("=" * 74)
    print("ALL TRANSFER OFF-DIAGONAL CHECKS PASSED")
    print("=" * 74)
