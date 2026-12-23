#!/usr/bin/env python3
r"""Paper appendix B (Rational endpoint-order combinatorics) -- lem:app-skew-hook,
eq:app-skew-hook-criterion; and paper section 3 -- rem:Karlin-hook.

scripts/check_karlin_general_index.py already shows, exhaustively on a finite
window of one-sided index sets, that the printed left inequality of Karlin's
Theorem 10.1(c) over-predicts positivity for b >= 2 while the paper's proposed
replacement

    j_{m-b} + b - a <= i_m                                             (REP)

is exact.  That is evidence, not a proof, and the referee asks for one.

This script supplies the missing identification.  Under the standard
index-set-to-skew-shape dictionary for a Toeplitz minor of a PF sequence,

    lambda_p = j_{n+1-p} - (n-p),      mu_p = i_{n+1-p} - (n-p),

(REP) is EXACTLY the skew hook condition

    lambda_{p+b} - mu_p <= a       for all p >= 1.                     (SKEW)

Two specializations pin it down:

  * mu = empty (i_m = m-1) turns (SKEW) into lambda_{b+1} <= a, which is
    precisely Berele-Regev, Cor. 6.5 (H(k,l;n) with k = b even and l = a odd
    variables) -- the theorem the proof of thm:hook already cites.
  * a = 0 turns (SKEW) into lambda_{p+b} <= mu_p, i.e. every column of
    lambda/mu has length at most b, which is the exact vanishing criterion for
    s_{lambda/mu} in b variables.

So (REP) is the skew form of the hook criterion the paper already uses, not a
new guess.  Checks:

  (1) the (REP) <-> (SKEW) translation, over all index sets in a window;
  (2) at mu = empty, (SKEW) <-> Berele-Regev lambda_{b+1} <= a;
  (3) at a = 0, (SKEW) <-> all column lengths of lambda/mu at most b, and both
      agree with the actual determinant;
  (4) (SKEW) against the actual minor for a > 0 as well;
  (5) the SCOPE limit: (REP) is a claim about Karlin's one-sided case l = l_1 = 0
      only.  Report that the two-sided case is untested here, so the remark must
      not claim it.
"""

import itertools
from fractions import Fraction

NEG_INF = None


def d_coeffs(alphas, betas, N):
    """Exact d_0..d_N of prod(1 + alpha z) / prod(1 - beta z)."""
    c = [Fraction(1)] + [Fraction(0)] * N
    for a in alphas:
        for m in range(N, 0, -1):
            c[m] += a * c[m - 1]
    for b in betas:
        for m in range(1, N + 1):
            c[m] += b * c[m - 1]
    return c


def minor(d, I, J):
    """det [ d_{j_q - i_p} ], d_m = 0 for m < 0, by fraction-free elimination."""
    n = len(I)
    M = [[(d[J[q] - I[p]] if 0 <= J[q] - I[p] < len(d) else Fraction(0))
          for q in range(n)] for p in range(n)]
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


def jj(J, m, n):
    """Karlin's convention: j_m = -inf for m < 1, +inf for m > n."""
    if m < 1:
        return NEG_INF
    if m > n:
        return 'inf'
    return J[m - 1]


def rep_holds(I, J, a, b):
    """(REP): j_{m-b} + b - a <= i_m for all m, plus i_m <= j_m."""
    n = len(I)
    for m in range(1, n + 1):
        if I[m - 1] > J[m - 1]:
            return False
        v = jj(J, m - b, n)
        if v is NEG_INF:
            continue
        if v == 'inf':
            return False
        if v + b - a > I[m - 1]:
            return False
    return True


def shape(I, J):
    n = len(I)
    lam = [J[n - p] - (n - p) for p in range(1, n + 1)]
    mu = [I[n - p] - (n - p) for p in range(1, n + 1)]
    return lam, mu


def skew_holds(I, J, a, b):
    """(SKEW): lambda_{p+b} - mu_p <= a for all p >= 1, plus mu <= lambda."""
    lam, mu = shape(I, J)
    n = len(lam)
    if any(m > l for m, l in zip(mu, lam)):
        return False
    for p in range(1, n + 1):
        lp = lam[p + b - 1] if p + b - 1 < n else 0
        if lp - mu[p - 1] > a:
            return False
    return True


def column_lengths(lam, mu):
    out = []
    if not lam:
        return out
    for c in range(1, max(lam) + 1):
        out.append(sum(1 for p in range(len(lam))
                       if mu[p] < c <= lam[p]))
    return out


def index_sets(window, n):
    return list(itertools.combinations(range(window), n))


if __name__ == '__main__':
    WINDOW, NMAX = 7, 4

    print("=" * 74)
    print("(1) (REP)  j_{m-b}+b-a <= i_m   <->   (SKEW)  lambda_{p+b}-mu_p <= a")
    print("=" * 74)
    cells = mism = 0
    for a in range(0, 4):
        for b in range(0, 4):
            for n in range(1, NMAX + 1):
                for I in index_sets(WINDOW, n):
                    for J in index_sets(WINDOW, n):
                        cells += 1
                        if rep_holds(I, J, a, b) != skew_holds(I, J, a, b):
                            mism += 1
                            if mism <= 3:
                                print(f"    MISMATCH a={a} b={b} I={I} J={J}")
    print(f"  {cells} cells; mismatches = {mism}")
    assert mism == 0, "the (REP) <-> (SKEW) translation fails"

    print()
    print("=" * 74)
    print("(2) at mu = empty (i_m = m-1): (SKEW) is Berele-Regev lambda_{b+1}<=a")
    print("=" * 74)
    cells = mism = 0
    for a in range(0, 4):
        for b in range(0, 4):
            for n in range(1, NMAX + 1):
                I = tuple(range(n))
                for J in index_sets(WINDOW, n):
                    if any(J[p] < I[p] for p in range(n)):
                        continue
                    lam, mu = shape(I, J)
                    assert all(m == 0 for m in mu), f"mu not empty: {mu}"
                    br = (lam[b] if b < n else 0) <= a
                    cells += 1
                    if br != skew_holds(I, J, a, b):
                        mism += 1
                        print(f"    MISMATCH a={a} b={b} J={J} lam={lam}")
    print(f"  {cells} cells; mismatches = {mism}")
    assert mism == 0, "(SKEW) does not reduce to Berele-Regev Cor. 6.5"
    print("  So (REP) is the skew extension of the hook criterion already cited")
    print("  in the proof of thm:hook (Berele1987HookYoung, Cor. 6.5), and reduces to it")
    print("  exactly on the straight shapes.")

    print()
    print("=" * 74)
    print("(3) at a = 0: (SKEW) is 'every column of lambda/mu has length <= b',")
    print("    and both match the actual determinant")
    print("=" * 74)
    betas = [Fraction(2), Fraction(3), Fraction(5), Fraction(7)]
    cells = mism_col = mism_det = 0
    for b in range(1, 4):
        d = d_coeffs([], betas[:b], 2 * WINDOW + 2)
        for n in range(1, NMAX + 1):
            for I in index_sets(WINDOW, n):
                for J in index_sets(WINDOW, n):
                    lam, mu = shape(I, J)
                    if any(m > l for m, l in zip(mu, lam)):
                        continue
                    cells += 1
                    cols_ok = all(c <= b for c in column_lengths(lam, mu))
                    sk = skew_holds(I, J, 0, b)
                    det = minor(d, I, J)
                    assert det >= 0, f"negative minor {det}"
                    if cols_ok != sk:
                        mism_col += 1
                    if sk != (det > 0):
                        mism_det += 1
                        if mism_det <= 3:
                            print(f"    DET MISMATCH b={b} I={I} J={J} "
                                  f"det={det} skew={sk}")
    print(f"  {cells} cells; column-length mismatches = {mism_col}; "
          f"determinant mismatches = {mism_det}")
    assert mism_col == 0 and mism_det == 0

    print()
    print("=" * 74)
    print("(4) (SKEW) against the actual minor for a > 0 as well")
    print("=" * 74)
    alphas = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)]
    betas = [Fraction(2), Fraction(3), Fraction(5)]
    cells = mism = 0
    for a in range(0, 4):
        for b in range(0, 4):
            d = d_coeffs(alphas[:a], betas[:b], 2 * WINDOW + 2)
            for n in range(1, NMAX + 1):
                for I in index_sets(WINDOW, n):
                    for J in index_sets(WINDOW, n):
                        det = minor(d, I, J)
                        assert det >= 0, f"a={a} b={b} negative minor {det}"
                        cells += 1
                        if (det > 0) != rep_holds(I, J, a, b):
                            mism += 1
                            if mism <= 4:
                                print(f"    MISMATCH a={a} b={b} I={I} J={J} "
                                      f"det={det} rep={rep_holds(I, J, a, b)}")
    print(f"  {cells} cells; mismatches = {mism}")
    assert mism == 0, "(REP) is not exact against the determinant"

    print()
    print("=" * 74)
    print("(5) SCOPE")
    print("=" * 74)
    print("  Every cell above is one-sided: Karlin's l = l_1 = 0, i.e. no")
    print("  reciprocal-variable parameters and no e^{b/z} factor.  Karlin's")
    print("  Theorem 10.1(c) is stated for the two-sided symbol, where the")
    print("  right inequality i_m <= j_{m+l} + l_1 also carries content.  The")
    print("  paper's replacement is verified here only for l = l_1 = 0, so the")
    print("  remark's 'restores the equivalence' must be scoped to that case.")

    print()
    print("=" * 74)
    print("ALL KARLIN SKEW-HOOK CHECKS PASSED")
    print("=" * 74)
