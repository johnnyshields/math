r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.
"""
# Independent finite-determinant route, mpmath (80 digits).
# Companion to r5_repeated_factor.py (exact rational, Part 1) and
# r5_repeated_factor4.py (exact TEST A / TEST C).
#
# f(t) = (1-t)^6, C = 1, F_p = 1/((1-p)+p(1-t)^6), B_j = [t^j]F_p,
# D_{n,3}(p) = det[B_{n-i+j}]_{i,j=1..3}.   Scaling 1-p = lam/n^6.
#
# Claim under test: does R_n(lam) = D_{n,3}(1-lam/n^6)/D_{n,3}(1) converge to
#   (i)  J_3(lam)/J_3(0)      -- thm:Newton-face, exposed face P = z^6+lam, H = 1
#   (ii) Phi_6(lam)           -- the rank-one profile of thm:repeated-factor
# Fit R_n = A + B/n on a ladder and compare A to both.

from mpmath import mp, mpf, matrix, det, factorial as mfac, fabs

mp.dps = 80

M6 = 6


def B_coeffs(N, p):
    den = [mpf(0)] * (M6 + 1)
    from math import comb
    for j in range(1, M6 + 1):
        den[j] = p * mpf((-1) ** j * comb(M6, j))
    inv = [mpf(0)] * (N + 1)
    inv[0] = mpf(1)
    for n in range(1, N + 1):
        acc = mpf(0)
        for j in range(1, min(M6, n) + 1):
            acc += den[j] * inv[n - j]
        inv[n] = -acc
    return inv


def D_n3(n, p):
    B = B_coeffs(n + 3, p)
    A = matrix(3, 3)
    for i in range(3):
        for j in range(3):
            A[i, j] = B[n - (i + 1) + (j + 1)]
    return det(A)


def mu(s, lam, order=500):
    tot = mpf(0)
    pw = mpf(1)
    for r in range(order + 1):
        N = M6 * (r + 1) - s
        if N > 0:
            tot += (mpf(-1) ** r) * pw / mfac(N - 1)
        pw *= lam
        if pw != 0 and r > 20 and fabs(pw / mfac(M6 * (r + 1))) < mpf(10) ** (-70):
            break
    return tot


def J3(lam):
    A = matrix(3, 3)
    for i in range(3):
        for j in range(3):
            A[i, j] = mu(i + j, lam)
    return det(A)


def Phi6(lam):
    return mu(0, lam) / mu(0, mpf(0))


def fit_A_B(ns, vals):
    """Least-squares-free two-point fit on the two largest n:  R = A + B/n."""
    n1, n2 = ns[-2], ns[-1]
    r1, r2 = vals[-2], vals[-1]
    # r = A + B/n
    B = (r1 - r2) / (mpf(1) / n1 - mpf(1) / n2)
    A = r1 - B / n1
    return A, B


print("=" * 78)
print("Independent route: R_n = D_{n,3}(1-lam/n^6)/D_{n,3}(1), fitted A + B/n")
print("=" * 78)

for lam_exp in (4, 5, 6):
    lam = mpf(10) ** lam_exp
    j3n = J3(lam) / J3(mpf(0))
    p6n = Phi6(lam)
    print(f"\nlambda = 1e{lam_exp}")
    print(f"   J_3(lam)/J_3(0) = {mp.nstr(j3n, 12)}")
    print(f"   Phi_6(lam)      = {mp.nstr(p6n, 12)}")
    print(f"   profile gap     = {mp.nstr(fabs(j3n - p6n), 6)}")
    ns, vals = [], []
    for n in (60, 100, 150, 220, 320, 460):
        p = mpf(1) - lam / mpf(n) ** 6
        if p <= 0:
            continue
        Rn = D_n3(n, p) / D_n3(n, mpf(1))
        ns.append(n); vals.append(Rn)
        print(f"     n={n:4d}  R_n = {mp.nstr(Rn, 12):>16}"
              f"   |R_n-J_3/J_3(0)| = {mp.nstr(fabs(Rn-j3n), 4):>10}"
              f"   |R_n-Phi_6| = {mp.nstr(fabs(Rn-p6n), 4):>10}")
    A, Bc = fit_A_B(ns, vals)
    eJ, eP = fabs(A - j3n), fabs(A - p6n)
    print(f"   extrapolated A = {mp.nstr(A, 12)}   (B = {mp.nstr(Bc, 6)})")
    print(f"     |A - J_3/J_3(0)| = {mp.nstr(eJ, 4)}      |A - Phi_6| = {mp.nstr(eP, 4)}")
    assert eJ < eP / 20, (lam_exp, mp.nstr(eJ, 6), mp.nstr(eP, 6))
    assert eJ < fabs(j3n - p6n) / 20, (lam_exp, mp.nstr(eJ, 6))
    print("     -> extrapolant matches the Newton profile, not Phi_6.  OK")

print()
print("ALL CHECKS PASSED: the finite rank-3 determinant's edge profile is J_3,")
print("not the scalar Mittag-Leffler profile Phi_6.")
