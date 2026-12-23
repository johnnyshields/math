"""The bare-pair minor threshold is Chebyshev, and the binding certificate is one named minor.

For the symbol 1 + b z + z^2 the least b tolerated by all Toeplitz minors of size <= S is
2 cos(pi/(S+1)).  That is not an empirical fit.  The determinant A_1^{(n)} of the coefficient
sequence (1, b, 1, 0, 0, ...) is the tridiagonal determinant tridiag(1, b, 1) of size n, which
IS the Chebyshev polynomial of the second kind U_n(b/2); its largest root is 2 cos(pi/(n+1)).
So the threshold is the path-graph eigenvalue bound, and the minor that binds is A_1^{(S)}
itself -- no minor of smaller size rejects first.

The consequence worth stating: minors of size <= S confine a conjugate pair of a bare quadratic
to within pi/(S+1) of the negative ray, and that angle goes to zero as S grows.  This is the
exact rate at which the finite certificates approach Aissen--Schoenberg--Whitney on this family.
It does NOT generalize -- adjoining real roots changes the law, and an entire symbol with a pair
outside the pi/4 cone can clear every minor of size <= 5 -- so this is a sharp statement about
one family and not a sector law.

The identification is checked as an exact identity in rationals against the determinant, at six
values of b including zero and a negative one, so it is a check and not a definition.
"""

from fractions import Fraction as F
from mpmath import mp, mpf, cos, pi, acos, degrees

mp.dps = 40


def det_exact(M):
    n = len(M)
    if n == 0:
        return F(1)
    A = [row[:] for row in M]
    sign = 1
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        for row in range(col + 1, n):
            f = A[row][col] / pv
            if f == 0:
                continue
            for k in range(col, n):
                A[row][k] -= f * A[col][k]
    out = F(sign)
    for i in range(n):
        out *= A[i][i]
    return out


def Amn(a, m, n):
    if n == 0:
        return F(1)

    def e(i, j):
        k = m + i - j
        return a[k] if 0 <= k < len(a) else F(0)

    return det_exact([[e(i, j) for j in range(1, n + 1)] for i in range(1, n + 1)])


def cheb_u(n, b):
    """U_n(b/2) by the recurrence U_{k+1} = b U_k - U_{k-1}, U_0 = 1, U_1 = b.

    This is the tridiagonal determinant recurrence, so it is the same object twice and the
    identification below is a genuine check rather than a definition.
    """
    prev, cur = 1, b
    if n == 0:
        return prev
    for _ in range(n - 1):
        prev, cur = cur, b * cur - prev
    return cur


def main():
    print("[1] A_1^(n) of (1, b, 1, 0, ...) is the Chebyshev polynomial U_n(b/2)")
    for b in [F(1), F(3, 2), F(7, 4), F(5, 2), F(0), F(-1)]:
        a = [F(1), F(b), F(1)] + [F(0)] * 14
        for n in range(1, 8):
            got = Amn(a, 1, n)
            want = cheb_u(n, b)
            assert got == want, (b, n, got, want)
        print(f"    b = {b}: A_1^(n) = U_n(b/2) for n = 1..7")
    print()

    print("[2] so the least b with A_1^(S) >= 0 is 2 cos(pi/(S+1))")
    for S in range(2, 9):
        pred = 2 * cos(pi / (S + 1))
        # the largest root of U_S(x/2) is exactly 2cos(pi/(S+1))
        val = cheb_u(S, pred)
        assert abs(val) < mpf("1e-25"), (S, val)
        # just below it the determinant is negative
        below = cheb_u(S, pred - mpf("1e-6"))
        assert below < 0, (S, below)
        print(f"    S = {S}: 2cos(pi/{S+1}) = {mp.nstr(pred, 10)}"
              f"   U_S at it = {mp.nstr(val, 3)},  just below = {mp.nstr(below, 3)}")
    print()

    print("[3] the pair's half-angle at that threshold")
    for S in range(2, 7):
        b = 2 * cos(pi / (S + 1))
        # roots of 1 + b z + z^2 have modulus 1 and argument +- arccos(-b/2)
        th = acos(-b / 2)
        print(f"    S = {S}: b = {mp.nstr(b, 8)},  pair at {mp.nstr(degrees(th), 6)} deg"
              f"  (pi - pi/{S+1} from 0, i.e. pi/{S+1} from the negative ray)")
    print()

    print("[4] A_1^(n) is the BINDING minor: no smaller-index minor rejects first")
    for S in range(2, 7):
        b0 = 2 * cos(pi / (S + 1))
        bb = F(int((b0 - mpf("1e-3")) * 10**6), 10**6)
        a = [F(1), bb, F(1)] + [F(0)] * 14
        first = None
        for n in range(1, S + 1):
            for m in range(0, 6):
                if Amn(a, m, n) < 0:
                    if first is None or n < first[1]:
                        first = (m, n)
        assert first is not None, S
        assert first[1] == S, (S, first)
        print(f"    S = {S}: just below threshold, first negative minor has size {first[1]}"
              f" at (m,n) = {first}")
    print()
    print("check_chebyshev_threshold.py: ALL PASS")


if __name__ == "__main__":
    main()
