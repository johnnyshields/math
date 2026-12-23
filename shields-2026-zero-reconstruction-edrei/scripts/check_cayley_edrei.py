#!/usr/bin/env python3
"""The Cayley germ at an integral point is a rational Schoenberg-Edrei symbol.

Checks the identification behind `EdreiRecon.CayleyEdrei`, which discharges the hook
hypothesis of `prop:app-no-finite` at every M >= 1 rather than only at M = 1.

Sections
  (i)   the recursion defining d-hat is the differential equation (1 - s z^2) Y' = Y
  (ii)  at s = 1/(4M^2) the germ IS the rational symbol with M numerator and M
        denominator parameters, all equal to c = 1/(2M): coefficients agree exactly
  (iii) that is not an accident of the value of c -- any other parameter split of the
        same total, or any other c, breaks the identity
  (iv)  the hook law then decides the rectangles: R_{r,k} > 0 for every r <= M and
        every k >= 1
  (v)   and the bound M is sharp, so the parameters are load-bearing: R_{r,k} = 0
        whenever r and k both exceed M, which no determinantal induction could give
  (vi)  the hook law's boundary, checked directly on the identified symbol: a straight
        test is positive exactly when lambda_{M+1} <= M

Exact arithmetic throughout (fractions.Fraction); no floating point.
"""

import itertools
import sys
from fractions import Fraction as F

NMAX = 26


def cayley_hat(s, n):
    """The recursion (n+2) d_{n+2} = d_{n+1} + n s d_n, with d_0 = d_1 = 1."""
    d = [F(1), F(1)]
    for m in range(0, n):
        d.append((d[m + 1] + m * s * d[m]) / (m + 2))
    return d[n]


def cayley_hat_seq(s, N):
    d = [F(1), F(1)]
    for m in range(0, N):
        d.append((d[m + 1] + m * s * d[m]) / (m + 2))
    return d[: N + 1]


def conv(a, b, N):
    return [sum(a[m] * b[n - m] for m in range(n + 1)) for n in range(N + 1)]


def root_seq(x, N):
    return [F(1)] + [x] + [F(0)] * (N - 1)


def geom_seq(b, N):
    return [b ** n for n in range(N + 1)]


def edrei_seq(num, den, N):
    out = [F(1)] + [F(0)] * N
    for x in num:
        out = conv(out, root_seq(x, N), N)
    for b in den:
        out = conv(out, geom_seq(b, N), N)
    return out


def toeplitz_minor(d, r, k):
    """det of the r x r Toeplitz minor at shift k, i.e. the rectangle R_{r,k}."""
    def ent(i, j):
        idx = k + j - i
        return d[idx] if 0 <= idx < len(d) else F(0)
    return det([[ent(i, j) for j in range(r)] for i in range(r)])


def jacobi_trudi(d, lam):
    r = len(lam)
    def ent(i, j):
        idx = lam[i] - i + j
        return d[idx] if 0 <= idx < len(d) else F(0)
    return det([[ent(i, j) for j in range(r)] for i in range(r)])


def det(M):
    n = len(M)
    if n == 0:
        return F(1)
    A = [row[:] for row in M]
    out = F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            out = -out
        out *= A[c][c]
        inv = F(1) / A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] * inv
            if f != 0:
                for j in range(c, n):
                    A[r][j] -= f * A[c][j]
    return out


# ---------------------------------------------------------------- (i)
def section_i():
    print("(i) the recursion is the differential equation")
    # (1 - s z^2) Y' = Y reads, coefficientwise at index n, as
    #   (n+1) y_{n+1} - s (n-1) y_{n-1} = y_n
    for s in (F(1, 4), F(1, 16), F(1, 36), F(3, 7)):
        d = cayley_hat_seq(s, NMAX)
        for n in range(0, NMAX - 1):
            lhs = (n + 1) * d[n + 1] - (s * (n - 1) * d[n - 1] if n >= 2 else F(0))
            assert lhs == d[n], (s, n, lhs, d[n])
    print(f"    (n+1)y_(n+1) - s(n-1)y_(n-1) == y_n for n < {NMAX - 1}, at four values of s")


# ---------------------------------------------------------------- (ii)
def section_ii():
    print("(ii) the identification at an integral point")
    for M in range(1, 7):
        c = F(1, 2 * M)
        s = F(1, 4 * M * M)
        assert s == c * c, M
        assert 2 * M * c == 1, M
        lhs = cayley_hat_seq(s, NMAX)
        rhs = edrei_seq([c] * M, [c] * M, NMAX)
        assert lhs == rhs, (M, [i for i in range(NMAX + 1) if lhs[i] != rhs[i]][:3])
    print(f"    d-hat(1/(4M^2)) == edreiSeq(M copies of 1/(2M), M copies of 1/(2M))"
          f" through degree {NMAX}, for M = 1..6")


# ---------------------------------------------------------------- (iii)
def section_iii():
    print("(iii) the parameter values are forced")
    broke = 0
    for M in range(1, 5):
        s = F(1, 4 * M * M)
        target = cayley_hat_seq(s, 8)
        # a different common parameter
        for num in (F(1, M), F(1, 4 * M), F(1, 2 * M + 1)):
            if num == F(1, 2 * M):
                continue
            assert edrei_seq([num] * M, [num] * M, 8) != target, (M, num)
            broke += 1
        # an unequal numerator/denominator count of the same total mass
        if M >= 2:
            c = F(1, 2 * M)
            assert edrei_seq([c] * (M - 1), [c] * (M + 1), 8) != target, M
            assert edrei_seq([c] * (M + 1), [c] * (M - 1), 8) != target, M
            broke += 2
    print(f"    {broke} neighboring parameter choices all fail to reproduce the germ")


# ---------------------------------------------------------------- (iv)
def section_iv():
    print("(iv) the rectangles of at most M rows")
    tested = 0
    for M in range(1, 6):
        s = F(1, 4 * M * M)
        d = cayley_hat_seq(s, NMAX)
        for r in range(1, M + 1):
            for k in range(1, 8):
                v = toeplitz_minor(d, r, k)
                assert v > 0, (M, r, k, v)
                tested += 1
    print(f"    R_(r,k) > 0 for every r <= M and 1 <= k <= 7, M = 1..5 ({tested} minors)")


# ---------------------------------------------------------------- (v)
def section_v():
    print("(v) the bound M is sharp")
    zeros = 0
    for M in range(1, 5):
        s = F(1, 4 * M * M)
        d = cayley_hat_seq(s, NMAX)
        for r in range(M + 1, M + 4):
            for k in range(M + 1, M + 4):
                v = toeplitz_minor(d, r, k)
                assert v == 0, (M, r, k, v)
                zeros += 1
    print(f"    R_(r,k) == 0 whenever r and k both exceed M ({zeros} minors), so the"
          f" parameter count is load-bearing and no determinantal induction reaches it")


# ---------------------------------------------------------------- (vi)
def partitions_le(p, top):
    return [t for t in itertools.product(range(top + 1), repeat=p)
            if all(t[i] >= t[i + 1] for i in range(p - 1))]


def section_vi():
    print("(vi) the hook law on the identified symbol")
    checked = 0
    for M in (1, 2, 3):
        s = F(1, 4 * M * M)
        d = cayley_hat_seq(s, NMAX)
        for p in range(1, M + 3):
            for lam in partitions_le(p, 4):
                v = jacobi_trudi(d, list(lam))
                # lambda_{M+1}, one-indexed, is lam[M] when it exists and 0 otherwise
                tail = lam[M] if M < p else 0
                assert (v > 0) == (tail <= M), (M, lam, v, tail)
                assert v >= 0, (M, lam, v)
                checked += 1
    print(f"    S_lambda > 0 iff lambda_(M+1) <= M on {checked} shapes, and no straight"
          f" test is negative")


def main():
    section_i()
    section_ii()
    section_iii()
    section_iv()
    section_v()
    section_vi()
    print()
    print("All assertions passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
