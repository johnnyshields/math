"""Search small connected profiles for coequal pairs (same function, same span) that are neither
translates nor half-turns of one another, and test whether the pair cell-splice difference
PSD(P) - PSD(P') (the cutoff-two current J_2 of the landing) vanishes identically.

Functions are compared as polynomials in the free letters h_1, h_2, ... by evaluation at several
random points modulo a large prime.  A nonzero value at any point proves the polynomial nonzero;
agreement at all points is taken as equality.
"""
import itertools
import random
import sys

PRIME = (1 << 61) - 1
NPTS = 4
random.seed(12345)
H = [[0] + [random.randrange(1, PRIME) for _ in range(40)] for _ in range(NPTS)]


def hval(pt, l):
    if l < 0:
        return 0
    if l == 0:
        return 1
    return H[pt][l]


def det_mod(mat):
    n = len(mat)
    a = [row[:] for row in mat]
    d = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if a[r][c] % PRIME:
                piv = r
                break
        if piv is None:
            return 0
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            d = -d
        d = d * a[c][c] % PRIME
        inv = pow(a[c][c], PRIME - 2, PRIME)
        for r in range(c + 1, n):
            f = a[r][c] * inv % PRIME
            if f:
                for k in range(c, n):
                    a[r][k] = (a[r][k] - f * a[c][k]) % PRIME
    return d % PRIME


def schur_val(pt, xi, ze):
    n = len(xi)
    return det_mod([[hval(pt, xi[i] - ze[j]) for j in range(n)] for i in range(n)])


def psd_val(pt, xi, ze, M):
    n = len(xi)
    base = [[hval(pt, xi[i] - ze[j]) for j in range(n)] for i in range(n)]
    a = [row[:] for row in base]
    for i in range(n):
        a[i][n - 1] = hval(pt, xi[i] + 1)
    b = [row[:] for row in base]
    for j in range(n):
        b[0][j] = hval(pt, M + 1 - ze[j])
    return (det_mod(a) - det_mod(b)) % PRIME


def rotate(xi, ze):
    M = xi[0]
    return tuple(M - z for z in reversed(ze)), tuple(M - x for x in reversed(xi))


def profiles(n, M):
    # xi strictly decreasing, xi[0] == M, xi >= 1 ; ze strictly decreasing, ze[-1] == 0, ze < M
    for xr in itertools.combinations(range(M - 1, 0, -1), n - 1):
        xi = (M,) + xr
        for zr in itertools.combinations(range(M - 1, 0, -1), n - 1):
            ze = zr + (0,)
            if any(xi[i] <= ze[i] for i in range(n)):
                continue
            if any(ze[i] > xi[i + 1] for i in range(n - 1)):
                continue
            yield xi, ze


def main():
    maxM = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    found = 0
    zeros = []
    for n in (3, 4, 5, 6):
        for M in range(3, maxM + 1):
            groups = {}
            for xi, ze in profiles(n, M):
                key = tuple(schur_val(p, xi, ze) for p in range(NPTS))
                groups.setdefault(key, []).append((xi, ze))
            for key, lst in groups.items():
                for (a, b) in itertools.combinations(lst, 2):
                    if b == rotate(*a):
                        continue
                    found += 1
                    da = tuple(psd_val(p, *a, M) for p in range(NPTS))
                    db = tuple(psd_val(p, *b, M) for p in range(NPTS))
                    zero = da == db
                    if zero:
                        print("ZERO pair-splice difference:", n, M, a, b)
                        zeros.append((n, M, a, b))
    print("coequal non-translate non-half-turn pairs examined:", found)
    assert found > 0 and not zeros, zeros[:2]


main()
