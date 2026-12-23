"""H_1 reduces to the column-zero adjugate entries.

For a coequal pair the diagonal sums sum_{j-k=D} dA(j,k) vanish for every D >= 0 (D > 0: both are
d e / d R_D; D = 0: Euler homogeneity).  Hence the cutoff-one sum over k >= 1 and U-index j-k >= 0
is minus the k = 0 terms:
    H_1 = -sum_{k>=1, j-k>=0} dA(j,k) U_{j-k} = sum_{j>=0} dA(j,0) U_j .
This script checks that identity and H_1 != 0 at generic points (R_0 = 1) for every coequal pair of
at most MAXCELLS cells, and reports pairs with H_1 = 0 (and H_2 = 0)."""
import sys
src = open(__file__.replace("check_H1_reduction.py", "check_coarse_H.py")).read()
head = src.split("bad = []")[0]
exec(head)


def dA(a, b, M, R, j, k):
    xa, za = beta(list(a[0]), list(a[1]))
    xb, zb = beta(list(b[0]), list(b[1]))
    return (absadj(xa, za, cmat(xa, za, R), j, k) - absadj(xb, zb, cmat(xb, zb, R), j, k)) % P


zero1 = zero12 = 0
for a, b in pairs:
    M = beta(list(a[0]), list(a[1]))[0][0]
    R = [1] + [random.randrange(1, P) for _ in range(3 * M)]
    U = [1]
    for n in range(1, 3 * M):
        U.append(-sum(R[i] * U[n - i] for i in range(1, n + 1)) % P)
    xa, za = beta(list(a[0]), list(a[1]))
    xb, zb = beta(list(b[0]), list(b[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    cache = {}

    def D(j, k):
        if (j, k) not in cache:
            cache[(j, k)] = (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
        return cache[(j, k)]
    h1 = (-sum(D(j, k) * U[j - k] for k in range(1, M + 1) for j in range(k, M + 1))) % P
    red = sum(D(j, 0) * U[j] for j in range(0, M + 1)) % P
    assert h1 == red, (a, b)
    h2 = (-sum(D(j, k) * U[j - k + 1] for k in range(2, M + 1) for j in range(max(0, k - 1), M + 1))) % P
    zero1 += h1 == 0
    zero12 += (h1 == 0 and h2 == 0)
print("pairs:", len(pairs), "identity H_1 = sum_j dA(j,0) U_j holds in all")
print("pairs with H_1 = 0:", zero1, " with H_1 = H_2 = 0:", zero12)
