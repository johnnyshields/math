"""The clock coefficient of J_b vanishes for the neutralized array (ph:stationary-packet).

For G, C of degree < M (G_M = C_M = 0) and A(j,k) = kappa (G_k C_{M-j} - C_k G_{M-j}) on the box
[0, M]^2, the prefix C(b, D) = -sum_{j-k=D, k>=b} A(j,k) at D = 1 - b, the coefficient of the
clock letter H_0 in J_b = sum_D C(b,D) H_{D+b-1}, is zero for every 1 <= b <= M.  So the packet's
J_b (clock included) equals the landing's J_b (positive letters only).  Exact rationals.
"""
import random
from fractions import Fraction as Fr


def main():
    random.seed(3)
    for M in range(2, 9):
        for _ in range(5):
            G = [Fr(random.randint(-5, 5), random.randint(1, 4)) for _ in range(M)] + [Fr(0)]
            C = [Fr(random.randint(-5, 5), random.randint(1, 4)) for _ in range(M)] + [Fr(0)]
            kappa = Fr(random.randint(1, 7))

            def A(j, k):
                if 0 <= j <= M and 0 <= k <= M:
                    return kappa * (G[k] * C[M - j] - C[k] * G[M - j])
                return Fr(0)

            for b in range(1, M + 1):
                D = 1 - b
                pref = -sum(A(k + D, k) for k in range(max(b, 0), M - D + 1))
                assert pref == 0, (M, b, pref)
    print("theta prefix vanishes for all M <= 8, 1 <= b <= M")
    print("ALL PASS")


main()
