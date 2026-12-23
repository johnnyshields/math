"""For the four non-half coequal pairs with J_2 = 0 (<= 11 cells): is LandingAllKZero true, i.e. is
sum_{j-k=q} dA(j,k) = 0 for every q < 0 (generic point, R_0 = 1)?  Asserts it is FALSE for all four, so
these pairs lie in the K_a != 0 branch of ph:gradient (opposite own field), not the all-K=0 branch where the
paper claims H_2^{[lambda]} != 0."""
import sys
src = open(__file__.replace("check_K_nonhalf.py", "check_coarse_H.py")).read().split("bad = []")[0]
sys.argv = ["x", "11"]
exec(src)
four = [(((2,3,2,1),(0,1,0)),((3,2,2,1),(1,0,0))), (((1,2,1,3,2),(0,0,0,0)),((1,3,2,1,2),(0,0,0,0))),
        (((2,2,3,2,1),(0,0,1,0)),((3,2,2,2,1),(1,0,0,0))), (((2,3,3,2,1),(0,1,1,0)),((3,3,2,2,1),(1,1,0,0)))]
for a, b in four:
    assert (a, b) in pairs or (b, a) in pairs
    xa, za = beta(list(a[0]), list(a[1])); xb, zb = beta(list(b[0]), list(b[1]))
    M = xa[0]
    R = [1] + [random.randrange(1, P) for _ in range(3 * M)]
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    nz = []
    for q in range(-M, 0):
        s = 0
        for j in range(M + 1):
            k = j - q
            if 0 <= k <= M:
                s += absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)
        if s % P:
            nz.append(q)
    print(a, b, "nonzero K-diagonals q<0:", nz)
    assert nz
print("PASS: all four have some K_a != 0")
