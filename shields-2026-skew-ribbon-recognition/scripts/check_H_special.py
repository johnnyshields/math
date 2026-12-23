"""Does H_a stay nonzero when U = 1/R is specialized to a polynomial of degree d (R = 1/U a series)?
For each coequal pair (<= MAXCELLS cells, M >= 3, all of them, half or not) evaluate
H_a = -sum_{k>=a} sum_j dA(j,k) U_{j-k+a-1}, a = 1..M, at random U_1..U_d (U_0 = 1) mod 2^61-1, with
the coherent letters R = 1/U.  Reports, per d, the number of pairs with every H_a = 0.
usage: check_H_special.py MAXCELLS"""
import sys
src = open(__file__.replace("check_H_special.py", "check_coarse_H.py")).read()
head = src.split("bad = []")[0]
sys.argv = ["x", sys.argv[1] if len(sys.argv) > 1 else "9"]
exec(head)

def Rfrom(Uc, n):
    R = [1]
    for m in range(1, n):
        R.append(-sum(Uc[i] * R[m - i] for i in range(1, min(m, len(Uc) - 1) + 1)) % P)
    return R

def Hs(a, b, M, R, Uc):
    xa, za = beta(list(a[0]), list(a[1])); xb, zb = beta(list(b[0]), list(b[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    out = {}
    for aa in range(1, M + 1):
        tot = 0
        for k in range(aa, M + 1):
            for j in range(M + 1):
                d = (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
                i = j - k + aa - 1
                if d and 0 <= i < len(Uc):
                    tot += d * Uc[i]
        out[aa] = (-tot) % P
    return out

for d in (1, 2, 3, 4):
    dead = []
    for a, b in pairs:
        M = beta(list(a[0]), list(a[1]))[0][0]
        ok = False
        for _ in range(2):
            Uc = [1] + [random.randrange(1, P) for _ in range(d)]
            R = Rfrom(Uc, 3 * M + 3)
            if any(Hs(a, b, M, R, Uc).values()):
                ok = True; break
        if not ok:
            dead.append((a, b, b == half(a)))
    print("d =", d, "pairs", len(pairs), "all H_a = 0:", len(dead), dead[:3])
