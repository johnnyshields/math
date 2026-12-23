"""H_2 = sum_D C_{2,D} U_{D+1}, C_{2,D} = sum_{j-k=D, k<2} dA(j,k), is nonzero at a generic point for
every coequal pair (M>=3); J_2 = sum_D C_{2,D} R_{D+1} likewise; compare with the column-zero H_1."""
import sys
src = open(__file__.replace("check_H2_nonzero.py", "check_H1_structure.py")).read()
exec(src[:src.index("stat = Counter()")].replace('__file__.replace("check_H1_structure.py", "check_coarse_H.py")', 'sys.argv[0].replace("check_H2_nonzero.py", "check_coarse_H.py")'))
h2z = j2z = 0
for a, b in pairs:
    M = beta(list(a[0]), list(a[1]))[0][0]
    R = [random.randrange(1, P) for _ in range(3 * M + 3)]
    xa, za = beta(list(a[0]), list(a[1])); xb, zb = beta(list(b[0]), list(b[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    d = lambda j, k: (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
    U = [inv(R[0])]
    for n in range(1, M + 3):
        U.append(-inv(R[0]) * sum(R[i] * U[n - i] for i in range(1, n + 1)) % P)
    C = {D: sum(d(j, k) for k in range(0, 2) for j in range(0, M + 1) if j - k == D) % P for D in range(-1, M + 1)}
    H2 = sum(C[D] * U[D + 1] for D in range(0, M)) % P
    J2 = sum(C[D] * R[D + 1] for D in range(0, M)) % P
    h2z += H2 == 0; j2z += J2 == 0
print("pairs", len(pairs), "H_2 = 0:", h2z, " J_2 = 0:", j2z)
assert h2z == 0 and j2z == 0
