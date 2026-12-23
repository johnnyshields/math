"""For every coequal pair and every a in 2..M-1: J^unf_a = sum_n unfW(a,n) R_{n-1} (n>=1) versus
H^unf_a = sum_n unfW(a,n) U_{n-1}.  Count (J!=0,H=0), (J=0,H!=0) at a generic point; and in the
grade: with R -> eps R, test whether the lowest eps-degree part of H_a is -R0^-2 times that of J_a."""
import sys
src = open(__file__.replace("check_unf_J_implies_H.py", "check_H1_structure.py")).read()
exec(src[:src.index("stat = Counter()")].replace('__file__.replace("check_H1_structure.py", "check_coarse_H.py")', 'sys.argv[0].replace("check_unf_J_implies_H.py", "check_coarse_H.py")'))
from collections import Counter
c = Counter(); bad = []
for a_, b_ in pairs:
    M = beta(list(a_[0]), list(a_[1]))[0][0]
    nh = (a_[0][::-1], a_[1][::-1]) != b_ and (b_[0][::-1], b_[1][::-1]) != a_
    R = [random.randrange(1, P) for _ in range(3*M+4)]
    xa, za = beta(list(a_[0]), list(a_[1])); xb, zb = beta(list(b_[0]), list(b_[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    d = lambda j, k: (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
    U = [inv(R[0])]
    for n in range(1, M + 2):
        U.append(-inv(R[0]) * sum(R[i] * U[n - i] for i in range(1, n + 1)) % P)
    for a in range(2, M):
        W = {n: sum(d(j, k) for j in range(1, M+1) for k in range(a, M) if j + a - k == n) % P for n in range(1, M+2)}
        J = sum(W[n] * R[n-1] for n in range(1, M+1)) % P
        H = sum(W[n] * U[n-1] for n in range(1, M+1)) % P
        c[(nh, bool(J), bool(H))] += 1
        if J and not H: bad.append((a_, b_, a))
print("(nonhalf, J!=0, H!=0):", sorted(c.items())); print("J!=0,H=0:", bad[:5])
