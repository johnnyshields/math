"""Is J^unf_a = sum_{n>=1} unfW(a,n) R_{n-1} equal to s_{V<CELL}-s_{V'<CELL} (last column zeta_n replaced
by R_{xi_i+1}) for the coequal pairs?  Non-half pairs flagged."""
import sys
src = open(__file__.replace("check_unf_splice.py", "check_H1_structure.py")).read()
exec(src[:src.index("stat = Counter()")].replace('__file__.replace("check_H1_structure.py", "check_coarse_H.py")', 'sys.argv[0].replace("check_unf_splice.py", "check_coarse_H.py")'))
def spl(x, z, R):
    m = cmat(x, z, R); n = len(x)
    for i in range(n): m[i][n-1] = R[x[i]+1]
    return det(m)
from collections import Counter
c = Counter()
for a_, b_ in pairs:
    M = beta(list(a_[0]), list(a_[1]))[0][0]
    nh = (a_[0][::-1], a_[1][::-1]) != b_ and (b_[0][::-1], b_[1][::-1]) != a_
    R = [random.randrange(1, P) for _ in range(3*M+4)]
    xa, za = beta(list(a_[0]), list(a_[1])); xb, zb = beta(list(b_[0]), list(b_[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    d = lambda j, k: (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
    S = (spl(xa, za, R) - spl(xb, zb, R)) % P
    for a in (1, 2, 3):
        J = sum(d(j, k) * R[j + a - k - 1] for j in range(1, M+1) for k in range(a, M) if j + a - k >= 1) % P
        c[(nh, a, "J=S" if J == S else "J=-S" if J == -S % P else "J=0" if J == 0 else "other")] += 1
print(sorted(c.items()))
for a_, b_ in pairs:
    M = beta(list(a_[0]), list(a_[1]))[0][0]
    nh = (a_[0][::-1], a_[1][::-1]) != b_ and (b_[0][::-1], b_[1][::-1]) != a_
    if not nh: continue
    R = [random.randrange(1, P) for _ in range(3*M+4)]
    xa, za = beta(list(a_[0]), list(a_[1])); xb, zb = beta(list(b_[0]), list(b_[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    d = lambda j, k: (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
    Js = [sum(d(j, k) * R[j + a - k - 1] for j in range(1, M+1) for k in range(a, M) if j + a - k >= 1) % P != 0 for a in range(1, M+1)]
    print(M, a_, b_, "J^unf_a!=0 for a=1..M:", [int(x) for x in Js])
