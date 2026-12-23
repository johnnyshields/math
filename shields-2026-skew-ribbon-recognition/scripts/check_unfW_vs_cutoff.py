"""Lean windows: j in 1..M, k in 0..M-1.  cutoffWeight(a,n) = sum_{j+a-k=n} dA(j,k)([k<a]-[M<j+a]),
unfW(a,n) = sum_{a<=k, j+a-k=n} dA(j,k).  Compare cutoffWeight with -unfW and -2 unfW per pair,
and test the sums H^cut_a, H^unf_a = sum_n w(a,n) U_{n-1} for nonvanishing."""
import sys
src = open(__file__.replace("check_unfW_vs_cutoff.py", "check_H1_structure.py")).read()
exec(src[:src.index("stat = Counter()")].replace('__file__.replace("check_H1_structure.py", "check_coarse_H.py")', 'sys.argv[0].replace("check_unfW_vs_cutoff.py", "check_coarse_H.py")'))
from collections import Counter
rel = Counter(); hz = Counter()
for a_, b_ in pairs:
    M = beta(list(a_[0]), list(a_[1]))[0][0]
    R = [random.randrange(1, P) for _ in range(3 * M + 3)]
    xa, za = beta(list(a_[0]), list(a_[1])); xb, zb = beta(list(b_[0]), list(b_[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    d = lambda j, k: (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
    U = [inv(R[0])]
    for n in range(1, M + 3):
        U.append(-inv(R[0]) * sum(R[i] * U[n - i] for i in range(1, n + 1)) % P)
    for a in range(1, M + 1):
        cut = {}; unf = {}
        for n in range(0, M + 3):
            cut[n] = sum(d(j, k) * ((k < a) - (M < j + a)) for j in range(1, M + 1) for k in range(M) if j + a - k == n) % P
            unf[n] = sum(d(j, k) for j in range(1, M + 1) for k in range(M) if a <= k and j + a - k == n) % P
        r = "cut=-2unf" if all(cut[n] == -2 * unf[n] % P for n in cut) else "cut=-unf" if all(cut[n] == -unf[n] % P for n in cut) else "other"
        rel[(a == 2, r)] += 1
        Hc = sum(cut[n] * U[n - 1] for n in range(1, M + 1)) % P
        Hu = sum(unf[n] * U[n - 1] for n in range(1, M + 1)) % P
        hz[(a == 2, "cutH!=0" if Hc else "cutH=0", "unfH!=0" if Hu else "unfH=0")] += 1
print(sorted(rel.items())); print(sorted(hz.items()))
for a_, b_ in pairs:
    M = beta(list(a_[0]), list(a_[1]))[0][0]
    R = [random.randrange(1, P) for _ in range(3 * M + 3)]
    xa, za = beta(list(a_[0]), list(a_[1])); xb, zb = beta(list(b_[0]), list(b_[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    d = lambda j, k: (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
    a = 2
    bad = []
    for n in range(0, M + 3):
        cut = sum(d(j, k) * ((k < a) - (M < j + a)) for j in range(1, M + 1) for k in range(M) if j + a - k == n) % P
        unf = sum(d(j, k) for j in range(1, M + 1) for k in range(M) if a <= k and j + a - k == n) % P
        if cut != -2 * unf % P: bad.append(n)
    if bad: print("a=2 mismatch", a_, b_, "M", M, "n", bad, "half?", (a_[0][::-1], a_[1][::-1]) == b_)
