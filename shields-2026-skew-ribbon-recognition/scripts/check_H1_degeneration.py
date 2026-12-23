"""One-letter degenerations R = 1 + c u^k of P = sum_j Q_j U_j over the coequal pairs, and the
R-free value Q_j|_{R_l=0, l>=1}.  Counts per rule k(pair)."""
import sys
src = open(__file__.replace("check_H1_degeneration.py", "check_H1_structure.py")).read()
exec(src[:src.index("stat = Counter()")].replace('__file__.replace("check_H1_structure.py", "check_coarse_H.py")', 'sys.argv[0].replace("check_H1_degeneration.py", "check_coarse_H.py")'))
from collections import Counter
res = Counter(); rfree = Counter(); n = len(pairs)
for a, b in pairs:
    M = beta(list(a[0]), list(a[1]))[0][0]
    N = 3 * M + 3
    R0 = [1] + [0] * (N - 1)
    Q0 = Qs(a, b, M, R0)
    rfree[any(Q0)] += 1
    Qg = Qs(a, b, M, [random.randrange(1, P) for _ in range(N)])
    j0 = next(j for j in range(M + 1) if Qg[j])
    for name, k in [("k=j0", j0), ("k=1", 1), ("k=M", M), ("k=M-j0", M - j0)]:
        ok = False
        for _ in range(2):
            c = random.randrange(2, P)
            R = [1] + [0] * (N - 1)
            if k >= 1: R[k] = c
            if Hval(Qs(a, b, M, R), R, M) != 0: ok = True
        res[name] += ok
print("pairs", n, "; R-free Q nonzero:", dict(rfree))
print("P != 0 at R=1+c u^k:", dict(res))

anyk = Counter(); best = Counter()
for a, b in pairs:
    M = beta(list(a[0]), list(a[1]))[0][0]; N = 3 * M + 3
    good = []
    for k in range(1, M + 1):
        c = random.randrange(2, P); R = [1] + [0] * (N - 1); R[k] = c
        if Hval(Qs(a, b, M, R), R, M) != 0: good.append(k)
    anyk[bool(good)] += 1
    for k in good: best[k] += 1
print("some single-letter k works:", dict(anyk), "; per-k:", dict(sorted(best.items())))
