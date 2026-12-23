"""Graded test.  R_0 fixed, R_l -> eps r_l (l>=1).  mu = least eps-degree of any ΔA(j,k).  For each a in 2..M-1
compute the eps-polynomials J_a, H_a (interpolated exactly); report, per pair, whether some a has
[eps^{mu+1}] J_a != 0 and whether then [eps^{mu+1}] H_a = -R0^-2 [eps^{mu+1}] J_a (the paper's leading identity)."""
import sys
src = open(__file__.replace("check_unf_grade.py", "check_H1_structure.py")).read()
exec(src[:src.index("stat = Counter()")].replace('__file__.replace("check_H1_structure.py", "check_coarse_H.py")', 'sys.argv[0].replace("check_unf_grade.py", "check_coarse_H.py")'))
from collections import Counter
def interp(xs, ys):  # coefficients of the poly through (xs,ys) mod P
    n = len(xs); co = [0]*n
    for i in range(n):
        num = [1]; den = 1
        for j in range(n):
            if j == i: continue
            num = [( (num[k-1] if k else 0) - xs[j]*(num[k] if k < len(num) else 0)) % P for k in range(len(num)+1)]
            den = den * (xs[i]-xs[j]) % P
        f = ys[i]*inv(den) % P
        for k in range(n): co[k] = (co[k] + f*num[k]) % P
    return co
c = Counter()
for a_, b_ in pairs:
    M = beta(list(a_[0]), list(a_[1]))[0][0]
    nh = (a_[0][::-1], a_[1][::-1]) != b_ and (b_[0][::-1], b_[1][::-1]) != a_
    if not nh and random.random() > 0.05: continue
    r = [random.randrange(1, P) for _ in range(3*M+4)]; R0 = random.randrange(1, P)
    xa, za = beta(list(a_[0]), list(a_[1])); xb, zb = beta(list(b_[0]), list(b_[1]))
    NP = 3*M + 6
    xs = list(range(1, NP+1))
    data = {a: ([], []) for a in range(2, M)}; dd = {}
    Dpts = []
    for e in xs:
        R = [R0] + [e*r[l] % P for l in range(1, len(r))]
        ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
        d = lambda j, k: (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
        U = [inv(R0)]
        for n in range(1, M + 2):
            U.append(-inv(R0) * sum(R[i] * U[n - i] for i in range(1, n + 1)) % P)
        for a in range(2, M):
            W = {n: sum(d(j, k) for j in range(1, M+1) for k in range(a, M) if j + a - k == n) % P for n in range(1, M+1)}
            data[a][0].append(sum(W[n] * R[n-1] for n in range(1, M+1)) % P)
            data[a][1].append(sum(W[n] * U[n-1] for n in range(1, M+1)) % P)
        Dpts.append([d(j, k) for j in range(1, M+1) for k in range(M)])
    # ord_eps of W_n(a) for every (a,n)
    ords = {}
    for a in range(2, M):
        for n in range(1, M+1):
            ys = []
            for t, e in enumerate(xs):
                R = [R0] + [e*r[l] % P for l in range(1, len(r))]
                ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
                dd = lambda j, k: (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
                ys.append(sum(dd(j, k) for j in range(1, M+1) for k in range(a, M) if j + a - k == n) % P)
            co = interp(xs, ys)
            ords[(a, n)] = next((g for g, v in enumerate(co) if v), None)
    good = [a for a in range(2, M) if ords[(a,1)] is not None and all(ords[(a,n)] is None or ords[(a,1)] <= ords[(a,n)] for n in range(2, M+1))]
    c[(nh, "K_a!=0 with ord W_1 <= ord W_n all n (leading H = -K/R0 nonzero):", bool(good))] += 1
    if not good: print("NO a:", a_, b_, {a: [ords[(a,n)] for n in range(1,M+1)] for a in range(2,M)})
    continue
    mu = min(next((g for g, v in enumerate(interp(xs, [Dp[i] for Dp in Dpts])) if v), 99) for i in range(len(Dpts[0])))
    ok = False; ident = True; anyJ = False
    for a in range(2, M):
        Jc = interp(xs, data[a][0]); Hc = interp(xs, data[a][1])
        if Jc[mu+1]:
            ok = True
            if Hc[mu+1] != (-inv(R0*R0) * Jc[mu+1]) % P: ident = False
    c[(nh, mu, ok, ident)] += 1
print("(nonhalf, mu, some a has J^[mu+1]!=0, leading identity holds):", sorted(c.items()))
