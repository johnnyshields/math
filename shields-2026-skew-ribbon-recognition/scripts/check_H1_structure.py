"""Structure of H_1 = sum_j Q_j U_j, Q_j = dA(j,0) (column-zero adjugate difference).
For each coequal pair: which letters R_l does Q_j depend on (variation test), j0 = least j with
Q_j != 0, and does H_1 depend on R_l with l = j0 .. (leading-term test).  Mutation b:=a gives Q=0."""
import sys
src = open(__file__.replace("check_H1_structure.py", "check_coarse_H.py")).read()
exec(src.split("bad = []")[0])
from collections import Counter

def Qs(a, b, M, R):
    xa, za = beta(list(a[0]), list(a[1])); xb, zb = beta(list(b[0]), list(b[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    return [(absadj(xa, za, ma, j, 0) - absadj(xb, zb, mb, j, 0)) % P for j in range(M + 1)]

def Hval(Q, R, M):
    U = [inv(R[0])]
    for n in range(1, M + 1):
        U.append(-inv(R[0]) * sum(R[i] * U[n - i] for i in range(1, n + 1)) % P)
    return sum(Q[j] * U[j] for j in range(M + 1)) % P

stat = Counter(); dep = Counter(); n0 = 0
for a, b in pairs:
    M = beta(list(a[0]), list(a[1]))[0][0]
    R = [random.randrange(1, P) for _ in range(3 * M + 2)]
    Q = Qs(a, b, M, R)
    assert all(x == 0 for x in Qs(a, a, M, R)), "mutation"
    assert Hval(Qs(a, a, M, R), R, M) == 0
    nz = [j for j in range(M + 1) if Q[j]]
    assert nz, (a, b)
    j0 = nz[0]
    stat[(M, j0)] += 1
    # dependence of Q_j on R_l
    for j in nz:
        for l in range(0, M + 1):
            R2 = R[:]; R2[l] = (R2[l] + 1 + random.randrange(P - 1)) % P
            if Qs(a, b, M, R2)[j] != Q[j]:
                dep[(j - j0, l - j0)] = dep.get((j - j0, l - j0), 0) + 1
    # does H1 depend on R_{M-?}: report weight check: scale R_l -> t^l R_l scales H by t^M
    t = random.randrange(2, P)
    Rt = [R[l] * pow(t, l, P) % P for l in range(len(R))]
    Qt = Qs(a, b, M, Rt)
    Ws = {next(w for w in range(0, 60) if Qt[j] == Q[j] * pow(t, w, P) % P) + j for j in nz}
    assert len(Ws) == 1, (a, b, Ws)   # Q_j U_j all homogeneous of one weight W >= M
    assert Ws.pop() >= M
print("pairs", len(pairs), "all have some Q_j != 0; mutation Q=0 ok")
print("(M,j0) counts", sorted(stat.items()))
print("Q_(j0+d) depends on R_(j0+e): (d,e)->count", sorted(dep.items()))

# max letter index each Q_j depends on, relative to M
mx = Counter(); wt = Counter()
for a, b in pairs:
    M = beta(list(a[0]), list(a[1]))[0][0]
    R = [random.randrange(1, P) for _ in range(3 * M + 2)]
    Q = Qs(a, b, M, R)
    j0 = next(j for j in range(M + 1) if Q[j])
    for j in range(M + 1):
        if not Q[j]: continue
        top = -1
        for l in range(0, len(R)):
            R2 = R[:]; R2[l] = (R2[l] + 1) % P
            if Qs(a, b, M, R2)[j] != Q[j]: top = l
        mx[(M - top, j - j0 if False else 0)] += 1
        # weight: Q_j(t^l R_l) = t^w Q_j ?
        t = random.randrange(2, P); Rt = [R[l] * pow(t, l, P) % P for l in range(len(R))]
        qt = Qs(a, b, M, Rt)[j]
        w = next((w for w in range(-3 * M, 3 * M) if qt == Q[j] * pow(t, w % (P - 1), P) % P), None)
        wt[(j, w)] += 1
print("M - top letter of Q_j:", sorted((k[0], v) for k, v in mx.items()))
print("weight of Q_j by j:", sorted(wt.items()))

# universal specializations: R = 1 + r1 u only; R = 1/(1-cu) (U = 1 - c u); R = (1+cu)
for name, mk in [("R=1+c u", lambda c, n: [1, c] + [0] * n),
                 ("R=1/(1-c u)", lambda c, n: [pow(c, i, P) for i in range(n + 2)]),
                 ("R=(1+cu)^-1", lambda c, n: [pow(-c, i, P) for i in range(n + 2)])]:
    bad = 0
    for a, b in pairs:
        M = beta(list(a[0]), list(a[1]))[0][0]
        c = random.randrange(2, P)
        R = mk(c, 3 * M)
        R = R + [0] * (3 * M + 3 - len(R)) if name == "R=1+c u" else R + [pow(c, i, P) if name[2] == "1" else pow(-c, i, P) for i in range(len(R), 3 * M + 3)]
        if Hval(Qs(a, b, M, R), R, M) == 0: bad += 1
    print(name, "pairs with P=0:", bad, "of", len(pairs))
