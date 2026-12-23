"""Gradient-form currents (C_{a,D} = sum_{j-k=D} dA(j,k)([k<a]-[j>M-a])).  Which cutoffs a (2 <= a < M) carry both J_a and H_a nonzero, over all ordered coequal pairs.

Paper `ph:all-J`, `ph:gradient`.  J_a = sum C_{a,D} R_{D+a-1}, H_a = sum C_{a,D} U_{D+a-1},
U = 1/R as a power series, C_{a,D} = -sum_{j-k=D, k>=a} dA(j,k).  Nonvanishing is tested at random
rational points (a nonzero value proves the polynomial nonzero; zero at all trial points is
reported as zero).  Reports, per M, how many pairs have a common good cutoff, and whether J_2 and
H_2 are both nonzero."""
import itertools, random, sys
from fractions import Fraction
import sympy as sp
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5
random.seed(1)

def profiles(M):
    out = []
    for xm in range(1 << (M - 1)):
        X = [M] + [k for k in range(M - 1, 0, -1) if xm >> (k - 1) & 1]
        for ym in range(1 << (M - 1)):
            Y = [k for k in range(M - 1, 0, -1) if ym >> (k - 1) & 1] + [0]
            if len(X) != len(Y): continue
            n = len(X)
            if all(Y[i] < X[i] for i in range(n)) and all(Y[i] <= X[i + 1] for i in range(n - 1)):
                out.append((tuple(X), tuple(Y)))
    return out

def trial(M, prof, groupsig):
    Rv = [sp.Rational(random.randint(1, 9)) for _ in range(M + 1)]
    Rv = [sp.Rational(random.randint(1, 5)) for _ in range(M + 1)]
    return Rv

def mat(p, Rv):
    X, Y = p
    L = lambda k: 0 if k < 0 else Rv[k]
    return sp.Matrix(len(X), len(X), lambda i, j: L(X[i] - Y[j]))

def Useries(Rv, M):
    U = [1 / Rv[0]]
    for n in range(1, M + 1):
        U.append(-sum(Rv[m] * U[n - m] for m in range(1, n + 1)) / Rv[0])
    return U

def adj(p, Rv):
    X, Y = p
    A = mat(p, Rv).adjugate()
    return {(x, y): A[j, i] for i, x in enumerate(X) for j, y in enumerate(Y)}

TRIALS = 4
for M in range(3, MMAX + 1):
    P = profiles(M)
    pts = [[sp.Rational(random.randint(1, 7)) for _ in range(M + 1)] for _ in range(TRIALS)]
    # group by determinant value over several points
    dets = {p: tuple(mat(p, Rv).det() for Rv in pts) for p in P}
    groups = {}
    for p in P: groups.setdefault(dets[p], []).append(p)
    ads = {p: [adj(p, Rv) for Rv in pts] for p in P}
    Us = [Useries(Rv, M) for Rv in pts]
    tot = both = j2h2 = firstA = 0
    firstdist = {}
    for grp in groups.values():
        for V, W in itertools.permutations(grp, 2):
            tot += 1
            good = []; Jn = {}; Hn = {}
            for a in range(2, M):
                Jnz = Hnz = False
                for ti, Rv in enumerate(pts):
                    L = lambda k: 0 if k < 0 else Rv[k]
                    dA = lambda j, k: ads[V][ti].get((j, k), 0) - ads[W][ti].get((j, k), 0)
                    Ja = Ha = 0
                    for k in range(M + 1):
                        for j in range(M + 1):
                            d = dA(j, k)
                            c = (1 if k < a else 0) - (1 if j > M - a else 0)
                            n = j - k + a - 1
                            if d == 0 or c == 0 or not (2 <= j - k + a <= M): continue
                            Ja += d * c * L(n)
                            Ha += d * c * Us[ti][n]
                    Jnz |= Ja != 0; Hnz |= Ha != 0
                Jn[a] = Jnz; Hn[a] = Hnz
            fJ = next((a for a in range(2, M) if Jn[a]), None)
            assert fJ is not None
            firstdist[fJ] = firstdist.get(fJ, 0) + 1
            if not (Jn[2] and Hn[2]): print('J2/H2 vanishes', V, W, 'J', Jn, 'H', Hn)
            if any(Jn[a] and Hn[a] for a in range(2, M)): both += 1
            if Jn[2] and Hn[2]: j2h2 += 1
            if any(Jn[a] != Hn[a] for a in range(2, M)):
                firstA += 1
    print(f'M={M}: pairs {tot}, common good cutoff {both}, J2&H2 both nonzero {j2h2}, '
          f'pairs with J_a/H_a vanishing mismatch {firstA}, first nonzero J_a distribution {firstdist}')
