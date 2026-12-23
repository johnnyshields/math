"""A coequal connected pair of span 7 whose cutoff-two current J_2 vanishes identically.

Paper `ph:all-J`, `ph:gradient`.  Beta profiles V = (7,5,3,1 | 4,3,1,0), V' = (7,5,3,1 | 5,2,1,0)
have equal determinants; the cutoff currents J_a = -sum_{k>=a} dA(j,k) R_{j-k+a-1} are computed
exactly over generic letters.  Asserts det V = det V', J_2 = 0, and J_3 != 0 (the lemma
`ph:all-J` is not contradicted: some J_a is nonzero), and prints the pair's half-turn status."""
import sympy as sp
M = 7
R = sp.symbols('R0:12')
L = lambda k: 0 if k < 0 else R[k]
V = ((7, 5, 3, 1), (4, 3, 1, 0)); W = ((7, 5, 3, 1), (5, 2, 1, 0))
mat = lambda p: sp.Matrix(4, 4, lambda i, j: L(p[0][i] - p[1][j]))
def adjd(p):
    A = mat(p).adjugate()
    return {(x, y): A[j, i] for i, x in enumerate(p[0]) for j, y in enumerate(p[1])}
assert sp.expand(mat(V).det() - mat(W).det()) == 0
aV, aW = adjd(V), adjd(W)
dA = lambda j, k: aV.get((j, k), 0) - aW.get((j, k), 0)
J = {a: sp.expand(-sum(dA(j, k) * L(j - k + a - 1) for k in range(a, M + 1) for j in range(M + 1)))
     for a in range(2, M)}
print({a: (v == 0) for a, v in J.items()})
assert J[2] == 0 and J[3] != 0
print('check_j2_vanishing_pair: PASS')

# cross-check against the splice form J_2 = s_{V<CELL} - s_{CELL<V} used in check_landing_c6_family
def det_of(X, Y): return sp.Matrix(len(X), len(Y), lambda i, j: L(X[i] - Y[j])).det()
def Dsplice(xi, zeta, M):
    X1 = [1 + x for x in xi]; Y1 = [1 + y for y in zeta if y != 0] + [0]
    X2 = [M + 1] + [x for x in xi if x != M]; Y2 = list(zeta)
    return sp.expand(det_of(X1, Y1) - det_of(X2, Y2))
dd = sp.expand(Dsplice(V[0], V[1], M) - Dsplice(W[0], W[1], M))
print('splice difference zero:', dd == 0, ' J_2 zero:', J[2] == 0)

# gradient-form current of ph:gradient: C_{a,D} = sum_{j-k=D} dA(j,k) ([k<a] - [j>M-a])
def Jgrad(a, which):
    A = which
    tot = 0
    for j in range(M + 1):
        for k in range(M + 1):
            c = ((1 if k < a else 0) - (1 if j > M - a else 0))
            D = j - k
            n = D + a - 1
            if c and 2 <= D + a <= M:
                tot += A(j, k) * c * L(n)
    return sp.expand(tot)
for a in range(2, M):
    print('gradient-form J_%d zero:' % a, Jgrad(a, dA) == 0)
print('splice(V) vs gradient-form J_2(V):', sp.expand(Jgrad(2, lambda j,k: aV.get((j,k),0)) - Dsplice(V[0],V[1],M)) == 0)
