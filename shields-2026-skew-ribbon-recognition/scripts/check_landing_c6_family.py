"""Family {A,B,B*,A*}: beta numbers, adjugate-difference first grade mu, lowest-degree part of
D(V)-D(V') for each pair, printed exactly (plain letters r0, x_l)."""
import itertools, sys
sys.argv = [sys.argv[0], '1']
import sympy as sp
R = [sp.Symbol('r0')] + [sp.Symbol('x%d' % i) for i in range(1, 40)]
def Rl(l): return 0 if l < 0 else R[l]
def beta(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    return [zeta[i] + r[i] for i in range(n + 1)], zeta
def det_of(X, Y): return sp.Matrix(len(X), len(Y), lambda i, j: Rl(X[i] - Y[j])).det()
def Dsplice(xi, zeta, M):
    X1 = [1 + x for x in xi]; Y1 = [1 + y for y in zeta if y != 0] + [0]
    X2 = [M + 1] + [x for x in xi if x != M]; Y2 = list(zeta)
    return sp.expand(det_of(X1, Y1) - det_of(X2, Y2))
def low(p, d):
    p = sp.expand(p)
    P = sp.Poly(p, *R[1:40])
    return sum(c * sp.prod([R[i + 1] ** e for i, e in enumerate(m)]) for m, c in P.terms() if sum(m) == d)
def mindeg(p):
    p = sp.expand(p)
    return None if p == 0 else min(sum(m) for m, c in sp.Poly(p, *R[1:40]).terms())
fam = {'A': ((1,2,2,3),(0,0,1)), 'B': ((1,2,3,2),(0,1,0)), 'Bs': ((2,3,2,1),(0,1,0)), 'As': ((3,2,2,1),(1,0,0))}
D = {}
for k, (r, g) in fam.items():
    xi, ze = beta(r, g); print(k, 'xi', xi, 'zeta', ze, 'M', xi[0])
    D[k] = Dsplice(xi, ze, xi[0]); print('  lowdeg D', mindeg(D[k]))
    assert mindeg(D[k]) == 2
LOWDEG = {('A', 'B'): (2, 2), ('A', 'Bs'): (3, 7), ('A', 'As'): (2, 2), ('B', 'Bs'): (2, 2),
          ('B', 'As'): (3, 7), ('Bs', 'As'): (2, 2)}
for a, b in itertools.combinations(fam, 2):
    d = sp.expand(D[a] - D[b]); m = mindeg(d)
    assert (m, len(low(d, m).args)) == LOWDEG[(a, b)], (a, b, m)
    print(a, b, 'lowdeg', m, 'terms', len(low(d, m).args) if m else 0)
    print('   ', low(d, m))
