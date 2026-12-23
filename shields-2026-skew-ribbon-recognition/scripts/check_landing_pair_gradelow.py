"""For coequal non-translate connected pairs: first nonzero grade mu of the adjugate difference,
the lowest x-degree of the splice differences D(V), D(V'), and of D(V)-D(V'); whether V' is the
half-turn of V.  D(W) = det(W<|CELL) - det(CELL<|W) in the plain letters rho, x_l."""
import itertools, sys
import sympy as sp

MAXCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
MAXROWS = 4
M_MAX = 40
R = [sp.Symbol('r0')] + [sp.Symbol('x%d' % i) for i in range(1, M_MAX)]

def Rl(l):
    return 0 if l < 0 else R[l]

def profiles(nrows, maxcells):
    for r in itertools.product(range(1, maxcells + 1), repeat=nrows):
        if sum(r) > maxcells:
            continue
        rng = [range(0, min(r[i], r[i + 1])) for i in range(nrows - 1)]
        for g in itertools.product(*rng):
            yield r, g

def beta(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    xi = [zeta[i] + r[i] for i in range(n + 1)]
    return xi, zeta

def det_of(X, Y):
    return sp.Matrix(len(X), len(Y), lambda i, j: Rl(X[i] - Y[j])).det()

def mindeg(p):
    p = sp.expand(p)
    if p == 0:
        return None
    return min(sum(m) for m, c in sp.Poly(p, *R[1:M_MAX]).terms())

def Dsplice(xi, zeta, M):
    X1 = [1 + x for x in xi]; Y1 = [1 + y for y in zeta if y != 0] + [0]
    X2 = [M + 1] + [x for x in xi if x != M]; Y2 = list(zeta)
    return sp.expand(det_of(X1, Y1) - det_of(X2, Y2))

def adj(xi, zeta):
    A = sp.Matrix(len(xi), len(xi), lambda i, j: Rl(xi[i] - zeta[j])).adjugate()
    return {(xi[i], zeta[j]): sp.expand(A[j, i]) for i in range(len(xi)) for j in range(len(xi))}

groups = {}
for nr in range(2, MAXROWS + 1):
    for r, g in profiles(nr, MAXCELLS):
        xi, zeta = beta(r, g)
        M = xi[0]
        if M < 3:
            continue
        d = sp.expand(det_of(xi, zeta))
        groups.setdefault((nr, M, d), []).append((r, g, xi, zeta))
tot = 0; stat = {}
for (nr, M, d), lst in sorted(groups.items(), key=lambda t: (t[0][0], t[0][1])):
    for a, b in itertools.combinations(lst, 2):
        (ra, ga, xa, za), (rb, gb, xb, zb) = a, b
        Aa, Ab = adj(xa, za), adj(xb, zb)
        keys = set(Aa) | set(Ab)
        diff = {k: sp.expand(Aa.get(k, 0) - Ab.get(k, 0)) for k in keys}
        gr = [mindeg(p) for p in diff.values() if p != 0]
        mu = min(gr)
        Da, Db = Dsplice(xa, za, M), Dsplice(xb, zb, M)
        half = (rb == ra[::-1] and gb == ga[::-1])
        la, lb, ld = mindeg(Da), mindeg(Db), mindeg(Da - Db)
        key = (half, ld == mu + 1, la == mu + 1, lb == mu + 1)
        stat[key] = stat.get(key, 0) + 1
        tot += 1
        if not half or ld != mu + 1:
            print(f"M={M} V={ra,ga} V'={rb,gb} half={half} mu={mu} lowD(V)={la} lowD(V')={lb} lowDiff={ld}")
print("pairs", tot)
for k, v in sorted(stat.items()):
    print("half, lowDiff==mu+1, lowD(V)==mu+1, lowD(V')==mu+1 :", k, v)
assert tot > 0 and all(k[1] for k in stat), "lowest degree of D(V)-D(V') is not mu+1"
