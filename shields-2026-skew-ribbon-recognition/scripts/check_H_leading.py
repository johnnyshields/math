"""Leading monomials of H_a for coequal pairs (exact, sympy over QQ, R_0 = 1).

H_a = -sum_{k>=a} sum_j dA(j,k) U_{j-k+a-1}, dA = A_V - A_V' adjugate entries of the coherent matrix
(R_{xi-zeta}) in the free letters R_1..R_M, U = 1/R as a series.  For each coequal pair and each a in
[2, M-1] the polynomial H_a in R_1..R_M is expanded; reports whether H_a != 0 as a polynomial and the
lex-leading monomial (R_M > ... > R_1) and its coefficient for the first nonzero a.
usage: check_H_leading.py [MAXCELLS]; default 7"""
import itertools, random, sys
import sympy as sp

MAXC = int(sys.argv[1]) if len(sys.argv) > 1 else 7
random.seed(7)

def beta(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    xi = [zeta[i] + r[i] for i in range(n + 1)]
    return xi, zeta

def shapes(maxcells):
    for rows in range(1, 9):
        for r in itertools.product(range(1, maxcells + 1), repeat=rows):
            if sum(r) > maxcells:
                continue
            ranges = [range(0, min(r[j], r[j + 1])) for j in range(rows - 1)]
            for g in itertools.product(*ranges):
                yield tuple(r), tuple(g)

def numdet(xi, zeta, R):
    n = len(xi)
    m = sp.Matrix(n, n, lambda i, l: R[xi[i] - zeta[l]] if xi[i] - zeta[l] >= 0 else 0)
    return m.det()

P = (1 << 61) - 1
def schur_num(r, g, Rv):
    xi, zeta = beta(list(r), list(g))
    n = len(xi)
    m = [[(Rv[xi[i] - zeta[l]] if xi[i] - zeta[l] >= 0 else 0) for l in range(n)] for i in range(n)]
    # det mod P
    d = 1
    m = [row[:] for row in m]
    for c in range(n):
        piv = next((i for i in range(c, n) if m[i][c] % P), None)
        if piv is None:
            return 0
        if piv != c:
            m[c], m[piv] = m[piv], m[c]; d = -d
        d = d * m[c][c] % P
        iv = pow(m[c][c], P - 2, P)
        for i in range(c + 1, n):
            f = m[i][c] * iv % P
            for j in range(c, n):
                m[i][j] = (m[i][j] - f * m[c][j]) % P
    return d % P

pts = [[1] + [random.randrange(1, P) for _ in range(40)] for _ in range(6)]
groups = {}
for r, g in shapes(MAXC):
    xi, _ = beta(list(r), list(g))
    if xi[0] < 3:
        continue
    key = (xi[0], tuple(schur_num(r, g, pts[t]) for t in range(2)))
    groups.setdefault(key, []).append((r, g))
pairs = []
for key, lst in groups.items():
    for a, b in itertools.combinations(lst, 2):
        if all(schur_num(*a, pts[t]) == schur_num(*b, pts[t]) for t in range(2, 6)):
            pairs.append((a, b))
print("pairs", len(pairs))

def half(a):
    return (a[0][::-1], a[1][::-1])

res = []
for a, b in pairs:
    xa, za = beta(list(a[0]), list(a[1])); xb, zb = beta(list(b[0]), list(b[1]))
    M = xa[0]
    Rs = sp.symbols("R1:%d" % (M + 1))
    R = [sp.Integer(1)] + list(Rs)
    def mat(xi, zeta):
        return sp.Matrix(len(xi), len(xi), lambda i, l: R[xi[i] - zeta[l]] if xi[i] - zeta[l] >= 0 else 0)
    ma, mb = mat(xa, za), mat(xb, zb)
    ada, adb = ma.adjugate(), mb.adjugate()
    def A(xi, zeta, ad, j, k):
        if j in xi and k in zeta:
            return ad[zeta.index(k), xi.index(j)]
        return 0
    U = [sp.Integer(1)]
    for n in range(1, M + 1):
        U.append(sp.expand(-sum(R[i] * U[n - i] for i in range(1, n + 1))))
    out = {}
    for aa in range(1, M + 1):
        tot = 0
        for k in range(aa, M + 1):
            for j in range(0, M + 1):
                d = sp.expand(A(xa, za, ada, j, k) - A(xb, zb, adb, j, k))
                idx = j - k + aa - 1
                if d != 0 and idx >= 0:
                    tot += d * U[idx]
        out[aa] = sp.expand(-tot)
    nz = [aa for aa, v in out.items() if v != 0]
    lead = None
    if nz:
        aa = nz[0]
        pl = sp.Poly(out[aa], *reversed(Rs))
        mon = max(pl.monoms())
        lead = (aa, mon, pl.coeff_monomial(mon))
    stats = None
    if nz:
        aa = nz[0]
        pl = sp.Poly(out[aa], *Rs)
        dmin = min(sum(m) for m in pl.monoms()); dmax = max(sum(m) for m in pl.monoms())
        lowp = {m: c for m, c in pl.terms() if sum(m) == dmin}
        hip = {m: c for m, c in pl.terms() if sum(m) == dmax}
        stats = (aa, dmin, len(lowp), sorted(set(lowp.values())), dmax, len(hip), sorted(set(hip.values())))
    res.append((a, b, b == half(a), nz, lead, stats))
    print(a, b, "half" if b == half(a) else "NONHALF", "nonzero a:", nz, "lead:", lead, "stats(a,mindeg,#low,lowcoeffs,maxdeg,#top,topcoeffs):", stats)
bad = [x for x in res if not x[3]]
print("pairs with all H_a = 0 as polynomials:", len(bad))
assert len(pairs) > 0 and not bad, ("a coequal pair has H_a = 0 for every a", bad[:2])

print("pairs whose max-degree part has more than one monomial:", sum(1 for x in res if x[5] and x[5][5] != 1))
print("min degrees seen:", sorted(set(x[5][1] for x in res if x[5])))
print("top coefficients seen:", sorted(set(c for x in res if x[5] for c in x[5][6])))
print("distinct lex-leading exponent patterns (R_M..R_1):", len(set(x[4][1] for x in res if x[4])))
