"""Check J_2^{[lambda]} != 0 for coequal non-translate connected pairs, and its relation to the
cell splices s_{V<|CELL} - s_{CELL<|V} (ph:gradient).  Plain sympy, small pairs."""
import itertools, sys
import sympy as sp

MAXCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
MAXROWS = 4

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

M_MAX = 40
R = [sp.Symbol('r0')] + [sp.Symbol('x%d' % i) for i in range(1, M_MAX)]
rho = R[0]

def Rl(l):
    return 0 if l < 0 else R[l]

def det_of(X, Y):
    return sp.Matrix(len(X), len(Y), lambda i, j: Rl(X[i] - Y[j])).det()

def xdeg(p):
    p = sp.Poly(sp.expand(p), *R[1:])
    return p

def run():
    groups = {}
    for nr in range(2, MAXROWS + 1):
        for r, g in profiles(nr, MAXCELLS):
            xi, zeta = beta(r, g)
            M = xi[0]
            if M < 3:
                continue
            groups.setdefault((nr, M), []).append((r, g, xi, zeta))
    tested = 0
    for (nr, M), lst in sorted(groups.items()):
        dets = {}
        for r, g, xi, zeta in lst:
            d = sp.expand(det_of(xi, zeta))
            dets.setdefault(d, []).append((r, g, xi, zeta))
        for d, same in dets.items():
            if len(same) < 2:
                continue
            for a, b in itertools.combinations(same, 2):
                check_pair(a, b, M)
                tested += 1
    print("pairs tested", tested)

def adj_entries(xi, zeta):
    n = len(xi)
    A = sp.Matrix(n, n, lambda i, j: Rl(xi[i] - zeta[j]))
    adj = A.adjugate()
    out = {}
    for i, j in itertools.product(range(n), range(n)):
        out[(xi[i], zeta[j])] = sp.expand(adj[j, i])  # (row flag, col flag)
    return out

def grade_part(p, gr):
    p = sp.expand(p)
    if p == 0:
        return 0
    P = sp.Poly(p, *R[1:M_MAX])
    res = 0
    for mon, c in P.terms():
        if sum(mon) == gr:
            res += c * sp.prod([R[i + 1] ** e for i, e in enumerate(mon)])
    return res

def mingrade(p):
    p = sp.expand(p)
    if p == 0:
        return None
    P = sp.Poly(p, *R[1:M_MAX])
    return min(sum(m) for m, c in P.terms())

def check_pair(a, b, M):
    ra, ga, xia, za = a
    rb, gb, xib, zb = b
    Aa = adj_entries(xia, za)
    Ab = adj_entries(xib, zb)
    keys = [(j, k) for j in range(1, M + 1) for k in range(0, M)]
    diff = {key: sp.expand(Aa.get(key, 0) - Ab.get(key, 0)) for key in keys}
    grades = [mingrade(p) for p in diff.values() if p != 0]
    if not grades:
        print("literal adjugates equal", a[:2], b[:2]); return
    mu = min(grades)
    dg = {key: grade_part(p, mu) for key, p in diff.items()}
    # C_{2,D}
    J2 = 0
    for D in range(0, M):
        C = 0
        for (j, k), p in dg.items():
            if j - k == D:
                C += p * ((1 if k < 2 else 0) - (1 if j > M - 2 else 0))
        J2 += C * Rl(D + 1)
    J2 = sp.expand(J2)
    # splices for V and V'
    def splice_diff(xi, zeta):
        X = list(xi); Y = list(zeta)
        # V <| CELL : X = 1 + X_V ; Y = (1 + (Y_V\{0})) U {0}
        X1 = [1 + x for x in X]; Y1 = [1 + y for y in Y if y != 0] + [0]
        # CELL <| V : X = (M+1) U (X_V \ {M}); Y = Y_V
        X2 = [M + 1] + [x for x in X if x != M]; Y2 = list(Y)
        return sp.expand(det_of(X1, Y1) - det_of(X2, Y2))
    SV = splice_diff(xia, za); SVp = splice_diff(xib, zb)
    # full J2 (all grades)
    Jfull = 0
    for D in range(0, M):
        C = 0
        for (j, k), p in diff.items():
            if j - k == D:
                C += p * ((1 if k < 2 else 0) - (1 if j > M - 2 else 0))
        Jfull += C * Rl(D + 1)
    Jfull = sp.expand(Jfull)
    nz = J2 != 0
    eqdiff = sp.expand(Jfull - (SV - SVp)) == 0
    eqneg = sp.expand(Jfull + (SV - SVp)) == 0
    print(f"M={M} V={ra,ga} V'={rb,gb} mu={mu} J2[mu+1]!=0:{nz} Jfull==dSplice:{eqdiff} (neg {eqneg}) "
          f"J2ofV-only? {sp.expand(Jfull - SV)==0}")
    assert nz, "J2 graded part vanishes"

run()
