"""Is some H_a (the all-J family with the letters R replaced by U = 1/R) nonzero modulo e for a
coequal pair of connected boards that is neither a translate nor a half-turn?

Definitions follow Lean `Endpoints/AllJ.lean` and `FirstGradeStatement.lean`:
coherent matrix entry (i,l) = R_{xi_i - zeta_l} (R_l = 0 for l < 0), adjugate entry at the flags
(xi_i, zeta_l) is adj[l][i], J_a = -sum_{k=a..M} sum_{j=0..M} dA(j,k) R_{j-k+a-1}, e = det of the
coherent matrix of V.  H_a is the same with U_n (the coefficients of 1/R) in place of R_n.
Divisibility by e is tested at random points of the hypersurface e = 0 over GF(p), solving the
top letter R_M (linear in e); J_a / H_a nonzero there means not divisible by e.
Coequal pairs are found by equality of the Schur determinant at random points (R_0 = 1) and then
confirmed at 6 further points."""
import itertools
import random
import sys

P = (1 << 61) - 1
random.seed(20260905)
MAXCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 9


def inv(a):
    return pow(a % P, P - 2, P)


def beta(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    xi = [zeta[i] + r[i] for i in range(n + 1)]
    return xi, zeta


def det(m):
    n = len(m)
    m = [row[:] for row in m]
    d = 1
    for c in range(n):
        piv = next((i for i in range(c, n) if m[i][c] % P), None)
        if piv is None:
            return 0
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            d = -d
        d = d * m[c][c] % P
        iv = inv(m[c][c])
        for i in range(c + 1, n):
            f = m[i][c] * iv % P
            if f:
                for j in range(c, n):
                    m[i][j] = (m[i][j] - f * m[c][j]) % P
    return d % P


def cmat(xi, zeta, R):
    return [[R[xi[i] - zeta[l]] if xi[i] - zeta[l] >= 0 else 0 for l in range(len(zeta))]
            for i in range(len(xi))]


def adj_entry(m, l, i):
    n = len(m)
    sub = [[m[a][b] for b in range(n) if b != l] for a in range(n) if a != i]
    return ((-1) ** (i + l)) * det(sub) % P if n > 1 else 1


def absadj(xi, zeta, m, j, k):
    if j not in xi or k not in zeta:
        return 0
    return adj_entry(m, zeta.index(k), xi.index(j))


def shapes(maxcells):
    for rows in range(1, 9):
        for r in itertools.product(range(1, maxcells + 1), repeat=rows):
            if sum(r) > maxcells:
                continue
            ranges = [range(0, min(r[j], r[j + 1])) for j in range(rows - 1)]
            for g in itertools.product(*ranges):
                yield tuple(r), tuple(g)


def schur_at(r, g, R):
    xi, zeta = beta(list(r), list(g))
    return det(cmat(xi, zeta, R))


pts = [[1] + [random.randrange(1, P) for _ in range(40)] for _ in range(8)]
groups = {}
for r, g in shapes(MAXCELLS):
    xi, _ = beta(list(r), list(g))
    key = (xi[0], tuple(schur_at(r, g, pts[t]) for t in range(2)))
    groups.setdefault(key, []).append((r, g))

pairs = []
for key, lst in groups.items():
    for a, b in itertools.combinations(lst, 2):
        if key[0] < 3:
            continue
        if all(schur_at(*a, pts[t]) == schur_at(*b, pts[t]) for t in range(2, 8)):
            pairs.append((a, b))
print("coequal pairs (distinct profiles, M>=3):", len(pairs))


def half(a):
    return (a[0][::-1], a[1][::-1])


def point_on_e0(xi, zeta, M):
    R = [random.randrange(1, P) for _ in range(M)] + [0]
    R += [random.randrange(1, P) for _ in range(2 * M + 2)]
    e0 = det(cmat(xi, zeta, R))
    R1 = R[:]
    R1[M] = 1
    e1 = det(cmat(xi, zeta, R1))
    kappa = (e1 - e0) % P
    assert kappa
    R[M] = (-e0) * inv(kappa) % P
    assert det(cmat(xi, zeta, R)) == 0
    return R


def families(a, b, M, R, use_u):
    xa, za = beta(list(a[0]), list(a[1]))
    xb, zb = beta(list(b[0]), list(b[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    if use_u:
        U = [inv(R[0])]
        for n in range(1, M + 2):
            U.append(-inv(R[0]) * sum(R[i] * U[n - i] for i in range(1, n + 1)) % P)
        L = U
    else:
        L = R
    out = {}
    for aa in range(2, M):
        tot = 0
        for k in range(aa, M + 1):
            for j in range(0, M + 1):
                d = (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
                if d:
                    idx = j - k + aa - 1
                    if idx >= 0:
                        tot += d * L[idx]
        out[aa] = (-tot) % P
    return out


bad = []
halfH = 0
nonhalf = 0
for a, b in pairs:
    M = beta(list(a[0]), list(a[1]))[0][0]
    ishalf = (b == half(a))
    if not ishalf:
        nonhalf += 1
    xa, za = beta(list(a[0]), list(a[1]))
    Jnz = Hnz = False
    for _ in range(3):
        R = point_on_e0(xa, za, M)
        Jf = families(a, b, M, R, False)
        Hf = families(a, b, M, R, True)
        Jnz |= any(Jf.values())
        Hnz |= any(Hf.values())
    if not ishalf and (not Jnz or not Hnz):
        bad.append((a, b, Jnz, Hnz))
    if not ishalf:
        print("non-half", a, b, "J nonzero a:", [x for x, y in Jf.items() if y],
              "H nonzero a:", [x for x, y in Hf.items() if y])
    else:
        halfH += Hnz
print("half-turn pairs with some H_a nonzero on e=0:", halfH)
print("pairs that are a half-turn:", len(pairs) - nonhalf, " not a half-turn:", nonhalf)
print("non-half pairs with J or H vanishing on e=0 for all a, 3 points:", len(bad))
for x in bad[:10]:
    print(x)
