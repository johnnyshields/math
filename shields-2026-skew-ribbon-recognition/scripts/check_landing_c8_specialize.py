"""Search a uniform specialization of the letters (rho, x_1, x_2, ...) at which the pair splice
difference D(V) - D(V') of a coequal non-half-turn pair is nonzero (plain Fractions)."""
import itertools, sys, random
from fractions import Fraction

MAXCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 10
P = (1 << 61) - 1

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

def det(m):
    n = len(m); m = [row[:] for row in m]; d = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c] != 0), None)
        if p is None: return Fraction(0)
        if p != c: m[c], m[p] = m[p], m[c]; d = -d
        d *= m[c][c]
        for i in range(c + 1, n):
            f = m[i][c] / m[c][c]
            for j in range(c, n): m[i][j] -= f * m[c][j]
    return d

def mk(R):
    return lambda l: Fraction(0) if l < 0 else R(l)

def spliceDiff(xi, zeta, R):
    n = len(xi); M = xi[0]
    A = [[R(xi[i] - zeta[l]) for l in range(n)] for i in range(n)]
    B = [row[:] for row in A]
    for i in range(n): B[i][n - 1] = R(xi[i] + 1)
    C = [row[:] for row in A]
    for l in range(n): C[0][l] = R(M + 1 - zeta[l])
    return det(B) - det(C)

rnd = random.Random(1)
rv = [Fraction(rnd.randint(2, 50)) for _ in range(60)]
rv2 = [Fraction(rnd.randint(2, 50)) for _ in range(60)]
spec = {
 'random': lambda l: rv[l],
 'rho1_x1_only': lambda l: Fraction(1) if l <= 1 else Fraction(0),
 'rho1_x12': lambda l: Fraction(1) if l <= 2 else Fraction(0),
 'rho1_x123': lambda l: Fraction(1) if l <= 3 else Fraction(0),
 'all_one': lambda l: Fraction(1),
 'exp': lambda l: Fraction(1, __import__('math').factorial(l)),
 'binom4': lambda l: Fraction(__import__('math').comb(4, l)),
 'binom6': lambda l: Fraction(__import__('math').comb(6, l)),
 'pow2': lambda l: Fraction(2) ** l,
 'cat': lambda l: Fraction(__import__('math').comb(2*l, l), l + 1),
}
groups = {}
for nr in range(2, 7):
    for r, g in profiles(nr, MAXCELLS):
        xi, zeta = beta(r, g)
        if xi[0] < 3: continue
        key = (nr, xi[0], det([[mk(lambda l: rv[l])(xi[i]-zeta[j]) for j in range(nr)] for i in range(nr)]),
               det([[mk(lambda l: rv2[l])(xi[i]-zeta[j]) for j in range(nr)] for i in range(nr)]))
        groups.setdefault(key, []).append((r, g, xi, zeta))
pairs = []
for key, lst in groups.items():
    for a, b in itertools.combinations(lst, 2):
        if (b[0], b[1]) != (a[0][::-1], a[1][::-1]) and a[2:] != b[2:]:
            pairs.append((a, b))
print("non-half-turn coequal pairs", len(pairs))
zeros = {}
for name, f in spec.items():
    R = mk(f); bad = 0
    for a, b in pairs:
        if spliceDiff(a[2], a[3], R) == spliceDiff(b[2], b[3], R): bad += 1
    zeros[name] = bad
    print(name, "zero on", bad, "of", len(pairs))
assert pairs and any(z == 0 for z in zeros.values()), "no uniform specialization separates every pair"
for a, b in pairs[:12]: print(a[:2], b[:2])
