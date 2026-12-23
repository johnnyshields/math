"""Coequal non-translate connected pairs (V, V') that are NOT half-turns of each other: list them
with the half-turn, row multiset and core structure, and check the closure of each Schur class
under the half-turn.  Pure combinatorics on profiles (rows r, overlaps g), no polynomial algebra:
the class is computed from the sorted multiset of the monomial expansion of det via sympy."""
import itertools, sys
import sympy as sp

MAXCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 9
MAXROWS = 4
R = [sp.Symbol('r0')] + [sp.Symbol('x%d' % i) for i in range(1, 40)]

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

def core(xi, zeta):
    zs = set(zeta)
    xs = set(xi)
    return (tuple(sorted(x for x in xi if x not in zs)), tuple(sorted(z for z in zeta if z not in xs)))

groups = {}
for nr in range(2, MAXROWS + 1):
    for r, g in profiles(nr, MAXCELLS):
        xi, zeta = beta(r, g)
        M = xi[0]
        if M < 3:
            continue
        d = sp.expand(sp.Matrix(len(xi), len(zeta), lambda i, j: Rl(xi[i] - zeta[j])).det())
        groups.setdefault((nr, M, d), []).append((r, g, xi, zeta))

nonhalf = 0; total = 0; classes_closed = True
for (nr, M, d), lst in groups.items():
    if len(lst) < 2:
        continue
    keys = {(r, g) for r, g, _, _ in lst}
    for r, g, xi, zeta in lst:
        half = (r[::-1], g[::-1])
        if half not in keys:
            classes_closed = False
    for a, b in itertools.combinations(lst, 2):
        total += 1
        ra, ga, xa, za = a; rb, gb, xb, zb = b
        if (rb, gb) != (ra[::-1], ga[::-1]):
            nonhalf += 1
            print("M=%d rows=%d  V=%s V'=%s  half(V)=%s  cores %s | %s  rowmult equal=%s class=%s" % (
                M, nr, (ra, ga), (rb, gb), (ra[::-1], ga[::-1]), core(xa, za), core(xb, zb),
                sorted(ra) == sorted(rb), sorted(k for k in keys)))
print("pairs", total, "non-half-turn", nonhalf, "every class closed under half-turn:", classes_closed)
assert classes_closed
