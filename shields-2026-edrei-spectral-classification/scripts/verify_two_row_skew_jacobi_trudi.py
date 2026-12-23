r"""Independent corroboration of the two-row skew Jacobi--Trudi identity now proved in Lean.

`EdreiClass/LGVTableau.lean` proves

    jacobiTrudiDet (fun m => completeHom b m beta) lam mu 2 = skewSchur lam mu b beta

for every skew shape inside two rows -- the `m = 2` case of `lem:app-skew-hook`'s
\eqref{eq:app-skew-Schur}, with `NonCrossingIsSkewSchur` discharged rather than assumed.

This script checks the same identity from the two definitions directly, with no path model
in between, so it is a genuinely independent check of the orientation and index conventions
(where an off-by-one in `lam_u - mu_v - u + v` would be invisible to the proof assistant
because it would simply prove a different, self-consistent statement):

  LEFT   det [ h_{lam_u - mu_v - u + v} ]_{u,v=0}^{1},  h_r = complete homogeneous in b vars
  RIGHT  sum over semistandard Young tableaux of the skew shape lam/mu with entries in
         {0,...,b-1}, of the product of their entries' variables

Both sides are expanded as exact polynomials in commuting variables and compared coefficient
by coefficient.  Enumerating the tableaux is brute force over the skew cells with the
row-weak / column-strict conditions imposed directly from the definition.
"""
import itertools
from collections import defaultdict

MAXVARS = 3


def h_poly(b, r):
    """Complete homogeneous h_r in b variables, as monomial-exponent-tuple -> coefficient."""
    out = defaultdict(int)
    if r < 0:
        return out
    for combo in itertools.combinations_with_replacement(range(b), r):
        exp = [0] * b
        for c in combo:
            exp[c] += 1
        out[tuple(exp)] += 1
    return out


def poly_mul(p, q, b):
    out = defaultdict(int)
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            key = tuple(m1[i] + m2[i] for i in range(b))
            out[key] += c1 * c2
    return out


def poly_sub(p, q):
    out = defaultdict(int, p)
    for m, c in q.items():
        out[m] -= c
    return {m: c for m, c in out.items() if c != 0}


def jacobi_trudi_2x2(lam, mu, b):
    """det [ h_{lam_u - mu_v - u + v} ] for u,v in {0,1}, the m = 2 Jacobi-Trudi matrix."""
    def ent(u, v):
        return h_poly(b, lam[u] - mu[v] - u + v)
    a = poly_mul(ent(0, 0), ent(1, 1), b)
    d = poly_mul(ent(0, 1), ent(1, 0), b)
    return poly_sub(a, d)


def skew_cells(lam, mu):
    """Cells of lam/mu as (row, col) with mu_row <= col < lam_row."""
    return [(u, j) for u in range(len(lam)) for j in range(mu[u], lam[u])]


def skew_schur(lam, mu, b):
    """Sum over semistandard tableaux of lam/mu with entries in {0,...,b-1}."""
    cells = skew_cells(lam, mu)
    out = defaultdict(int)
    for vals in itertools.product(range(b), repeat=len(cells)):
        T = dict(zip(cells, vals))
        ok = True
        for (u, j), x in T.items():
            if (u, j + 1) in T and not x <= T[(u, j + 1)]:      # rows weakly increase
                ok = False
                break
            if (u + 1, j) in T and not x < T[(u + 1, j)]:        # columns strictly increase
                ok = False
                break
        if not ok:
            continue
        exp = [0] * b
        for x in T.values():
            exp[x] += 1
        out[tuple(exp)] += 1
    return {m: c for m, c in out.items() if c != 0}


SHAPES = [
    ((1, 0), (0, 0)),
    ((1, 1), (0, 0)),
    ((2, 0), (0, 0)),
    ((2, 1), (0, 0)),
    ((2, 2), (0, 0)),
    ((3, 2), (1, 1)),
    ((3, 1), (1, 0)),
    ((3, 3), (1, 0)),
    ((4, 2), (2, 1)),
    ((3, 2), (0, 0)),
]

print("two-row skew Jacobi-Trudi:  det[h_{lam_u - mu_v - u + v}] == sum over SSYT of lam/mu")
print("%-14s %-10s %-4s %-9s %-9s %s" % ("lam", "mu", "b", "#JT mons", "#SSYT mons", "match"))
print("-" * 68)
checked = 0
for lam, mu in SHAPES:
    assert mu[0] <= lam[0] and mu[1] <= lam[1], ("mu must sit inside lam", lam, mu)
    assert lam[0] >= lam[1] and mu[0] >= mu[1], ("partitions must be weakly decreasing", lam, mu)
    for b in range(1, MAXVARS + 1):
        left = jacobi_trudi_2x2(lam, mu, b)
        right = skew_schur(lam, mu, b)
        same = left == right
        print("%-14s %-10s %-4d %-9d %-9d %s"
              % (str(lam), str(mu), b, len(left), len(right), "yes" if same else "NO"))
        assert same, ("mismatch", lam, mu, b, left, right)
        checked += 1

print("\n%d (shape, alphabet) pairs agree exactly, as polynomials." % checked)

print("\nthe two orientation risks, pinned explicitly:")
lam, mu, b = (3, 2), (1, 1), 2
left = jacobi_trudi_2x2(lam, mu, b)
print("    lam=(3,2), mu=(1,1), b=2:  det = h_2 h_1 - h_3 = %s"
      % " + ".join("x0^%d x1^%d" % m for m in sorted(left)))
assert sorted(left) == [(1, 2), (2, 1)], left
lam, mu, b = (1, 1), (0, 0), 2
left = jacobi_trudi_2x2(lam, mu, b)
print("    lam=(1,1), mu=(0,0), b=2:  det = h_1^2 - h_2 h_0 = %s"
      % " + ".join("x0^%d x1^%d" % m for m in sorted(left)))
assert left == {(1, 1): 1}, left
print("    both match the Lean witnesses (jacobiTrudiDet_two_column gives beta_0 * beta_1).")

print("\nALL PASS")
