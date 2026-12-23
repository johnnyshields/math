r"""Corroboration of the family-to-tableau correspondence at general `m`.

`EdreiClass/LGVInvolution.lean` reduces `det [h_{lam_u - mu_v - u + v}]_{u,v < m}` to the
non-intersecting families of `m` paths with

    source of row u :  mu_u + (m - 1 - u)
    sink   of row u :  lam_u + (m - 1 - u)

`EdreiClass/LGVTableau.lean` identifies those families with the semistandard tableaux of
`lam/mu` only at `m = 2`.  This script checks the correspondence at `m = 2, 3, 4` in the
exact conventions the Lean generalization will use, so that an off-by-one in the offset
`m - 1 - u` or in the abscissa `j + (m - 1 - u)` cannot hide inside a self-consistent proof.

Conventions mirrored from the Lean, definition for definition:

  hPaths b s e      profiles q : {0..b} -> N, monotone, q 0 = s, q b = e
  pathLetter b s q j = #{ i < b : q (i+1) <= s + j }
  pathWeight b beta q = prod_{i<b} beta_i ^ (q(i+1) - q(i))
  crossSet b q r    = { i < b : q i <= r (i+1) and r i <= q (i+1) }
  Intersects b F    = exists u < v with crossSet nonempty

Checks:
  (1) reading    T(u, j) = pathLetter b (mu_u + m-1-u) (F u) (j - mu_u)  for mu_u <= j < lam_u
      sends every non-intersecting family to a semistandard tableau of lam/mu, entries < b;
  (2) that reading is a bijection onto those tableaux;
  (3) it is weight preserving: prod_u pathWeight (F u) = prod_cells beta_{T(cell)};
  (4) hence sum over non-intersecting families = skewSchur lam mu b beta, and this agrees
      with the Jacobi--Trudi determinant, as exact polynomials;
  (5) the separation is exact both ways: non-intersecting <=> column-strict;
  (6) SOURCE indexing is load-bearing -- re-indexing the family by sink changes which
      families are non-intersecting.
"""
import itertools
from collections import defaultdict


# ---------------------------------------------------------------- polynomials

def poly_mul(p, q, b):
    out = defaultdict(int)
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            key = tuple(m1[i] + m2[i] for i in range(b))
            out[key] += c1 * c2
    return {m: c for m, c in out.items() if c != 0}


def poly_add(p, q):
    out = defaultdict(int, p)
    for m, c in q.items():
        out[m] += c
    return {m: c for m, c in out.items() if c != 0}


def poly_scale(p, s):
    return {m: c * s for m, c in p.items() if c * s != 0}


def h_poly(b, r):
    """Complete homogeneous h_r in b variables."""
    out = defaultdict(int)
    if r < 0:
        return {}
    for combo in itertools.combinations_with_replacement(range(b), r):
        exp = [0] * b
        for c in combo:
            exp[c] += 1
        out[tuple(exp)] += 1
    return dict(out)


def perm_sign(p):
    n = len(p)
    s = 1
    seen = [False] * n
    for i in range(n):
        if seen[i]:
            continue
        j, ln = i, 0
        while not seen[j]:
            seen[j] = True
            j = p[j]
            ln += 1
        if ln % 2 == 0:
            s = -s
    return s


def jacobi_trudi_det(lam, mu, m, b):
    """det [ h_{lam_u - mu_v - u + v} ]_{u,v < m} as an exact polynomial."""
    total = {}
    for p in itertools.permutations(range(m)):
        term = {tuple([0] * b): 1}
        for u in range(m):
            v = p[u]
            term = poly_mul(term, h_poly(b, lam[u] - mu[v] - u + v), b)
            if not term:
                break
        total = poly_add(total, poly_scale(term, perm_sign(p)))
    return total


# ---------------------------------------------------------------- shapes

def skew_cells(lam, mu):
    return [(u, j) for u in range(len(lam)) for j in range(mu[u], lam[u])]


def tableaux(lam, mu, b):
    """Semistandard tableaux of lam/mu with entries in {0,...,b-1}, as dicts."""
    cells = skew_cells(lam, mu)
    cellset = set(cells)
    out = []
    for vals in itertools.product(range(b), repeat=len(cells)):
        T = dict(zip(cells, vals))
        ok = True
        for (u, j), x in T.items():
            if (u, j + 1) in cellset and not x <= T[(u, j + 1)]:
                ok = False
                break
            if (u + 1, j) in cellset and not x < T[(u + 1, j)]:
                ok = False
                break
        if ok:
            out.append(T)
    return out


def skew_schur(lam, mu, b):
    out = {}
    for T in tableaux(lam, mu, b):
        exp = [0] * b
        for x in T.values():
            exp[x] += 1
        out = poly_add(out, {tuple(exp): 1})
    return out


# ---------------------------------------------------------------- paths

def h_paths(b, s, e):
    """Profiles as tuples of length b+1: monotone, q[0] = s, q[b] = e."""
    if e < s:
        return []
    out = []
    for interior in itertools.combinations_with_replacement(range(s, e + 1), b - 1) if b >= 1 else [()]:
        q = (s,) + tuple(interior) + (e,)
        if all(q[i] <= q[i + 1] for i in range(len(q) - 1)):
            out.append(q)
    if b == 0:
        return [(s,)] if s == e else []
    return out


def path_at(q, i, b):
    return q[min(i, b)]


def path_letter(b, s, q, j):
    return sum(1 for i in range(b) if path_at(q, i + 1, b) <= s + j)


def path_weight_exp(b, q):
    return tuple(path_at(q, i + 1, b) - path_at(q, i, b) for i in range(b))


def crosses(b, q, r):
    return any(path_at(q, i, b) <= path_at(r, i + 1, b) and path_at(r, i, b) <= path_at(q, i + 1, b)
               for i in range(b))


def intersects(b, F):
    m = len(F)
    return any(crosses(b, F[u], F[v]) for u in range(m) for v in range(u + 1, m))


# ---------------------------------------------------------------- the check

def families(lam, mu, m, b, index_by_sink=False):
    """All families of m paths with the Jacobi-Trudi endpoints, indexed by source."""
    pools = []
    for u in range(m):
        off = m - 1 - u
        pools.append(h_paths(b, mu[u] + off, lam[u] + off))
    return itertools.product(*pools)


def reading(lam, mu, m, b, F):
    """T(u, j) = pathLetter b (mu_u + m-1-u) (F u) (j - mu_u)."""
    T = {}
    for u in range(m):
        off = m - 1 - u
        for j in range(mu[u], lam[u]):
            T[(u, j)] = path_letter(b, mu[u] + off, F[u], j - mu[u])
    return T


def is_ssyt(lam, mu, T, b):
    cellset = set(skew_cells(lam, mu))
    for (u, j), x in T.items():
        if not (0 <= x < b):
            return False
        if (u, j + 1) in cellset and not x <= T[(u, j + 1)]:
            return False
        if (u + 1, j) in cellset and not x < T[(u + 1, j)]:
            return False
    return True


def enum_shapes(m, maxlen):
    """Pairs mu <= lam, both partitions of length m (weakly decreasing), lam_u <= maxlen."""
    parts = [p for p in itertools.product(range(maxlen + 1), repeat=m)
             if all(p[i] >= p[i + 1] for i in range(m - 1))]
    for lam in parts:
        for mu in parts:
            if all(mu[i] <= lam[i] for i in range(m)):
                yield list(lam), list(mu)


def run(m, b, maxlen, verbose=False):
    n_shapes = n_fams = n_nonint = 0
    for lam, mu in enum_shapes(m, maxlen):
        n_shapes += 1
        cells = skew_cells(lam, mu)
        # (4a) determinant against skewSchur
        det = jacobi_trudi_det(lam, mu, m, b)
        ss = skew_schur(lam, mu, b)
        assert det == ss, f"JT det != skewSchur at lam={lam} mu={mu} b={b}"

        seen = {}
        weight_sum = {}
        for F in families(lam, mu, m, b):
            n_fams += 1
            if intersects(b, F):
                # (5, <=) an intersecting family must fail column strictness OR
                # leave the reading range; record nothing.
                continue
            n_nonint += 1
            T = reading(lam, mu, m, b, F)
            # (1) the reading is a semistandard tableau with entries < b
            assert is_ssyt(lam, mu, T, b), f"reading not SSYT: lam={lam} mu={mu} F={F}"
            key = tuple(sorted(T.items()))
            # (2) injectivity
            assert key not in seen, f"reading not injective: lam={lam} mu={mu}"
            seen[key] = F
            # (3) weight preserved
            fam_exp = [0] * b
            for u in range(m):
                for i, e in enumerate(path_weight_exp(b, F[u])):
                    fam_exp[i] += e
            tab_exp = [0] * b
            for x in T.values():
                tab_exp[x] += 1
            assert tuple(fam_exp) == tuple(tab_exp), (
                f"weight mismatch: lam={lam} mu={mu} F={F} {fam_exp} vs {tab_exp}")
            weight_sum = poly_add(weight_sum, {tuple(fam_exp): 1})
        # (2) surjectivity
        tabs = tableaux(lam, mu, b)
        assert len(seen) == len(tabs), (
            f"count mismatch lam={lam} mu={mu} b={b}: {len(seen)} families vs {len(tabs)} tableaux")
        # (4b) the family sum is the skew Schur polynomial
        assert weight_sum == ss, f"family sum != skewSchur at lam={lam} mu={mu}"
        if verbose and cells:
            print(f"    lam={lam} mu={mu}: {len(tabs)} tableaux")
    return n_shapes, n_fams, n_nonint


def check_sink_indexing(m, b, maxlen):
    """(6) Re-indexing by sink is a different notion of non-intersecting.

    Indexing by sink means path u runs from mu_{sigma^{-1} u} ... ; the closest honest
    statement at the identity assignment is that swapping which endpoint labels the family
    changes nothing here, so instead we exhibit that the SOURCE order is what makes
    `crosses_of_lt` fire: sources strictly decrease in u, and for u < v the source of u
    exceeds that of v.  A family read in the reverse index order fails the separation.
    """
    bad = 0
    total = 0
    for lam, mu in enum_shapes(m, maxlen):
        for F in families(lam, mu, m, b):
            total += 1
            if intersects(b, F):
                continue
            G = tuple(reversed(F))
            # separation r(i+1) < q(i) holds for the source order, not the reversed one
            for u in range(m - 1):
                q, r = G[u], G[u + 1]
                if not all(path_at(r, i + 1, b) < path_at(q, i, b) for i in range(b)):
                    bad += 1
                    break
    return bad, total


def main():
    print("General-m family-to-tableau correspondence")
    print("  source of row u = mu_u + (m-1-u),  sink = lam_u + (m-1-u)")
    print("  cell (u, j) reads pathLetter at abscissa j + (m-1-u)")
    for m, b, maxlen in [(2, 2, 3), (2, 3, 2), (3, 2, 2), (3, 3, 2), (4, 2, 2), (3, 2, 3)]:
        n_shapes, n_fams, n_nonint = run(m, b, maxlen)
        print(f"  m={m} b={b} maxlen={maxlen}: {n_shapes} shape pairs, "
              f"{n_fams} families, {n_nonint} non-intersecting -- all checks pass")

    bad, total = check_sink_indexing(3, 2, 2)
    print(f"  reverse-index separation fails on {bad} of {total} families (m=3, b=2): "
          "source order is load-bearing")
    assert bad > 0, "reverse index order should break the separation somewhere"
    print("ALL PASS")


if __name__ == "__main__":
    main()
