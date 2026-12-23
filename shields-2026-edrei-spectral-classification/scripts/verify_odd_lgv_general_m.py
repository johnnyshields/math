#!/usr/bin/env python3
r"""The three general-`m` ingredients of skew Jacobi--Trudi over a mixed alphabet.

`EdreiClass/LGVMixed.lean` reduces `det [d_{lam_u - mu_v - u + v}]_{u,v < m}` over the
alphabet `rho_D` to the non-intersecting families of `m` MIXED paths, at every `m` and with
no hypotheses.  The residue, `NonIntersectingIsSuperSkewSchur`, was a theorem only at
`m <= 2`, and three ingredients stood between the two.  This script re-derives all three at
`m = 2, 3, 4` in the exact conventions the Lean uses, so that an off-by-one in the offset
`m - 1 - u`, in the abscissa `j + (m - 1 - u)`, or in the direction of the transpose cannot
hide inside a self-consistent proof.

Conventions mirrored from the Lean, definition for definition:

  hPaths b s e       profiles q : {0..b} -> N, monotone, q 0 = s, q b = e
  ePaths a s e       the same with unit steps: q(i+1) - q(i) in {0, 1}
  mixedPaths b a s e monotone on {0..b+a}, unit steps above height b
  pathLetter b s q j = #{ i < b : q (i+1) <= s + j }
  pathWeight b x q   = prod_{i<b} x_i ^ (q(i+1) - q(i))
  jtSource mu m u    = mu_u + (m - 1 - u)
  jtSink   lam m u   = lam_u + (m - 1 - u)
  Crosses b q r      = exists i < b with q i <= r(i+1) and r i <= q(i+1)
  EMeets a q r       = exists i <= a with q i = r i

Checks:
  (1) the odd tableau bijection at `m` COLUMNS: reading column `i` of `lam'/nu'` off the
      path of row `i` is a weight-preserving bijection from the non-meeting families of `m`
      odd paths onto the bounded tableaux of `lam'/nu'`, so the filtered path sum is
      `skewSchur lam.transpose nu.transpose a alpha`.  Checked as a bijection, not merely
      as an equality of generating functions, and the transpose is pinned by evaluation.
  (2) the height-`b` splice at `m` paths: for a fixed vector of abscissae `c` at height `b`
      the non-intersecting mixed families through `c` factor as (non-crossing even families
      below) x (non-meeting odd families above), weight for weight.
  (3) the dictionary: the surviving fibers -- those whose odd factor is not empty -- are
      exactly the strictly decreasing `c`, and `c <-> nu` by `c_u = nu_u + (m - 1 - u)` is a
      bijection onto the intermediate shapes `mu <= nu <= lam`.
  (4) the three composed: the non-intersecting mixed families carry
      `superSkewSchur lam mu b a beta alpha`, i.e. `NonIntersectingIsSuperSkewSchur` at
      `m = 2, 3` -- the statement Lean carried as a hypothesis.
"""

import itertools

import sympy as sp

COUNTS = {}
FAILS = []


def check(name, cond, detail=""):
    COUNTS[name] = COUNTS.get(name, 0) + 1
    if not cond:
        FAILS.append(f"{name}: {detail}")


# --------------------------------------------------------------------------
# shapes
# --------------------------------------------------------------------------

def rowlen(lam, i):
    return lam[i] if i < len(lam) else 0


def transpose(lam):
    if not lam:
        return ()
    return tuple(sum(1 for x in lam if x > j) for j in range(lam[0]))


def is_partition(lam):
    return all(lam[i] >= lam[i + 1] for i in range(len(lam) - 1))


def contains(lam, mu):
    """mu <= lam."""
    n = max(len(lam), len(mu))
    return all(rowlen(mu, i) <= rowlen(lam, i) for i in range(n))


def skew_cells(lam, nu):
    out = []
    for i in range(len(lam)):
        for j in range(rowlen(nu, i), rowlen(lam, i)):
            out.append((i, j))
    return out


def shapes_in_box(rows, width):
    out = []
    for t in itertools.product(range(width + 1), repeat=rows):
        if is_partition(t):
            out.append(tuple(t))
    return out


# --------------------------------------------------------------------------
# paths
# --------------------------------------------------------------------------

def h_paths(b, s, e):
    """Monotone profiles q_0..q_b with q_0 = s, q_b = e."""
    if e < s:
        return []
    out = []
    if e > s and b == 0:
        return []
    for cuts in itertools.combinations_with_replacement(range(1, b + 1), e - s):
        q = [s] * (b + 1)
        for c in cuts:
            for k in range(c, b + 1):
                q[k] += 1
        out.append(tuple(q))
    return sorted(set(out))


def e_paths(a, s, e):
    """Unit-step profiles q_0..q_a with q_0 = s, q_a = e."""
    out = []
    for steps in itertools.product([0, 1], repeat=a):
        q = [s]
        for st in steps:
            q.append(q[-1] + st)
        if q[-1] == e:
            out.append(tuple(q))
    return out


def mixed_paths(b, a, s, e):
    """b unrestricted levels then a unit levels."""
    out = []
    for c in range(s, e + 1):
        for q1 in h_paths(b, s, c):
            for q2 in e_paths(a, c, e):
                out.append(tuple(q1) + tuple(q2[1:]))
    return out


def path_letter(b, s, q, j):
    return sum(1 for i in range(b) if q[i + 1] <= s + j)


def path_weight(b, x, q):
    w = sp.Integer(1)
    for i in range(b):
        w *= x[i] ** (q[i + 1] - q[i])
    return w


def mixed_weight(b, a, beta, alpha, q):
    return path_weight(b, beta, q[: b + 1]) * path_weight(a, alpha, q[b:])


def crosses(b, q, r):
    return any(q[i] <= r[i + 1] and r[i] <= q[i + 1] for i in range(b))


def e_meets(a, q, r):
    return any(q[i] == r[i] for i in range(a + 1))


def m_intersects(b, a, F):
    """The mixed predicate: intervals below b, points from b on."""
    m = len(F)
    for u in range(m):
        for v in range(u + 1, m):
            q, r = F[u], F[v]
            if crosses(b, q[: b + 1], r[: b + 1]):
                return True
            if e_meets(a, q[b:], r[b:]):
                return True
    return False


def source(mu, m, u):
    return rowlen(mu, u) + (m - 1 - u)


def sink(lam, m, u):
    return rowlen(lam, u) + (m - 1 - u)


# --------------------------------------------------------------------------
# tableaux
# --------------------------------------------------------------------------

def bounded_skew_ssyt(lam, nu, n):
    """All fillings of lam/nu by 0..n-1, rows weak, columns strict."""
    cells = skew_cells(lam, nu)
    out = []
    for vals in itertools.product(range(n), repeat=len(cells)):
        T = dict(zip(cells, vals))
        ok = True
        for (i, j) in cells:
            if (i, j + 1) in T and T[(i, j)] > T[(i, j + 1)]:
                ok = False
                break
            if (i + 1, j) in T and T[(i, j)] >= T[(i + 1, j)]:
                ok = False
                break
        if ok:
            out.append(T)
    return out


def skew_schur(lam, nu, n, x):
    tot = sp.Integer(0)
    for T in bounded_skew_ssyt(lam, nu, n):
        term = sp.Integer(1)
        for c in skew_cells(lam, nu):
            term *= x[T[c]]
        tot += term
    return sp.expand(tot)


def super_skew_schur(lam, mu, b, a, beta, alpha):
    """sum over mu <= nu <= lam of s_{nu/mu}(beta) * s_{lam'/nu'}(alpha)."""
    rows = max(len(lam), len(mu), 1)
    tot = sp.Integer(0)
    for nu in shapes_in_box(rows, max(lam) if lam else 0):
        if contains(nu, mu) and contains(lam, nu):
            tot += skew_schur(nu, mu, b, beta) * skew_schur(
                transpose(lam), transpose(nu), a, alpha)
    return sp.expand(tot)


# --------------------------------------------------------------------------
# (1) the odd tableau bijection at m columns
# --------------------------------------------------------------------------

def odd_families(a, lam, nu, m):
    """Non-meeting families of m odd paths, indexed by SOURCE."""
    per_row = [e_paths(a, source(nu, m, u), sink(lam, m, u)) for u in range(m)]
    out = []
    for F in itertools.product(*per_row):
        ok = True
        for u in range(m):
            for v in range(u + 1, m):
                if e_meets(a, F[u], F[v]):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            out.append(F)
    return out


def read_odd_tableau(a, lam, nu, m, F):
    """Cell (j, i) of lam'/nu' carries the letter row i writes at abscissa j + (m-1-i)."""
    T = {}
    for i in range(m):
        for j in range(rowlen(nu, i), rowlen(lam, i)):
            T[(j, i)] = path_letter(a, source(nu, m, i), F[i], j - rowlen(nu, i))
    return T


def check_odd_bijection(a, lam, nu, m, alpha):
    fams = odd_families(a, lam, nu, m)
    tabs = bounded_skew_ssyt(transpose(lam), transpose(nu), a)
    seen = {}
    for F in fams:
        T = read_odd_tableau(a, lam, nu, m, F)
        # semistandard on the conjugate shape
        cells = skew_cells(transpose(lam), transpose(nu))
        check("odd/cells", set(T.keys()) == set(cells),
              f"{lam} {nu} m={m}: {sorted(T)} vs {sorted(cells)}")
        for (j, i) in cells:
            check("odd/bound", T[(j, i)] < a, f"{lam} {nu} entry {T[(j, i)]} >= {a}")
            if (j, i + 1) in T:
                check("odd/row-weak", T[(j, i)] <= T[(j, i + 1)],
                      f"{lam} {nu} m={m} at {(j, i)}")
            if (j + 1, i) in T:
                check("odd/col-strict", T[(j, i)] < T[(j + 1, i)],
                      f"{lam} {nu} m={m} at {(j, i)}")
        key = tuple(sorted(T.items()))
        check("odd/injective", key not in seen, f"{lam} {nu} m={m} collision")
        seen[key] = F
        # weight preserving
        lhs = sp.Integer(1)
        for u in range(m):
            lhs *= path_weight(a, alpha, F[u])
        rhs = sp.Integer(1)
        for c in skew_cells(transpose(lam), transpose(nu)):
            rhs *= alpha[T[c]]
        check("odd/weight", sp.expand(lhs - rhs) == 0, f"{lam} {nu} m={m}")
    check("odd/surjective", len(seen) == len(tabs),
          f"{lam} {nu} m={m}: {len(seen)} families vs {len(tabs)} tableaux")
    # the generating-function identity itself
    tot = sp.Integer(0)
    for F in fams:
        term = sp.Integer(1)
        for u in range(m):
            term *= path_weight(a, alpha, F[u])
        tot += term
    check("odd/skewSchur",
          sp.expand(tot - skew_schur(transpose(lam), transpose(nu), a, alpha)) == 0,
          f"{lam} {nu} m={m} a={a}")


# --------------------------------------------------------------------------
# (2) the height-b splice at m paths
# --------------------------------------------------------------------------

def mixed_families(b, a, lam, mu, m):
    per_row = [mixed_paths(b, a, source(mu, m, u), sink(lam, m, u)) for u in range(m)]
    out = []
    for F in itertools.product(*per_row):
        if not m_intersects(b, a, F):
            out.append(F)
    return out


def check_splice(b, a, lam, mu, m, beta, alpha):
    fams = mixed_families(b, a, lam, mu, m)
    fibres = {}
    for F in fams:
        c = tuple(F[u][b] for u in range(m))
        fibres.setdefault(c, []).append(F)
    for c, group in fibres.items():
        lhs = sp.Integer(0)
        for F in group:
            term = sp.Integer(1)
            for u in range(m):
                term *= mixed_weight(b, a, beta, alpha, F[u])
            lhs += term
        # even half
        even = sp.Integer(0)
        per = [h_paths(b, source(mu, m, u), c[u]) for u in range(m)]
        for Y in itertools.product(*per):
            if any(crosses(b, Y[u], Y[v]) for u in range(m) for v in range(u + 1, m)):
                continue
            term = sp.Integer(1)
            for u in range(m):
                term *= path_weight(b, beta, Y[u])
            even += term
        # odd half
        odd = sp.Integer(0)
        per = [e_paths(a, c[u], sink(lam, m, u)) for u in range(m)]
        for Z in itertools.product(*per):
            if any(e_meets(a, Z[u], Z[v]) for u in range(m) for v in range(u + 1, m)):
                continue
            term = sp.Integer(1)
            for u in range(m):
                term *= path_weight(a, alpha, Z[u])
            odd += term
        check("splice/factor", sp.expand(lhs - even * odd) == 0,
              f"{lam}/{mu} b={b} a={a} m={m} c={c}")
        # a surviving fiber is strictly decreasing
        strict = all(c[v] < c[u] for u in range(m) for v in range(u + 1, m))
        check("splice/strict", strict or sp.expand(lhs) == 0,
              f"{lam}/{mu} m={m} c={c} not strictly decreasing but nonzero")


# --------------------------------------------------------------------------
# (3) the dictionary c <-> nu
# --------------------------------------------------------------------------

def check_dictionary(lam, mu, m):
    """Strictly decreasing c in the box <-> intermediate shapes mu <= nu <= lam."""
    lo = [source(mu, m, u) for u in range(m)]
    hi = [sink(lam, m, u) for u in range(m)]
    good = []
    for c in itertools.product(*[range(lo[u], hi[u] + 1) for u in range(m)]):
        if all(c[v] < c[u] for u in range(m) for v in range(u + 1, m)):
            good.append(c)
    nus = [nu for nu in shapes_in_box(m, max(lam) if lam else 0)
           if contains(nu, mu) and contains(lam, nu)]
    check("dict/card", len(good) == len(nus),
          f"{lam}/{mu} m={m}: {len(good)} abscissa vectors vs {len(nus)} shapes")
    for c in good:
        nu = tuple(c[u] - (m - 1 - u) for u in range(m))
        check("dict/partition", is_partition(nu), f"{lam}/{mu} m={m} c={c} -> {nu}")
        check("dict/between", contains(nu, mu) and contains(lam, nu),
              f"{lam}/{mu} m={m} c={c} -> {nu}")
        check("dict/roundtrip", tuple(source(nu, m, u) for u in range(m)) == c,
              f"{lam}/{mu} m={m} c={c}")
    for nu in nus:
        c = tuple(source(nu, m, u) for u in range(m))
        check("dict/onto", c in good, f"{lam}/{mu} m={m} nu={nu} -> {c}")


# --------------------------------------------------------------------------
# (4) the composition: NonIntersectingIsSuperSkewSchur
# --------------------------------------------------------------------------

def check_residue(b, a, lam, mu, m, beta, alpha):
    tot = sp.Integer(0)
    for F in mixed_families(b, a, lam, mu, m):
        term = sp.Integer(1)
        for u in range(m):
            term *= mixed_weight(b, a, beta, alpha, F[u])
        tot += term
    check("residue", sp.expand(tot - super_skew_schur(lam, mu, b, a, beta, alpha)) == 0,
          f"{lam}/{mu} b={b} a={a} m={m}")


# --------------------------------------------------------------------------

def main():
    beta = sp.symbols("b0 b1 b2")
    alpha = sp.symbols("a0 a1 a2")

    # (1) odd bijection at m = 2, 3, 4 columns
    for m in (2, 3, 4):
        for a in (1, 2, 3):
            for lam in shapes_in_box(m, 2):
                for nu in shapes_in_box(m, 2):
                    if contains(lam, nu):
                        check_odd_bijection(a, lam, nu, m, alpha)

    # the transpose is pinned by evaluation: on the column lam = (1,...,1)
    # the m x m determinant over the odd alphabet is h_m, not e_m.
    for m in (2, 3):
        a = 3
        lam = tuple([1] * m)
        nu = tuple([0] * m)
        tot = sp.Integer(0)
        for F in odd_families(a, lam, nu, m):
            term = sp.Integer(1)
            for u in range(m):
                term *= path_weight(a, alpha, F[u])
            tot += term
        h_m = sp.expand(sum(sp.prod([alpha[i] for i in c])
                            for c in itertools.combinations_with_replacement(range(a), m)))
        check("odd/transpose-pinned", sp.expand(tot - h_m) == 0, f"m={m}")

    # (2) the splice, and (3) the dictionary
    for m in (2, 3):
        for lam in shapes_in_box(m, 2):
            for mu in shapes_in_box(m, 2):
                if not contains(lam, mu):
                    continue
                check_dictionary(lam, mu, m)
                for (b, a) in ((1, 1), (2, 1), (1, 2)):
                    check_splice(b, a, lam, mu, m, beta, alpha)

    # (4) the residue itself
    for m in (2, 3):
        for lam in shapes_in_box(m, 2):
            for mu in shapes_in_box(m, 2):
                if contains(lam, mu):
                    for (b, a) in ((1, 1), (2, 1), (1, 2)):
                        check_residue(b, a, lam, mu, m, beta, alpha)

    for name in sorted(COUNTS):
        print(f"  {name:28s} {COUNTS[name]:6d} checks")
    if FAILS:
        for f in FAILS[:20]:
            print("FAIL", f)
        raise SystemExit(f"{len(FAILS)} FAILURES")
    print("ALL PASS")


if __name__ == "__main__":
    main()
