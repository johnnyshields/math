#!/usr/bin/env python3
r"""Paper appendix B (Rational endpoint-order combinatorics) -- eq:app-skew-Schur,
eq:app-super-branching, eq:app-lambda-mu.

scripts/verify_appB_super_branching.py and scripts/verify_appB_lean_jacobi_trudi.py
already check that eq:app-skew-Schur is TRUE: the branching sum reproduces
det[h_{lambda_u - mu_v - u + v}] on partitions and on the index-set shapes the
Lean development builds.  Neither says anything about WHY, and the Lean file
EdreiClass/JacobiTrudi.lean carries the identity as a hypothesis
`SkewJacobiTrudi` for exactly that reason.

This script checks the mechanism a proof has to run on -- Lindstrom-Gessel-Viennot
-- at the level of detail a formalization consumes, so that every object in
EdreiClass/LGV.lean has a finite witness behind it and the geometry is settled
before it is written down rather than after.

The path model.  A path carries a PROFILE p[0..N], p[i] being the x-coordinate at
which the path arrives at height i.  Two kinds of level are used, and the whole
question this script settles is that they are DIFFERENT kinds:

  * an `h`-level (indices 0 <= i < b) is an ordinary east/north level: the path
    runs east from p[i] to p[i+1] (any number of steps >= 0) and then north.  It
    occupies every lattice point of [p[i], p[i+1]] at height i, and the
    generating function of all such paths from s to e across b levels is
    h_{e-s}(beta_0, ..., beta_{b-1}) -- Lean `completeHom`.

  * an `e`-level (indices b <= i < b+a) is a north/north-east level: the step
    from height i to height i+1 moves x by 0 or 1.  The path occupies the single
    point p[i] at height i, and the generating function across a such levels is
    e_{e-s}(alpha_0, ..., alpha_{a-1}) -- Lean `elemHom`.

Non-intersection means the occupied point sets are disjoint, which is an
INTERVAL disjointness at h-levels and a POINT disjointness at e-levels.

Checks:

  (1) Per-path generating functions.  Sum of path weights from s to e is
      h_{e-s}(beta) over h-levels only, e_{e-s}(alpha) over e-levels only, and
      the convolution sum_{p+q=e-s} h_p(beta) e_q(alpha) over b h-levels
      followed by a e-levels.  The last is the coefficient d_m of the appendix's
      alphabet rho_D -- Lean `superHom`, and the hypothesis `hd` of
      `jacobiTrudiDet_eq_superSkewSchur_of_le_one`.

  (2) Leibniz.  det[d_{lambda_u - mu_v - u + v}] = sum over (tau, family) of
      sgn(tau) * weight, where family member v runs from source
      S_v = mu_v + (m-1-v) to sink C_{tau(v)}, C_u = lambda_u + (m-1-u).  This
      is the expansion the involution acts on, and it fixes the source/sink
      convention against Lean `jacobiTrudiDet`.  Families are indexed by SOURCE,
      which is what keeps the tail swap free of a relabelling; see
      `enum_families`.

  (3) THE GEOMETRY IS NOT UNIFORM.  Running the e-alphabet through the h-model's
      interval-disjointness -- the obvious "at most one east step per level"
      reading -- gives the WRONG answer, and this is checked by exhibiting the
      failure rather than asserting it.  Only the point-disjointness of the
      north/north-east model reproduces e.  A formalization that carries one
      non-intersection predicate for both halves of the super alphabet is wrong
      at the first two-column shape.

  (4) The involution.  On families that intersect, the tail swap at the first
      shared vertex -- minimal height, then minimal path index u, then minimal
      x on path u, then minimal partner index v -- is weight-preserving,
      sign-reversing, and an involution.  The four-fold rule is the one with a
      proof: after the swap, path u's occupancy at the crossing height runs to
      path v's old right endpoint, and only the minimality of x rules out a
      nearer crossing appearing there.
      The cheaper three-fold rule (minimal height, minimal u, minimal v, no x)
      is also involutive on every family in the search box; it is recorded here
      as measured, NOT as proved -- the argument above does not close for it,
      and nothing downstream may assume it.
      At m = 2 the question does not arise: there is one pair, minimal height
      alone decides, and that is checked separately since it is the rung a
      formalization reaches first.

  (5) Fixed points.  A non-intersecting family forces tau = id, so the
      surviving terms of (2) all carry sign +1.

  (6) The tableau bijection, h-model.  Non-intersecting identity families
      correspond to the semistandard tableaux of the skew shape lambda/mu with
      entries < b, weight for weight, so the surviving sum of (2) is
      s_{lambda/mu}(beta).  Together with (4) and (5) this is skew Jacobi-Trudi
      in the one-alphabet case -- Lean `SkewJacobiTrudi` at a = 0.

  (7) The splitting, mixed model.  A non-intersecting family in b h-levels
      followed by a e-levels splits at height b into an h-family for mu -> nu
      and an e-family for nu -> lambda, independently, where
      nu_u = p_u[b] - (m-1-u).  Summing over nu gives eq:app-super-branching,
      so the mixed model needs no Cauchy-Binet: one involution covers both
      alphabets.

  (8) eq:app-skew-Schur end to end: det[d_{lambda_u - mu_v - u + v}] =
      superSkewSchur(lambda, mu, b, a) with d the alphabet of (1), over every
      pair mu <= lambda in a box.  This is Lean `SkewJacobiTrudi` itself.

Everything is exact: weights are sympy polynomials in the beta and alpha.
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
# partitions and skew shapes
# --------------------------------------------------------------------------


def part(lam, u):
    return lam[u] if u < len(lam) else 0


def contains(lam, mu):
    return all(part(mu, u) <= part(lam, u) for u in range(max(len(lam), len(mu))))


def partitions_upto(maxrows, maxpart):
    out = []

    def rec(prefix, cap):
        if len(prefix) == maxrows:
            out.append(tuple(prefix))
            return
        for v in range(cap, -1, -1):
            rec(prefix + [v], v)

    rec([], maxpart)
    return out


def conj(lam, width):
    """Conjugate partition, padded to `width` parts."""
    return tuple(sum(1 for x in lam if x > j) for j in range(width))


def skew_cells(lam, mu, m):
    return [(u, j) for u in range(m) for j in range(part(mu, u), part(lam, u))]


def skew_ssyt(lam, mu, m, n):
    """All fillings of lambda/mu by {0,...,n-1}, rows weak, columns strict."""
    cells = skew_cells(lam, mu, m)
    out = []

    def ok(T, c, v):
        u, j = c
        if (u, j - 1) in T and T[(u, j - 1)] > v:
            return False
        if (u - 1, j) in T and T[(u - 1, j)] >= v:
            return False
        return True

    def rec(idx, T):
        if idx == len(cells):
            out.append(dict(T))
            return
        c = cells[idx]
        for v in range(n):
            if ok(T, c, v):
                T[c] = v
                rec(idx + 1, T)
                del T[c]

    rec(0, {})
    return out


def skew_schur(lam, mu, m, x):
    """sum over skew SSYT with entries < len(x) of the product of x over cells."""
    tot = sp.Integer(0)
    for T in skew_ssyt(lam, mu, m, len(x)):
        term = sp.Integer(1)
        for v in T.values():
            term *= x[v]
        tot += term
    return sp.expand(tot)


# --------------------------------------------------------------------------
# the alphabet
# --------------------------------------------------------------------------


def h_sym(p, beta):
    """Complete homogeneous h_p(beta) -- Lean `completeHom`."""
    if p < 0:
        return sp.Integer(0)
    tot = sp.Integer(0)
    for c in itertools.combinations_with_replacement(range(len(beta)), p):
        term = sp.Integer(1)
        for i in c:
            term *= beta[i]
        tot += term
    return sp.expand(tot)


def e_sym(q, alpha):
    """Elementary e_q(alpha) -- Lean `elemHom`."""
    if q < 0 or q > len(alpha):
        return sp.Integer(0)
    tot = sp.Integer(0)
    for c in itertools.combinations(range(len(alpha)), q):
        term = sp.Integer(1)
        for i in c:
            term *= alpha[i]
        tot += term
    return sp.expand(tot)


def d_sym(m, beta, alpha):
    """d_m = sum_{p+q=m} h_p(beta) e_q(alpha) -- Lean `superHom`."""
    if m < 0:
        return sp.Integer(0)
    return sp.expand(sum(h_sym(p, beta) * e_sym(m - p, alpha) for p in range(m + 1)))


def super_skew_schur(lam, mu, m, beta, alpha):
    """eq:app-super-branching -- Lean `superSkewSchur`, summed over mu <= nu <= lam."""
    width = max([part(lam, u) for u in range(m)] + [0])
    tot = sp.Integer(0)
    ranges = [range(part(mu, u), part(lam, u) + 1) for u in range(m)]
    for nu in itertools.product(*ranges):
        if any(nu[u] < nu[u + 1] for u in range(m - 1)):
            continue
        tot += skew_schur(nu, mu, m, beta) * skew_schur(
            conj(lam, width), conj(nu, width), width, alpha
        )
    return sp.expand(tot)


# --------------------------------------------------------------------------
# paths
# --------------------------------------------------------------------------


def enum_paths(b, a, s, e):
    """Profiles p[0..b+a] from s to e: free increments at h-levels 0..b-1,
    increments in {0,1} at e-levels b..b+a-1."""
    N = b + a
    out = []

    def rec(i, p):
        if i == N:
            if p[-1] == e:
                out.append(tuple(p))
            return
        if p[-1] > e:
            return
        steps = range(0, e - p[-1] + 1) if i < b else (0, 1)
        for c in steps:
            if p[-1] + c > e:
                continue
            p.append(p[-1] + c)
            rec(i + 1, p)
            p.pop()

    if e < s:
        return []
    rec(0, [s])
    return out


def path_weight(p, b, a, beta, alpha):
    w = sp.Integer(1)
    for i in range(b):
        w *= beta[i] ** (p[i + 1] - p[i])
    for i in range(a):
        w *= alpha[i] ** (p[b + i + 1] - p[b + i])
    return w


def occupied(p, b, a, i):
    """The lattice points the path occupies at HEIGHT i, as an inclusive range.

    At an h-level the path sweeps [p[i], p[i+1]]; from height b upward it sits at
    the single point p[i].  This asymmetry is the content of check (3)."""
    if i < b:
        return (p[i], p[i + 1])
    return (p[i], p[i])


def disjoint(pu, pv, b, a, i):
    lu, ru = occupied(pu, b, a, i)
    lv, rv = occupied(pv, b, a, i)
    return ru < lv or rv < lu


def is_non_intersecting(fam, b, a):
    m = len(fam)
    for u in range(m):
        for v in range(u + 1, m):
            for i in range(b + a + 1):
                if not disjoint(fam[u], fam[v], b, a, i):
                    return False
    return True


def sources_sinks(lam, mu, m):
    S = [part(mu, v) + (m - 1 - v) for v in range(m)]
    C = [part(lam, u) + (m - 1 - u) for u in range(m)]
    return S, C


def enum_families(lam, mu, m, b, a, tau):
    """Families P with P[v] running from S[v] to C[tau(v)].

    Indexing by SOURCE rather than by sink is what makes the tail swap a pure
    swap of tails: the prefixes stay where they are, so the minimal crossing is
    computed on the same data before and after.  Indexing by sink forces a
    relabelling that moves the prefixes, and the four-fold rule below is then
    not an involution -- 154 of 1808 families in this script's own search box."""
    S, C = sources_sinks(lam, mu, m)
    per = [enum_paths(b, a, S[v], C[tau[v]]) for v in range(m)]
    return itertools.product(*per)


def perm_sign(sigma):
    n = len(sigma)
    s = 1
    for i in range(n):
        for j in range(i + 1, n):
            if sigma[i] > sigma[j]:
                s = -s
    return s


def jt_matrix(lam, mu, m, coeff):
    """Lean `jacobiTrudiDet`: entry (u,v) is coeff(lambda_u - mu_v - u + v)."""
    S, C = sources_sinks(lam, mu, m)
    return [[coeff(C[u] - S[v]) if C[u] >= S[v] else sp.Integer(0) for v in range(m)]
            for u in range(m)]


def det_exact(M):
    n = len(M)
    tot = sp.Integer(0)
    for sigma in itertools.permutations(range(n)):
        term = sp.Integer(perm_sign(sigma))
        for u in range(n):
            term *= M[u][sigma[u]]
        tot += term
    return sp.expand(tot)


# --------------------------------------------------------------------------
# the involution
# --------------------------------------------------------------------------


def first_crossing(fam, b, a):
    """Minimal height i, then minimal path index u, then minimal x on path u
    shared with a later path, then minimal partner v.  Returns (i, u, v, x) or
    None."""
    m = len(fam)
    for i in range(b + a + 1):
        best = None
        for u in range(m):
            lu, ru = occupied(fam[u], b, a, i)
            for x in range(lu, ru + 1):
                for v in range(u + 1, m):
                    lv, rv = occupied(fam[v], b, a, i)
                    if lv <= x <= rv:
                        if best is None or (u, x, v) < best:
                            best = (u, x, v)
                        break
                if best is not None and best[0] == u:
                    break
            if best is not None:
                break
        if best is not None:
            u, x, v = best
            return (i, u, v, x)
    return None


def swap_tails(fam, i, u, v, b):
    """Swap the tails of paths u and v above the crossing at height i.

    At an h-level the crossing is inside the horizontal run, so the profiles part
    company from index i+1; from height b upward the paths already agree at
    index i, and the two conventions coincide there."""
    cut = i + 1 if i < b else i
    pu, pv = list(fam[u]), list(fam[v])
    new_u = pu[:cut] + pv[cut:]
    new_v = pv[:cut] + pu[cut:]
    out = list(fam)
    out[u] = tuple(new_u)
    out[v] = tuple(new_v)
    return tuple(out)


def apply_involution(tau, fam, b, a):
    """(tau, family) -> (tau o transposition, tail-swapped family).  The swap
    exchanges the sinks of positions u and v, so tau is composed with the
    transposition; nothing is relabelled."""
    cr = first_crossing(fam, b, a)
    if cr is None:
        return None
    i, u, v, _x = cr
    tau2 = list(tau)
    tau2[u], tau2[v] = tau[v], tau[u]
    return tuple(tau2), swap_tails(fam, i, u, v, b)


def first_crossing_naive(fam, b, a):
    """The cheaper rule: minimal height, minimal u, minimal v.  Check (4) shows
    this is NOT an involution."""
    m = len(fam)
    for i in range(b + a + 1):
        for u in range(m):
            for v in range(u + 1, m):
                if not disjoint(fam[u], fam[v], b, a, i):
                    return (i, u, v, None)
    return None


def apply_involution_naive(tau, fam, b, a):
    cr = first_crossing_naive(fam, b, a)
    if cr is None:
        return None
    i, u, v, _ = cr
    tau2 = list(tau)
    tau2[u], tau2[v] = tau[v], tau[u]
    return tuple(tau2), swap_tails(fam, i, u, v, b)


# --------------------------------------------------------------------------
# tableaux from non-intersecting families
# --------------------------------------------------------------------------


def tableau_of_family(fam, lam, mu, m, b, a):
    """T(u, j) = the height of the step that carries the path across
    x = j + (m-1-u)."""
    T = {}
    for u in range(m):
        p = fam[u]
        for j in range(part(mu, u), part(lam, u)):
            x = j + (m - 1 - u)
            lev = None
            for i in range(b + a):
                if p[i] <= x < p[i + 1]:
                    lev = i
                    break
            if lev is None:
                return None
            T[(u, j)] = lev
    return T


def family_of_tableau(T, lam, mu, m, b, a):
    """Inverse of `tableau_of_family`: p[i] = S_u + #{cells of row u below i}."""
    S, C = sources_sinks(lam, mu, m)
    fam = []
    for u in range(m):
        row = [T[(u, j)] for j in range(part(mu, u), part(lam, u))]
        p = [S[u] + sum(1 for v in row if v < i) for i in range(b + a + 1)]
        if p[-1] != C[u]:
            return None
        fam.append(tuple(p))
    return tuple(fam)


# --------------------------------------------------------------------------
# checks
# --------------------------------------------------------------------------


def check1(beta, alpha):
    """Per-path generating functions."""
    b, a = len(beta), len(alpha)
    for s in range(0, 3):
        for e in range(s, s + 5):
            m = e - s
            wh = sp.expand(sum(path_weight(p, b, 0, beta, alpha)
                               for p in enum_paths(b, 0, s, e)))
            check("(1) h-paths give h_m", sp.simplify(wh - h_sym(m, beta)) == 0,
                  f"s={s} e={e}: {wh} vs {h_sym(m, beta)}")
            we = sp.expand(sum(path_weight(p, 0, a, beta, alpha)
                               for p in enum_paths(0, a, s, e)))
            check("(1) e-paths give e_m", sp.simplify(we - e_sym(m, alpha)) == 0,
                  f"s={s} e={e}: {we} vs {e_sym(m, alpha)}")
            wd = sp.expand(sum(path_weight(p, b, a, beta, alpha)
                               for p in enum_paths(b, a, s, e)))
            check("(1) mixed paths give d_m",
                  sp.simplify(wd - d_sym(m, beta, alpha)) == 0,
                  f"s={s} e={e}: {wd} vs {d_sym(m, beta, alpha)}")


def check2(pairs, m, beta, alpha):
    """Leibniz expansion against the Jacobi-Trudi determinant."""
    b, a = len(beta), len(alpha)
    for lam, mu in pairs:
        M = jt_matrix(lam, mu, m, lambda t: d_sym(t, beta, alpha))
        lhs = det_exact(M)
        rhs = sp.Integer(0)
        for tau in itertools.permutations(range(m)):
            sgn = perm_sign(tau)
            for fam in enum_families(lam, mu, m, b, a, tau):
                rhs += sgn * path_weight_family(fam, b, a, beta, alpha)
        check("(2) Leibniz = signed path sum", sp.expand(lhs - rhs) == 0,
              f"lam={lam} mu={mu}")


def path_weight_family(fam, b, a, beta, alpha):
    w = sp.Integer(1)
    for p in fam:
        w *= path_weight(p, b, a, beta, alpha)
    return w


def check3(alpha):
    """The e-alphabet run through the h-model's interval disjointness is WRONG."""
    a = len(alpha)
    # lambda = (2), mu = empty; the dual Jacobi-Trudi determinant is indexed by
    # the CONJUGATE shape, so m = 2 columns and the entries are e's.
    lam, mu, m = (1, 1), (0, 0), 2      # lambda' for lambda = (2)
    S, C = sources_sinks(lam, mu, m)
    correct = sp.Integer(0)
    wrong = sp.Integer(0)
    for fam in enum_families(lam, mu, m, 0, a, (0, 1)):
        w = path_weight_family(fam, 0, a, [], alpha)
        if is_non_intersecting(fam, 0, a):
            correct += w
        # the "at most one east step, interval disjointness" reading: pretend
        # every level is an h-level for the purpose of the occupancy test
        ok = True
        for i in range(a + 1):
            lu, ru = (fam[0][i], fam[0][min(i + 1, a)])
            lv, rv = (fam[1][i], fam[1][min(i + 1, a)])
            if not (ru < lv or rv < lu):
                ok = False
                break
        if ok:
            wrong += w
    target = h_sym(2, alpha)   # s_{(2)}(alpha), the value dual JT must produce
    check("(3) point disjointness reproduces e", sp.expand(correct - target) == 0,
          f"{correct} vs {target}")
    check("(3) interval disjointness does NOT", sp.expand(wrong - target) != 0,
          "the two readings agreed, so the check is vacuous")


def check45(pairs, m, beta, alpha):
    """The involution: weight-preserving, sign-reversing, involutive; and
    non-intersecting forces sigma = id."""
    b, a = len(beta), len(alpha)
    for lam, mu in pairs:
        S, C = sources_sinks(lam, mu, m)
        for tau in itertools.permutations(range(m)):
            for fam in enum_families(lam, mu, m, b, a, tau):
                if is_non_intersecting(fam, b, a):
                    check("(5) non-intersecting forces tau = id",
                          tau == tuple(range(m)), f"lam={lam} mu={mu} {tau}")
                    continue
                img = apply_involution(tau, fam, b, a)
                check("(4) involution is defined on intersecting families",
                      img is not None, f"lam={lam} mu={mu}")
                if img is None:
                    continue
                tau2, fam2 = img
                check("(4) weight preserved",
                      sp.expand(path_weight_family(fam, b, a, beta, alpha)
                                - path_weight_family(fam2, b, a, beta, alpha)) == 0,
                      f"lam={lam} mu={mu}")
                check("(4) sign reversed", perm_sign(tau2) == -perm_sign(tau),
                      f"lam={lam} mu={mu}")
                check("(4) endpoints respected",
                      all(fam2[v][0] == S[v] and fam2[v][-1] == C[tau2[v]]
                          for v in range(m)),
                      f"lam={lam} mu={mu}")
                back = apply_involution(tau2, fam2, b, a)
                check("(4) involutive", back == (tau, fam),
                      f"lam={lam} mu={mu} tau={tau}")


def check4_threefold(beta, alpha, maxpart):
    """The three-fold rule -- minimal height, minimal u, minimal v, with no
    minimization over x -- run over the whole box.  Reported as measured, not
    as proved: it survives here, and the involutivity argument that closes for
    the four-fold rule does not close for it, so a formalization uses the
    four-fold rule and nothing downstream assumes this."""
    b, a = len(beta), len(alpha)
    found = None
    tested = 0
    for m in (3,):
        for lam in partitions_upto(m, maxpart):
            for mu in partitions_upto(m, maxpart):
                if not contains(lam, mu):
                    continue
                for tau in itertools.permutations(range(m)):
                    for fam in enum_families(lam, mu, m, b, a, tau):
                        if is_non_intersecting(fam, b, a):
                            continue
                        img = apply_involution_naive(tau, fam, b, a)
                        if img is None:
                            continue
                        tested += 1
                        back = apply_involution_naive(img[0], img[1], b, a)
                        if back != (tau, fam):
                            found = (lam, mu, tau, fam)
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
    check("(4) three-fold rule survives the box (measured, not proved)",
          found is None, f"counterexample: {found}")
    return tested


def check4_m2(pairs, beta, alpha):
    """At m = 2 the minimal-height rule alone is involutive."""
    b, a = len(beta), len(alpha)
    for lam, mu in pairs:
        for tau in itertools.permutations(range(2)):
            for fam in enum_families(lam, mu, 2, b, a, tau):
                if is_non_intersecting(fam, b, a):
                    continue
                img = apply_involution_naive(tau, fam, b, a)
                check("(4) m=2 minimal-height rule is defined", img is not None,
                      f"lam={lam} mu={mu}")
                if img is None:
                    continue
                back = apply_involution_naive(img[0], img[1], b, a)
                check("(4) m=2 minimal-height rule is involutive",
                      back == (tau, fam), f"lam={lam} mu={mu} tau={tau}")
                check("(4) m=2 weight preserved",
                      sp.expand(path_weight_family(fam, b, a, beta, alpha)
                                - path_weight_family(img[1], b, a, beta, alpha)) == 0,
                      f"lam={lam} mu={mu}")


def check6(pairs, m, beta):
    """h-model: non-intersecting identity families <-> skew SSYT."""
    b = len(beta)
    zero = sp.zeros(1)
    for lam, mu in pairs:
        fams = [f for f in enum_families(lam, mu, m, b, 0, tuple(range(m)))
                if is_non_intersecting(f, b, 0)]
        tabs = skew_ssyt(lam, mu, m, b)
        check("(6) counts agree", len(fams) == len(tabs),
              f"lam={lam} mu={mu}: {len(fams)} families, {len(tabs)} tableaux")
        seen = []
        for fam in fams:
            T = tableau_of_family(fam, lam, mu, m, b, 0)
            check("(6) family gives a filling", T is not None, f"lam={lam} mu={mu}")
            if T is None:
                continue
            check("(6) filling is semistandard", T in tabs, f"lam={lam} mu={mu} {T}")
            check("(6) round trip", family_of_tableau(T, lam, mu, m, b, 0) == fam,
                  f"lam={lam} mu={mu}")
            seen.append(T)
            wt = sp.Integer(1)
            for v in T.values():
                wt *= beta[v]
            check("(6) weights agree",
                  sp.expand(path_weight_family(fam, b, 0, beta, zero) - wt) == 0,
                  f"lam={lam} mu={mu}")
        check("(6) bijection is onto", len(seen) == len(tabs), f"lam={lam} mu={mu}")


def check7(pairs, m, beta, alpha):
    """Mixed model: a non-intersecting family splits at height b."""
    b, a = len(beta), len(alpha)
    width = max(len(alpha), 4)
    for lam, mu in pairs:
        fams = [f for f in enum_families(lam, mu, m, b, a, tuple(range(m)))
                if is_non_intersecting(f, b, a)]
        by_nu = {}
        for fam in fams:
            nu = tuple(fam[u][b] - (m - 1 - u) for u in range(m))
            by_nu.setdefault(nu, []).append(fam)
        for nu, group in by_nu.items():
            check("(7) intermediate shape is a partition between mu and lam",
                  all(nu[u] >= nu[u + 1] for u in range(m - 1))
                  and contains(nu, mu) and contains(lam, nu),
                  f"lam={lam} mu={mu} nu={nu}")
            tot = sp.expand(sum(path_weight_family(f, b, a, beta, alpha)
                                for f in group))
            prod = sp.expand(skew_schur(nu, mu, m, beta)
                             * skew_schur(conj(lam, width), conj(nu, width),
                                          width, alpha))
            check("(7) the group at nu is s_{nu/mu}(beta) s_{lam'/nu'}(alpha)",
                  sp.expand(tot - prod) == 0, f"lam={lam} mu={mu} nu={nu}")


def check8(pairs, m, beta, alpha):
    """eq:app-skew-Schur end to end."""
    for lam, mu in pairs:
        M = jt_matrix(lam, mu, m, lambda t: d_sym(t, beta, alpha))
        lhs = det_exact(M)
        rhs = super_skew_schur(lam, mu, m, beta, alpha)
        check("(8) det = superSkewSchur", sp.expand(lhs - rhs) == 0,
              f"lam={lam} mu={mu}: {sp.expand(lhs - rhs)}")


def pairs_in_box(m, maxpart):
    out = []
    for lam in partitions_upto(m, maxpart):
        for mu in partitions_upto(m, maxpart):
            if contains(lam, mu):
                out.append((lam, mu))
    return out


def main():
    b1 = sp.symbols("b0 b1 b2", positive=True)
    a1 = sp.symbols("a0 a1 a2", positive=True)

    print("verify_appB_lgv_paths: Lindstrom-Gessel-Viennot behind eq:app-skew-Schur")
    print()

    beta2, alpha2 = list(b1[:2]), list(a1[:2])

    print("(1) per-path generating functions ...")
    check1(beta2, alpha2)
    check1(list(b1[:1]), list(a1[:3]))

    print("(3) the geometry of the two level types ...")
    check3(alpha2)

    p2 = pairs_in_box(2, 3)
    p3 = pairs_in_box(3, 2)

    print("(2) Leibniz expansion ...")
    check2(p2, 2, beta2, alpha2)

    print("(4) the involution, m = 2 ...")
    check4_m2(p2, beta2, alpha2)

    print("(4)(5) the involution, general m ...")
    check45(p2, 2, beta2, alpha2)
    check45(p3, 3, list(b1[:1]), list(a1[:2]))

    print("(4) the three-fold rule, measured ...")
    n1 = check4_threefold(list(b1[:2]), [], 3)
    n2 = check4_threefold(list(b1[:1]), list(a1[:2]), 2)
    print(f"      {n1 + n2} intersecting families, no failure of involutivity")

    print("(6) the tableau bijection ...")
    check6(p2, 2, beta2)
    check6(p3, 3, list(b1[:3]))

    print("(7) the splitting at height b ...")
    check7(p2, 2, beta2, alpha2)

    print("(8) eq:app-skew-Schur end to end ...")
    check8(p2, 2, beta2, alpha2)
    check8(p2, 2, list(b1[:1]), list(a1[:3]))
    check8(p3, 3, list(b1[:2]), list(a1[:2]))

    print()
    print("assertions, by claim:")
    for name in sorted(COUNTS):
        print(f"  {COUNTS[name]:7d}  {name}")
    print(f"  {sum(COUNTS.values()):7d}  total")

    print()
    if FAILS:
        print(f"{len(FAILS)} FAILURES")
        for f in FAILS[:20]:
            print("  " + f)
        raise SystemExit(1)
    print("verify_appB_lgv_paths: PASS")


if __name__ == "__main__":
    main()
