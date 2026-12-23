#!/usr/bin/env python3
r"""Paper appendix B (Rational endpoint-order combinatorics) -- eq:app-skew-Schur
(skew Jacobi-Trudi), eq:app-lambda-mu, eq:app-IJ, eq:app-DeltaC.

scripts/verify_appB_super_branching.py already checks eq:app-skew-Schur at the
level of PARTITIONS: that the branching sum eq:app-super-branching reproduces
det[h_{lambda_i - mu_j - i + j}] for a pair of partitions supplied by hand.  What
it does not touch is the *index-set* side: the paper never hands over lambda and
mu, it builds them from I_C and J_C by eq:app-lambda-mu, and the Lean
development builds them a third way -- `betaDiagram I L`, a below-count filter
that never sorts I.  Three constructions have to agree before the Jacobi-Trudi
identity can be stated in Lean at all, and this script is where that is settled.

The objects below are transcriptions of the Lean definitions in
EdreiClass/SuperSchur.lean and EdreiClass/JacobiTrudi.lean, not of the paper's
prose, so that a disagreement shows up here rather than as a Lean statement that
compiles and means the wrong thing.

Checks:

  (1) The below-count dictionary.  For I a finite set of naturals with 0-indexed
      increasing enumeration i_0 < ... < i_{m-1},

          v < belowCount(I, y)   <=>   i_v < y,

      which is the one fact that turns every sorted-enumeration statement of the
      appendix into a below-count statement.  Lean `lt_belowCount_iff`.

  (2) Row lengths of the Lean shape.  `betaDiagram I L` has

          rowLen(v) = L + v + 1 - i_v          (v < |I|),

      which is eq:app-lambda-mu's lambda_u = L - i_u + u read 0-indexed, and 0
      for v >= |I|.  Also that `betaDiagram I L` is a genuine Young diagram and
      that betaDiagram(J, L-k) <= betaDiagram(I, L) for J = tailSet(n,k,I).
      Lean `rowLen_betaDiagram`.

  (3) The Jacobi-Trudi index.  With lambda = betaDiagram(I, L) and
      mu = betaDiagram(tailSet(n,k,I), L-k),

          lambda_u - mu_v - u + v = k + j_v - i_u,

      so the Jacobi-Trudi matrix of the shape pair IS the Toeplitz matrix
      [d_{k + j_v - i_u}] of eq:app-DeltaC, entry for entry.  This is what makes
      eq:app-skew-Schur a statement about the paper's own minor.  Lean
      `rowLen_betaDiagram_add`, `toeplitzMinor_eq_jacobiTrudiDet`.

  (4) tailSet is J_C.  `tailSet(n,k,I_C) = J_C` on the complement sets of
      eq:app-IJ, and |J_C| = |I_C|.  Lean `tailSet_compl`, `card_tailSet`.

  (5) eq:app-skew-Schur itself, on the Lean shapes:

          Delta_C = det[d_{k+j-i}] = s_{lambda/mu}(rho_D)
                  = superSkewSchur(betaDiagram(I,L), betaDiagram(J,L-k), b, a)

      over every C at several (n, k, a, b), with rho_D the two-alphabet
      specialization h_m(rho_D) = d_m.  This is the identity the Lean file takes
      as a hypothesis; it is checked here so the hypothesis is known true rather
      than merely plausible.

  (6) The specialization.  d_m = sum_{p+q=m} h_p(beta) e_q(alpha) agrees with the
      coefficient of z^m in prod(1 + alpha_i z) / prod(1 - beta_j z).  Lean
      defines the left-hand side as `superHom`; the agreement with the symbol is
      checked here only, and enters Lean as the hypothesis `hd` of
      `jacobiTrudiDet_eq_superSkewSchur_of_le_one`.

  (7) Rung 1 -- one row and one column.  For a single row,

          skewSchur(rect(1,l), rect(1,m), b, beta) = h_{l-m}(beta),

      and for a single column,

          skewSchur(rect(l,1), rect(t,1), a, alpha) = e_{l-t}(alpha),

      with h and e the sums over weakly increasing words and over subsets.
      Lean `skewSchur_rect_row`, `skewSchur_rect_col`.

  (8) Rung 2 -- the one-row super case.  The interval youngIcc(rect(1,m),
      rect(1,l)) consists exactly of the one-row diagrams rect(1,t) for
      m <= t <= l, and

          superSkewSchur(rect(1,l), rect(1,m), b, a, beta, alpha)
              = sum_{p+q=l-m} h_p(beta) e_q(alpha) = d_{l-m}.

      This is the 1x1 case of eq:app-skew-Schur.  Lean
      `superSkewSchur_rect_row`.

  (9) The m = 1 instance end to end.  At |I_C| = 1 the minor is the single
      coefficient d_{k+j-i} and the shapes are single rows, so (7)+(8) close
      eq:app-skew-Schur with no determinant identity assumed.  Lean
      `toeplitzMinor_eq_superSkewSchur_of_card_le_one`.

 (10) Translation invariance, which is how (7) is proved.  If lam'/mu' is
      lam/mu shifted by (di, dj) -- that is, (i,j) in lam'/mu' exactly when
      (i+di, j+dj) is in lam/mu -- and every cell of lam/mu lies at row >= di
      and column >= dj, then the two generating functions agree.  The row and
      column conditions of a skew tableau see only the cells, so a shift changes
      nothing.  Lean `skewSchur_translate`.

 (11) The h and e factors are recognizable.  h_p in one variable is a power,
      e_a in a variables is the full product, e_q in fewer than q variables
      vanishes, and h_0 = e_0 = superHom(_,_,0) = 1.  Lean `completeHom_one_var`,
      `elemHom_full`, `elemHom_eq_zero_of_lt`, `completeHom_zero`, `elemHom_zero`,
      `superHom_zero`.

Everything is exact rational arithmetic.
"""

import itertools
from fractions import Fraction

# ---------------------------------------------------------------------------
# Young diagrams, as frozensets of cells, plus the partition reading
# ---------------------------------------------------------------------------


def cells_of_partition(part):
    """Cells of the Young diagram of a partition, as a frozenset of (row, col)."""
    return frozenset((i, j) for i, p in enumerate(part) for j in range(p))


def row_len(cells, i):
    return sum(1 for (r, c) in cells if r == i)


def col_len(cells, j):
    return sum(1 for (r, c) in cells if c == j)


def partition_of_cells(cells):
    if not cells:
        return ()
    nrows = max(r for (r, _) in cells) + 1
    return tuple(row_len(cells, i) for i in range(nrows))


def transpose_cells(cells):
    return frozenset((c, r) for (r, c) in cells)


def is_young(cells):
    """A Young diagram is a lower set for the product order on N x N."""
    for (i, j) in cells:
        for (i2, j2) in itertools.product(range(i + 1), range(j + 1)):
            if (i2, j2) not in cells:
                return False
    return True


def rect(n, k):
    """Lean `rect n k`: n rows of length k."""
    return frozenset(itertools.product(range(n), range(k)))


# ---------------------------------------------------------------------------
# Lean's index-set constructions, transcribed
# ---------------------------------------------------------------------------


def natsub(a, b):
    """Truncated subtraction, which is what Lean's `-` on Nat means."""
    return a - b if a > b else 0


def below_count(I, y):
    """Lean `belowCount I y`."""
    return sum(1 for x in I if x < y)


def tail_set(n, k, I):
    """Lean `tailSet n k I`."""
    return frozenset({x - k for x in I if x >= k} | set(range(natsub(n, k), n)))


def beta_diagram(I, L):
    """Lean `betaDiagram I L`, as the filter over the bounding box."""
    m = len(I)
    return frozenset(
        (v, j)
        for v in range(m)
        for j in range(L + m + 1)
        if v < below_count(I, natsub(L + v + 1, j))
    )


# ---------------------------------------------------------------------------
# Skew semistandard tableaux and the generating functions
# ---------------------------------------------------------------------------


def skew_cells(lam, mu):
    return frozenset(lam - mu)


def skew_ssyt(lam, mu, n):
    """All fillings of lam/mu by {0,...,n-1}, weakly increasing along rows of the
    skew shape and strictly increasing down its columns.  Yields dicts."""
    cells = sorted(skew_cells(lam, mu))
    out = []

    def rec(idx, filling):
        if idx == len(cells):
            out.append(dict(filling))
            return
        (i, j) = cells[idx]
        lo = 0
        if (i, j - 1) in filling:
            lo = max(lo, filling[(i, j - 1)])
        if (i - 1, j) in filling:
            lo = max(lo, filling[(i - 1, j)] + 1)
        for val in range(lo, n):
            filling[(i, j)] = val
            rec(idx + 1, filling)
            del filling[(i, j)]

    rec(0, {})
    return out


def skew_schur(lam, mu, n, x):
    """Lean `skewSchur lam mu n x`."""
    total = Fraction(0)
    for T in skew_ssyt(lam, mu, n):
        term = Fraction(1)
        for c in skew_cells(lam, mu):
            term *= x[T[c]]
        total += term
    return total


def young_icc(mu, lam):
    """Lean `youngIcc mu lam`: the Young diagrams nu with mu <= nu <= lam."""
    free = sorted(lam - mu)
    out = []
    for r in range(len(free) + 1):
        for extra in itertools.combinations(free, r):
            nu = frozenset(mu | frozenset(extra))
            if is_young(nu):
                out.append(nu)
    return out


def super_skew_schur(lam, mu, b, a, beta, alpha):
    """Lean `superSkewSchur lam mu b a beta alpha`, eq:app-super-branching."""
    total = Fraction(0)
    lamT = transpose_cells(lam)
    for nu in young_icc(mu, lam):
        total += skew_schur(nu, mu, b, beta) * skew_schur(
            lamT, transpose_cells(nu), a, alpha
        )
    return total


# ---------------------------------------------------------------------------
# The two alphabets: h, e, and the specialization rho_D
# ---------------------------------------------------------------------------


def complete_hom(b, p, beta):
    """h_p(beta_0,...,beta_{b-1}): sum over weakly increasing words of length p."""
    if p == 0:
        return Fraction(1)
    if b == 0:
        return Fraction(0)
    total = Fraction(0)
    for word in itertools.combinations_with_replacement(range(b), p):
        term = Fraction(1)
        for w in word:
            term *= beta[w]
        total += term
    return total


def elem_hom(a, q, alpha):
    """e_q(alpha_0,...,alpha_{a-1}): sum over q-subsets."""
    total = Fraction(0)
    for S in itertools.combinations(range(a), q):
        term = Fraction(1)
        for s in S:
            term *= alpha[s]
        total += term
    return total


def super_hom(b, a, m, beta, alpha):
    """h_m(rho_D) = sum_{p+q=m} h_p(beta) e_q(alpha)."""
    return sum(
        (complete_hom(b, p, beta) * elem_hom(a, m - p, alpha) for p in range(m + 1)),
        Fraction(0),
    )


def symbol_coeffs(beta, alpha, N):
    """[z^m] prod(1 + alpha_i z) / prod(1 - beta_j z), for m <= N."""
    num = [Fraction(0)] * (N + 1)
    num[0] = Fraction(1)
    for al in alpha:
        new = [Fraction(0)] * (N + 1)
        for m in range(N + 1):
            new[m] = num[m] + (al * num[m - 1] if m >= 1 else Fraction(0))
        num = new
    for be in beta:
        # multiply by 1/(1 - be z): running partial sums with ratio be
        new = [Fraction(0)] * (N + 1)
        acc = Fraction(0)
        for m in range(N + 1):
            acc = acc * be + num[m]
            new[m] = acc
        num = new
    return num


# ---------------------------------------------------------------------------
# The Toeplitz minor eq:app-DeltaC and the Jacobi-Trudi determinant
# ---------------------------------------------------------------------------


def det(M):
    """Exact determinant by fraction-free-free cofactor expansion (small sizes)."""
    n = len(M)
    if n == 0:
        return Fraction(1)
    total = Fraction(0)
    for perm in itertools.permutations(range(n)):
        sign = 1
        seen = list(perm)
        # parity of the permutation
        visited = [False] * n
        for s in range(n):
            if visited[s]:
                continue
            length = 0
            t = s
            while not visited[t]:
                visited[t] = True
                t = seen[t]
                length += 1
            if length % 2 == 0:
                sign = -sign
        term = Fraction(1)
        for i in range(n):
            term *= M[i][perm[i]]
        total += sign * term
    return total


def coeff(d, idx):
    """d extended by zero to negative indices."""
    if idx < 0 or idx >= len(d):
        return Fraction(0)
    return d[idx]


def toeplitz_minor(d, k, I, J):
    """eq:app-DeltaC: det[d_{k + j_v - i_u}], rows and columns increasing."""
    Is = sorted(I)
    Js = sorted(J)
    assert len(Is) == len(Js)
    M = [[coeff(d, k + j - i) for j in Js] for i in Is]
    return det(M)


def jt_matrix(d, lam_parts, mu_parts):
    """det[h_{lambda_u - mu_v - u + v}], 1-indexed as the paper writes it."""
    m = len(lam_parts)
    assert len(mu_parts) == m
    return [
        [coeff(d, lam_parts[u] - mu_parts[v] - (u + 1) + (v + 1)) for v in range(m)]
        for u in range(m)
    ]


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

FAILS = []
COUNTS = {}


def check(name, cond, detail=""):
    COUNTS[name] = COUNTS.get(name, 0) + 1
    if not cond:
        FAILS.append(f"{name}: {detail}")
        print(f"  FAIL  {name}  {detail}")
    return cond


def index_sets(n, k):
    """The pairs (I_C, J_C) of eq:app-IJ over all C."""
    out = []
    base = list(range(natsub(n, k)))
    for r in range(len(base) + 1):
        for C in itertools.combinations(base, r):
            C = frozenset(C)
            I = frozenset(set(range(n)) - {c + k for c in C})
            J = frozenset(set(range(n)) - set(C))
            out.append((C, I, J))
    return out


def check_below_count_dictionary():
    print("(1) below-count dictionary  v < belowCount(I,y) <=> i_v < y")
    ok = True
    for n in range(1, 8):
        for r in range(0, n + 1):
            for I in itertools.combinations(range(n), r):
                I = frozenset(I)
                Is = sorted(I)
                for y in range(0, n + 3):
                    for v in range(len(Is)):
                        lhs = v < below_count(I, y)
                        rhs = Is[v] < y
                        ok &= check(
                            "below-count dictionary",
                            lhs == rhs,
                            f"I={Is} y={y} v={v}",
                        )
    print("      ok" if ok else "      FAILED")
    return ok


def check_row_lens():
    print("(2) rowLen(betaDiagram I L) = L + v + 1 - i_v, and Young/containment")
    ok = True
    for n in range(1, 7):
        for k in range(0, n + 1):
            L = n + k
            Lk = n
            for (_C, I, J) in index_sets(n, k):
                Is = sorted(I)
                bd = beta_diagram(I, L)
                ok &= check("betaDiagram is Young", is_young(bd), f"I={Is} L={L}")
                for v in range(len(Is) + 2):
                    got = row_len(bd, v)
                    want = (L + v + 1 - Is[v]) if v < len(Is) else 0
                    ok &= check(
                        "rowLen formula",
                        got == want,
                        f"I={Is} L={L} v={v} got={got} want={want}",
                    )
                # eq:app-lambda-mu, 1-indexed, is the same list
                lam_paper = tuple(L - Is[u] + (u + 1) for u in range(len(Is)))
                ok &= check(
                    "lambda = eq:app-lambda-mu",
                    partition_of_cells(bd) == lam_paper,
                    f"I={Is} L={L} {partition_of_cells(bd)} vs {lam_paper}",
                )
                # mu, from the column set at offset Lk
                Jt = tail_set(n, k, I)
                ok &= check(
                    "tailSet = J_C", Jt == J, f"n={n} k={k} I={Is} {sorted(Jt)} vs {sorted(J)}"
                )
                Js = sorted(Jt)
                bdm = beta_diagram(Jt, Lk)
                mu_paper = tuple(Lk - Js[v] + (v + 1) for v in range(len(Js)))
                ok &= check(
                    "mu = eq:app-lambda-mu",
                    partition_of_cells(bdm) == mu_paper,
                    f"J={Js} Lk={Lk}",
                )
                ok &= check(
                    "mu subseteq lambda", bdm <= bd, f"n={n} k={k} I={Is}"
                )
                ok &= check("|J| = |I|", len(Jt) == len(I), f"n={n} k={k} I={Is}")
    print("      ok" if ok else "      FAILED")
    return ok


def check_jt_index():
    print("(3) Jacobi-Trudi index  lambda_u - mu_v - u + v = k + j_v - i_u")
    ok = True
    for n in range(1, 7):
        for k in range(0, n + 1):
            L, Lk = n + k, n
            for (_C, I, _J) in index_sets(n, k):
                Is = sorted(I)
                Js = sorted(tail_set(n, k, I))
                lam = partition_of_cells(beta_diagram(I, L))
                mu = partition_of_cells(beta_diagram(tail_set(n, k, I), Lk))
                m = len(Is)
                mu = tuple(list(mu) + [0] * (m - len(mu)))
                for u in range(m):
                    for v in range(m):
                        lhs = lam[u] - mu[v] - (u + 1) + (v + 1)
                        rhs = k + Js[v] - Is[u]
                        ok &= check(
                            "JT index",
                            lhs == rhs,
                            f"n={n} k={k} I={Is} u={u} v={v} {lhs} vs {rhs}",
                        )
    print("      ok" if ok else "      FAILED")
    return ok


def check_specialization(beta, alpha, N):
    print("(6) d_m = sum_{p+q=m} h_p(beta) e_q(alpha) = [z^m] prod(1+az)/prod(1-bz)")
    b, a = len(beta), len(alpha)
    d = symbol_coeffs(beta, alpha, N)
    ok = True
    for m in range(N + 1):
        ok &= check(
            "specialization",
            super_hom(b, a, m, beta, alpha) == d[m],
            f"m={m} {super_hom(b,a,m,beta,alpha)} vs {d[m]}",
        )
    print("      ok" if ok else "      FAILED")
    return ok, d


def check_rows_and_columns(beta, alpha):
    print("(7) rung 1: one-row skewSchur = h, one-column skewSchur = e")
    b, a = len(beta), len(alpha)
    ok = True
    for l in range(0, 5):
        for m in range(0, l + 1):
            got = skew_schur(rect(1, l), rect(1, m), b, beta)
            want = complete_hom(b, l - m, beta)
            ok &= check("one-row = h", got == want, f"l={l} m={m} {got} vs {want}")
        for t in range(0, l + 1):
            got = skew_schur(rect(l, 1), rect(t, 1), a, alpha)
            want = elem_hom(a, l - t, alpha)
            ok &= check("one-column = e", got == want, f"l={l} t={t} {got} vs {want}")
        ok &= check(
            "transpose of a row is a column",
            transpose_cells(rect(1, l)) == rect(l, 1),
            f"l={l}",
        )
    print("      ok" if ok else "      FAILED")
    return ok


def check_super_row(beta, alpha, d):
    print("(8) rung 2: youngIcc of two rows is rows, and superSkewSchur = d_{l-m}")
    b, a = len(beta), len(alpha)
    ok = True
    for l in range(0, 5):
        for m in range(0, l + 1):
            icc = young_icc(rect(1, m), rect(1, l))
            want_icc = {rect(1, t) for t in range(m, l + 1)}
            ok &= check(
                "youngIcc of one-row shapes",
                set(icc) == want_icc and len(icc) == len(want_icc),
                f"l={l} m={m}",
            )
            got = super_skew_schur(rect(1, l), rect(1, m), b, a, beta, alpha)
            want = super_hom(b, a, l - m, beta, alpha)
            ok &= check(
                "superSkewSchur of one row",
                got == want and want == d[l - m],
                f"l={l} m={m} {got} vs {want}",
            )
    print("      ok" if ok else "      FAILED")
    return ok


def check_skew_schur_identity(beta, alpha, d, cases):
    print("(5) eq:app-skew-Schur on the Lean shapes: Delta_C = superSkewSchur")
    b, a = len(beta), len(alpha)
    ok = True
    for (n, k) in cases:
        L, Lk = n + k, n
        for (C, I, J) in index_sets(n, k):
            Is, Js = sorted(I), sorted(tail_set(n, k, I))
            lam_cells = beta_diagram(I, L)
            mu_cells = beta_diagram(tail_set(n, k, I), Lk)
            lam = partition_of_cells(lam_cells)
            mu = list(partition_of_cells(mu_cells))
            mu += [0] * (len(lam) - len(mu))
            delta = toeplitz_minor(d, k, I, tail_set(n, k, I))
            jt = det(jt_matrix(d, lam, tuple(mu)))
            sss = super_skew_schur(lam_cells, mu_cells, b, a, beta, alpha)
            ok &= check(
                "Delta_C = JT determinant",
                delta == jt,
                f"n={n} k={k} C={sorted(C)} {delta} vs {jt}",
            )
            ok &= check(
                "JT determinant = branching sum (eq:app-skew-Schur)",
                jt == sss,
                f"n={n} k={k} C={sorted(C)} I={Is} J={Js} {jt} vs {sss}",
            )
    print("      ok" if ok else "      FAILED")
    return ok


def check_card_one(beta, alpha, d):
    print("(9) the |I| = 1 instance of eq:app-skew-Schur, closed by (7)+(8)")
    b, a = len(beta), len(alpha)
    ok = True
    for n in range(1, 6):
        for k in range(0, min(n, 2) + 1):
            L, Lk = n + k, n
            for i in range(n):
                I = frozenset({i})
                if any(x not in I for x in range(k)):
                    continue
                J = tail_set(n, k, I)
                if len(J) != 1:
                    continue
                j = sorted(J)[0]
                lam_cells = beta_diagram(I, L)
                mu_cells = beta_diagram(J, Lk)
                lam = partition_of_cells(lam_cells)
                mu = partition_of_cells(mu_cells)
                ok &= check(
                    "shapes are single rows",
                    lam_cells == rect(1, lam[0]) and mu_cells == rect(1, mu[0]),
                    f"n={n} k={k} i={i}",
                )
                ok &= check(
                    "row difference is the Toeplitz index",
                    lam[0] - mu[0] == k + j - i,
                    f"n={n} k={k} i={i} j={j} {lam[0]-mu[0]} vs {k+j-i}",
                )
                delta = toeplitz_minor(d, k, I, J)
                sss = super_skew_schur(lam_cells, mu_cells, b, a, beta, alpha)
                ok &= check(
                    "Delta = superSkewSchur at |I| = 1",
                    delta == sss and delta == coeff(d, k + j - i),
                    f"n={n} k={k} i={i} j={j} {delta} vs {sss}",
                )
    print("      ok" if ok else "      FAILED")
    return ok


def small_partitions(max_rows, max_part):
    """Weakly decreasing tuples of length <= max_rows with entries <= max_part."""
    out = []
    for r in range(max_rows + 1):
        for parts in itertools.product(range(1, max_part + 1), repeat=r):
            if all(parts[i] >= parts[i + 1] for i in range(r - 1)):
                out.append(parts)
    return out


def shape_pairs(max_rows, max_part, max_cells):
    """Pairs (lam, mu) of cell sets with mu contained in lam and a small skew
    shape, as the Lean lemmas' `mu <= lam`."""
    parts = small_partitions(max_rows, max_part)
    shapes = [cells_of_partition(p) for p in parts]
    out = []
    for lam in shapes:
        for mu in shapes:
            if mu <= lam and len(lam - mu) <= max_cells:
                out.append((lam, mu))
    return out


def check_translation(beta):
    print("(10) skewSchur is invariant under translating the skew shape")
    b = len(beta)
    pairs = shape_pairs(3, 3, 5)
    ok = True
    tested = 0
    for (lam, mu) in pairs:
        cells = skew_cells(lam, mu)
        for (di, dj) in itertools.product(range(3), repeat=2):
            if di == 0 and dj == 0:
                continue
            if not all(i >= di and j >= dj for (i, j) in cells):
                continue
            shifted = frozenset((i - di, j - dj) for (i, j) in cells)
            for (lam2, mu2) in pairs:
                if skew_cells(lam2, mu2) != shifted:
                    continue
                tested += 1
                ok &= check(
                    "skewSchur_translate",
                    skew_schur(lam, mu, b, beta) == skew_schur(lam2, mu2, b, beta),
                    f"lam={sorted(lam)} mu={sorted(mu)} d=({di},{dj})",
                )
    ok &= check("translation instances exist", tested > 0, f"tested={tested}")
    print("      ok" if ok else "      FAILED")
    return ok


def check_hom_witnesses(beta, alpha):
    print("(11) h and e are the polynomials they are named for")
    b, a = len(beta), len(alpha)
    ok = True
    for p in range(6):
        ok &= check(
            "completeHom_one_var",
            complete_hom(1, p, beta) == beta[0] ** p,
            f"p={p}",
        )
    prod_alpha = Fraction(1)
    for al in alpha:
        prod_alpha *= al
    ok &= check("elemHom_full", elem_hom(a, a, alpha) == prod_alpha, f"a={a}")
    for q in range(a + 1, a + 4):
        ok &= check(
            "elemHom_eq_zero_of_lt", elem_hom(a, q, alpha) == 0, f"a={a} q={q}"
        )
    ok &= check("completeHom_zero", complete_hom(b, 0, beta) == 1, "")
    ok &= check("elemHom_zero", elem_hom(a, 0, alpha) == 1, "")
    ok &= check("superHom_zero", super_hom(b, a, 0, beta, alpha) == 1, "")
    empty = frozenset()
    ok &= check(
        "superSkewSchur_bot_bot",
        super_skew_schur(empty, empty, b, a, beta, alpha) == 1,
        "",
    )
    print("      ok" if ok else "      FAILED")
    return ok


def main():
    print(__doc__.split("Checks:")[0].strip().splitlines()[0])
    print()

    beta = [Fraction(1, 2), Fraction(1, 3)]
    alpha = [Fraction(2, 5), Fraction(1, 7), Fraction(3, 4)]
    N = 24

    check_below_count_dictionary()
    check_row_lens()
    check_jt_index()
    _, d = check_specialization(beta, alpha, N)
    check_rows_and_columns(beta, alpha)
    check_super_row(beta, alpha, d)
    check_card_one(beta, alpha, d)
    check_translation(beta)
    check_hom_witnesses(beta, alpha)

    cases = [(n, k) for n in range(1, 8) for k in range(0, n + 1) if k * n <= 14]
    check_skew_schur_identity(beta, alpha, d, cases)

    # a second alphabet, with b > a, so the hook criterion bites the other way
    beta2 = [Fraction(1, 3), Fraction(2, 7), Fraction(1, 5)]
    alpha2 = [Fraction(3, 5)]
    d2 = symbol_coeffs(beta2, alpha2, N)
    check_skew_schur_identity(beta2, alpha2, d2, cases)

    # and a one-sided alphabet each way, where a whole branch of the sum collapses
    beta3, alpha3 = [Fraction(2, 3)], []
    check_skew_schur_identity(
        beta3, alpha3, symbol_coeffs(beta3, alpha3, N), cases
    )
    beta4, alpha4 = [], [Fraction(4, 9), Fraction(1, 2)]
    check_skew_schur_identity(
        beta4, alpha4, symbol_coeffs(beta4, alpha4, N), cases
    )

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
    print("verify_appB_lean_jacobi_trudi: PASS")


if __name__ == "__main__":
    main()
