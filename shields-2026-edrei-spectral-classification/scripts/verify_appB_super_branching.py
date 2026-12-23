#!/usr/bin/env python3
r"""Paper appendix B (Rational endpoint-order combinatorics) -- lem:app-skew-hook,
eq:app-super-branching, eq:app-skew-Schur; and paper section 3 -- eq:hook-criterion.

scripts/verify_appB_skew_hook_criterion.py checks the criterion at the level of
INDEX SETS: that Karlin's replacement (REP) j_{m-b}+b-a <= i_m and the skew form
(SKEW) lambda_{u+b}-mu_u <= a agree, and that both agree with the actual Toeplitz
minor.  It never builds a tableau.

This script checks the TABLEAU-LEVEL objects that the Lean development
EdreiClass/SuperSchur.lean defines and reasons about, so that every Lean
statement has a finite combinatorial witness behind it:

  (1) skew SSYT positivity: s_{lambda/mu}(x_0..x_{n-1}) > 0 for positive x
      exactly when every column of lambda/mu has height at most n.  This is the
      a = 0 row of eq:app-skew-hook-criterion, and the Lean `skewSchur_pos_iff`.
  (2) conjugation: the column heights of lambda'/nu' are the row lengths of
      lambda/nu, so the second factor of eq:app-super-branching is killed exactly
      by a row of lambda/nu longer than a.  Lean `skewColLen_transpose`.
  (3) the branching sum eq:app-super-branching reproduces the skew Jacobi-Trudi
      determinant det[h_{lambda_i - mu_j - i + j}] built from the coefficients of
      prod(1 + alpha z) / prod(1 - beta z).  This is eq:app-skew-Schur, and it is
      what licenses DEFINING the two-alphabet function by the branching sum, as
      the Lean file does.
  (4) the criterion itself: branching sum > 0 <=> no (b+1)-row-by-(a+1)-column
      rectangle inside lambda/mu <=> lambda_{u+b} <= mu_u + a for all u.  The
      rectangle form is the Lean `NoBigRect`.
  (5) the paper's explicit intermediate shape nu_u = max(mu_u, lambda_u - a) is a
      genuine witness: mu <= nu <= lambda, every column of nu/mu has height at
      most b, and every row of lambda/nu has length at most a.  The Lean witness
      is nu = mu sup dropCols(lambda, a), which is the same partition; that
      identity is checked too.
  (6) the Lean positivity witness tableau T(i,j) = i - mu'_j is a valid skew SSYT
      and has all entries < n exactly when every column height is at most n.
      Lean `skewHighestWeight`.
  (7) the degenerate alphabets: at a = 0 the branching sum collapses to
      s_{lambda/mu}(beta), at b = 0 to s_{lambda'/mu'}(alpha).  Lean
      `superSkewSchur_zero_odd` / `superSkewSchur_zero_even`.

Note on the paper's phrasing.  eq:app-skew-hook-criterion's forbidden block is
b+1 ROWS by a+1 COLUMNS: lambda_{u+b} - mu_u > a puts a+1 common columns into the
b+1 rows u..u+b.  Check (4) below tests exactly that orientation.
"""

import itertools
from fractions import Fraction


# --------------------------------------------------------------------------
# partitions
# --------------------------------------------------------------------------

def trim(p):
    """Drop trailing zeros."""
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def part(p, u):
    """p_u with 0-based u, zero past the end."""
    return p[u] if u < len(p) else 0


def is_partition(p):
    return all(p[i] >= p[i + 1] for i in range(len(p) - 1)) and all(v >= 0 for v in p)


def conj(p):
    """Conjugate partition: conj(p)_j = #{i : p_i > j}."""
    if not p:
        return ()
    return tuple(sum(1 for v in p if v > j) for j in range(p[0]))


def contains(lam, mu):
    """mu subset lam."""
    return all(part(mu, u) <= part(lam, u) for u in range(max(len(lam), len(mu))))


def partitions_upto(maxrows, maxpart):
    """All partitions with at most maxrows parts, each at most maxpart."""
    out = []

    def rec(prefix, remaining, cap):
        out.append(trim(prefix))
        if remaining == 0:
            return
        for v in range(1, cap + 1):
            rec(prefix + [v], remaining - 1, v)

    rec([], maxrows, maxpart)
    return sorted(set(out))


def interval(mu, lam):
    """All partitions nu with mu subset nu subset lam."""
    n = max(len(lam), len(mu))
    ranges = [range(part(mu, u), part(lam, u) + 1) for u in range(n)]
    out = []
    for cand in itertools.product(*ranges):
        if is_partition(cand):
            out.append(trim(cand))
    return out


# --------------------------------------------------------------------------
# skew shapes and their tableaux
# --------------------------------------------------------------------------

def skew_cells(lam, mu):
    """Cells (i, j) of lam/mu, in row-major reading order."""
    return [(i, j) for i in range(len(lam))
            for j in range(part(mu, i), part(lam, i))]


def skew_col_heights(lam, mu):
    """Height of each column of lam/mu, indexed by column."""
    lc, mc = conj(lam), conj(mu)
    return [max(0, part(lc, j) - part(mc, j)) for j in range(len(lc))]


def skew_row_lengths(lam, mu):
    """Length of each row of lam/mu, indexed by row."""
    return [max(0, part(lam, i) - part(mu, i)) for i in range(len(lam))]


def skew_ssyt(lam, mu, n):
    """All semistandard fillings of lam/mu with entries in {0,...,n-1}.

    Rows weakly increase left to right, columns strictly increase downward,
    both constraints applying only between cells of the skew shape.
    """
    cells = skew_cells(lam, mu)
    mc = conj(mu)
    fill = {}

    def rec(t):
        if t == len(cells):
            yield dict(fill)
            return
        i, j = cells[t]
        lo = 0
        if j > part(mu, i):                       # (i, j-1) is a skew cell
            lo = max(lo, fill[(i, j - 1)])
        if i > part(mc, j):                       # (i-1, j) is a skew cell
            lo = max(lo, fill[(i - 1, j)] + 1)
        for v in range(lo, n):
            fill[(i, j)] = v
            yield from rec(t + 1)
        fill.pop((i, j), None)

    return rec(0)


def skew_schur(lam, mu, x):
    """Generating function of skew SSYT of shape lam/mu in len(x) variables."""
    n = len(x)
    total = Fraction(0)
    for T in skew_ssyt(lam, mu, n):
        term = Fraction(1)
        for c in skew_cells(lam, mu):
            term *= x[T[c]]
        total += term
    return total


# --------------------------------------------------------------------------
# the supersymmetric alphabet: h_m and skew Jacobi-Trudi
# --------------------------------------------------------------------------

def h_coeffs(alphas, betas, N):
    """h_0..h_N of prod(1 + alpha z) / prod(1 - beta z).

    These are the complete supersymmetric functions in the odd variables alpha
    and even variables beta: the d_m of the paper's symbol at gamma = 0.
    """
    c = [Fraction(1)] + [Fraction(0)] * N
    for a in alphas:
        for m in range(N, 0, -1):
            c[m] += a * c[m - 1]
    for b in betas:
        for m in range(1, N + 1):
            c[m] += b * c[m - 1]
    return c


def det(M):
    """Exact determinant by fraction-free-ish Gaussian elimination."""
    n = len(M)
    M = [row[:] for row in M]
    d = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            d = -d
        d *= M[col][col]
        inv = Fraction(1) / M[col][col]
        for r in range(col + 1, n):
            f = M[r][col] * inv
            if f:
                for c2 in range(col, n):
                    M[r][c2] -= f * M[col][c2]
    return d


def jt_skew(lam, mu, h):
    """det[ h_{lam_i - mu_j - i + j} ]_{i,j=0..L-1}, h_m = 0 for m < 0."""
    L = len(lam)
    if L == 0:
        return Fraction(1)
    M = [[(h[part(lam, i) - part(mu, j) - i + j]
           if 0 <= part(lam, i) - part(mu, j) - i + j < len(h) else Fraction(0))
          for j in range(L)] for i in range(L)]
    return det(M)


# --------------------------------------------------------------------------
# the criterion, in its three equivalent forms
# --------------------------------------------------------------------------

def crit_parts(lam, mu, a, b):
    """lambda_{u+b} - mu_u <= a for all u (0-based)."""
    return all(part(lam, u + b) <= part(mu, u) + a
               for u in range(max(len(lam), len(mu)) + 1))


def crit_rect(lam, mu, a, b):
    """No block of b+1 rows by a+1 columns inside lam/mu.

    A block at (i, j) needs (i+b, j+a) in lam and (i, j) outside mu.
    """
    for i in range(len(lam) + 1):
        for j in range(part(lam, 0) + 1):
            if part(lam, i + b) > j + a and part(mu, i) <= j:
                return False
    return True


def nu_explicit(lam, mu, a):
    """The paper's intermediate shape nu_u = max(mu_u, lambda_u - a)."""
    n = max(len(lam), len(mu))
    return trim(tuple(max(part(mu, u), part(lam, u) - a) for u in range(n)))


def nu_lean(lam, mu, a):
    """The Lean witness mu sup dropCols(lambda, a), as a partition."""
    n = max(len(lam), len(mu))
    return trim(tuple(max(part(mu, u), max(0, part(lam, u) - a))
                      for u in range(n)))


def branching(lam, mu, b, a, betas, alphas):
    """eq:app-super-branching, as the Lean file defines the two-alphabet
    function: sum over mu <= nu <= lam of s_{nu/mu}(beta) * s_{lam'/nu'}(alpha)."""
    total = Fraction(0)
    lamc = conj(lam)
    for nu in interval(mu, lam):
        total += skew_schur(nu, mu, betas) * skew_schur(lamc, conj(nu), alphas)
    return total


# --------------------------------------------------------------------------
# checks
# --------------------------------------------------------------------------

def pairs(maxrows, maxpart):
    """All containment pairs mu subset lam within the window."""
    ps = partitions_upto(maxrows, maxpart)
    return [(lam, mu) for lam in ps for mu in ps if contains(lam, mu)]


def check1():
    print("=" * 74)
    print("(1) skew SSYT: s_{lam/mu}(x_0..x_{n-1}) > 0  <=>  every column height")
    print("    of lam/mu is at most n   [Lean skewSchur_pos_iff]")
    print("=" * 74)
    xs = [Fraction(2), Fraction(3), Fraction(5), Fraction(7)]
    cells = mism = 0
    for lam, mu in pairs(4, 4):
        for n in range(0, 4):
            s = skew_schur(lam, mu, xs[:n])
            assert s >= 0, f"negative skew Schur {s} for {lam}/{mu}"
            ok = all(c <= n for c in skew_col_heights(lam, mu))
            cells += 1
            if (s > 0) != ok:
                mism += 1
                if mism <= 3:
                    print(f"    MISMATCH lam={lam} mu={mu} n={n} s={s} cols="
                          f"{skew_col_heights(lam, mu)}")
    print(f"  {cells} (shape, n) cells; mismatches = {mism}")
    assert mism == 0
    return cells


def check2():
    print()
    print("=" * 74)
    print("(2) conjugation: column heights of lam'/mu' = row lengths of lam/mu")
    print("    [Lean skewColLen_transpose]")
    print("=" * 74)
    cells = mism = 0
    for lam, mu in pairs(4, 4):
        lhs = skew_col_heights(conj(lam), conj(mu))
        rhs = skew_row_lengths(lam, mu)
        cells += 1
        if [v for v in lhs if v] != [v for v in rhs if v] or \
           any(lhs[i] != rhs[i] for i in range(min(len(lhs), len(rhs)))):
            mism += 1
            if mism <= 3:
                print(f"    MISMATCH lam={lam} mu={mu} lhs={lhs} rhs={rhs}")
    print(f"  {cells} shapes; mismatches = {mism}")
    assert mism == 0
    return cells


def check3():
    print()
    print("=" * 74)
    print("(3) eq:app-super-branching reproduces skew Jacobi-Trudi over the")
    print("    supersymmetric alphabet  [licenses the Lean definition]")
    print("=" * 74)
    A = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)]
    B = [Fraction(2), Fraction(3), Fraction(5)]
    cells = mism = 0
    for a in range(0, 3):
        for b in range(0, 3):
            h = h_coeffs(A[:a], B[:b], 12)
            for lam, mu in pairs(3, 3):
                br = branching(lam, mu, b, a, B[:b], A[:a])
                jt = jt_skew(lam, mu, h)
                cells += 1
                if br != jt:
                    mism += 1
                    if mism <= 4:
                        print(f"    MISMATCH a={a} b={b} lam={lam} mu={mu} "
                              f"branch={br} jt={jt}")
    print(f"  {cells} (a, b, shape) cells; mismatches = {mism}")
    assert mism == 0, "the branching sum is not the supersymmetric skew Schur"
    return cells


def check4():
    print()
    print("=" * 74)
    print("(4) the criterion: branching > 0  <=>  no (b+1)-row x (a+1)-column")
    print("    rectangle  <=>  lambda_{u+b} <= mu_u + a   [Lean NoBigRect]")
    print("=" * 74)
    A = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)]
    B = [Fraction(2), Fraction(3), Fraction(5)]
    cells = mism_pos = mism_form = 0
    for a in range(0, 3):
        for b in range(0, 3):
            for lam, mu in pairs(3, 3):
                br = branching(lam, mu, b, a, B[:b], A[:a])
                assert br >= 0, f"negative branching sum {br}"
                cr = crit_rect(lam, mu, a, b)
                cp = crit_parts(lam, mu, a, b)
                cells += 1
                if cr != cp:
                    mism_form += 1
                    if mism_form <= 3:
                        print(f"    FORM MISMATCH a={a} b={b} lam={lam} mu={mu} "
                              f"rect={cr} parts={cp}")
                if (br > 0) != cr:
                    mism_pos += 1
                    if mism_pos <= 4:
                        print(f"    POS MISMATCH a={a} b={b} lam={lam} mu={mu} "
                              f"br={br} rect={cr}")
    print(f"  {cells} cells; rect-vs-parts mismatches = {mism_form}; "
          f"positivity mismatches = {mism_pos}")
    assert mism_form == 0 and mism_pos == 0
    return cells


def check5():
    print()
    print("=" * 74)
    print("(5) the explicit intermediate shape nu_u = max(mu_u, lambda_u - a)")
    print("    is a witness, and equals the Lean mu sup dropCols(lambda, a)")
    print("=" * 74)
    cells = mism_eq = bad_col = bad_row = bad_cont = 0
    for a in range(0, 4):
        for b in range(0, 4):
            for lam, mu in pairs(4, 4):
                if not crit_parts(lam, mu, a, b):
                    continue
                nu = nu_explicit(lam, mu, a)
                cells += 1
                if nu != nu_lean(lam, mu, a):
                    mism_eq += 1
                assert is_partition(nu), f"nu not a partition: {nu}"
                if not (contains(nu, mu) and contains(lam, nu)):
                    bad_cont += 1
                    print(f"    NOT BETWEEN a={a} lam={lam} mu={mu} nu={nu}")
                if any(c > b for c in skew_col_heights(nu, mu)):
                    bad_col += 1
                    print(f"    COL TOO TALL a={a} b={b} lam={lam} mu={mu} "
                          f"nu={nu} cols={skew_col_heights(nu, mu)}")
                if any(r > a for r in skew_row_lengths(lam, nu)):
                    bad_row += 1
                    print(f"    ROW TOO LONG a={a} b={b} lam={lam} mu={mu} "
                          f"nu={nu} rows={skew_row_lengths(lam, nu)}")
    print(f"  {cells} criterion-satisfying cells; nu mismatches = {mism_eq}; "
          f"containment failures = {bad_cont}")
    print(f"  column violations = {bad_col}; row violations = {bad_row}")
    assert mism_eq == 0 and bad_col == 0 and bad_row == 0 and bad_cont == 0
    return cells


def check6():
    print()
    print("=" * 74)
    print("(6) the Lean positivity witness T(i,j) = i - mu'_j is a valid skew")
    print("    SSYT, bounded by n exactly when column heights are <= n")
    print("    [Lean skewHighestWeight]")
    print("=" * 74)
    cells = bad = mism = 0
    for lam, mu in pairs(4, 4):
        mc = conj(mu)
        T = {(i, j): i - part(mc, j) for (i, j) in skew_cells(lam, mu)}
        # semistandardness
        for (i, j) in skew_cells(lam, mu):
            if j > part(mu, i) and not T[(i, j - 1)] <= T[(i, j)]:
                bad += 1
                print(f"    ROW FAIL lam={lam} mu={mu} at {(i, j)}")
            if i > part(mc, j) and not T[(i - 1, j)] < T[(i, j)]:
                bad += 1
                print(f"    COL FAIL lam={lam} mu={mu} at {(i, j)}")
        heights = skew_col_heights(lam, mu)
        for n in range(0, 5):
            cells += 1
            bounded = all(v < n for v in T.values())
            ok = all(c <= n for c in heights)
            if bounded != ok:
                mism += 1
                print(f"    BOUND MISMATCH lam={lam} mu={mu} n={n} "
                      f"bounded={bounded} heights={heights}")
    print(f"  {cells} (shape, n) cells; semistandardness failures = {bad}; "
          f"bound mismatches = {mism}")
    assert bad == 0 and mism == 0
    return cells


def check7():
    print()
    print("=" * 74)
    print("(7) degenerate alphabets: a = 0 collapses the branching sum to")
    print("    s_{lam/mu}(beta), b = 0 collapses it to s_{lam'/mu'}(alpha)")
    print("=" * 74)
    A = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)]
    B = [Fraction(2), Fraction(3), Fraction(5)]
    cells = mism = 0
    for lam, mu in pairs(3, 3):
        for b in range(0, 4):
            lhs = branching(lam, mu, b, 0, B[:b], [])
            rhs = skew_schur(lam, mu, B[:b])
            cells += 1
            if lhs != rhs:
                mism += 1
                print(f"    a=0 MISMATCH b={b} lam={lam} mu={mu} "
                      f"{lhs} != {rhs}")
        for a in range(0, 4):
            lhs = branching(lam, mu, 0, a, [], A[:a])
            rhs = skew_schur(conj(lam), conj(mu), A[:a])
            cells += 1
            if lhs != rhs:
                mism += 1
                print(f"    b=0 MISMATCH a={a} lam={lam} mu={mu} "
                      f"{lhs} != {rhs}")
    print(f"  {cells} cells; mismatches = {mism}")
    assert mism == 0
    return cells


if __name__ == '__main__':
    total = 0
    total += check1()
    total += check2()
    total += check3()
    total += check4()
    total += check5()
    total += check6()
    total += check7()

    print()
    print("=" * 74)
    print(f"ALL SUPERSYMMETRIC BRANCHING CHECKS PASSED ({total} cells)")
    print("=" * 74)
