r"""Paper appendix B (Rational endpoint-order combinatorics) -- the step of
`lem:app-Laplace` that identifies each row-subset term with a signed
complementary minor.

`verify_appB_lean_packing_arith.py` checks two neighboring statements: the
complementary-minor expansion of `det(S + qT)` summed over index *pairs*
`(I, J)`, and the multilinear expansion of `det(pA + (1-p)B)` summed over
*rows*.  Neither of them is the bridge between the two, and the bridge is
exactly what the formalization was missing: the classical Laplace expansion
along a **set of rows**,

    det M = sum_{|t| = |s|} (-1)^{sum s + sum t} det M[s,t] det M[s^c,t^c],

for a fixed row set `s`.  Applied to the row-piecewise matrix it turns the
subset term of the multilinear expansion into a pair of minors of the two
original matrices, which is what carries \eqref{eq:app-Laplace}.

Rows and columns of every minor are taken in increasing order, and indices are
0-based, matching \eqref{eq:app-IJ}.

Five checks:

  (1) The expansion for a general matrix `M` and *every* row set `s`, on
      pseudo-random integer matrices at n = 1,...,5.  This is the statement
      whose sign convention is under test.

  (2) The sign convention, discriminated.  Four candidate signs are run against
      the same data: the two that are provably equivalent to
      `(-1)^{sum s + sum t}` are confirmed equivalent (1-based indexing, and
      the complementary form `(-1)^{sum s^c + sum t^c}`), and the two that are
      not are exhibited failing.

  (3) The row-piecewise form, `det(s.piecewise A B) = sum_t ... det A[s,t]
      det B[s^c,t^c]`, which is the Lean statement `det_piecewise_eq_sum_laplace`.

  (4) The vanishing that drives the proof: the column-split matrix `X_t`, whose
      rows in `s` are supported on the columns `t` and whose rows in `s^c` are
      supported on `t^c`, has determinant zero whenever `|t| != |s|`, and equals
      the signed product of the two minors when `|t| = |s|`.

  (5) The full chain: `det(pA + (1-p)B)` expanded over row subsets and then over
      column subsets, symbolically in `p`.  This is \eqref{eq:app-Laplace} with
      no matrix structure assumed of either factor.

Exact integer / sympy arithmetic throughout.  No floats: the signs are the
statement under test.
"""

from itertools import combinations

import sympy as sp


# --------------------------------------------------------------------------
# minors
# --------------------------------------------------------------------------

def submatrix_det(M, rows, cols):
    """det M[rows, cols], both index lists taken in increasing order.

    The empty minor is 1, which is what makes the expansion hold at the
    extreme row sets s = {} and s = [n].
    """
    rows = sorted(rows)
    cols = sorted(cols)
    if not rows:
        return sp.Integer(1)
    return sp.Matrix([[M[i, j] for j in cols] for i in rows]).det()


def complement(n, s):
    return tuple(i for i in range(n) if i not in s)


def int_matrix(n, seed, a, b, c):
    """A deterministic pseudo-random integer matrix; no floats, no RNG state."""
    return sp.Matrix(n, n, [((seed * (a * i + b * j + c)) % 23) - 11
                            for i in range(n) for j in range(n)])


# --------------------------------------------------------------------------
# (1) the expansion along a set of rows, general matrix
# --------------------------------------------------------------------------

def laplace_rhs(M_rows, M_cols, n, s, sign):
    """sum over |t| = |s| of sign(s,t) * det M_rows[s,t] * det M_cols[s^c,t^c].

    Two matrices are passed so the same routine serves the general form
    (M_rows = M_cols = M) and the piecewise form (M_rows = A, M_cols = B).
    """
    sc = complement(n, s)
    total = sp.Integer(0)
    for t in combinations(range(n), len(s)):
        tc = complement(n, t)
        total += (sign(s, t)
                  * submatrix_det(M_rows, s, t)
                  * submatrix_det(M_cols, sc, tc))
    return sp.expand(total)


def sign_house(s, t):
    """The convention under test: (-1)^{sum s + sum t}, 0-based indices."""
    return (-1) ** (sum(s) + sum(t))


def check_general(nmax=5):
    """det M = sum_{|t|=|s|} (-1)^{sum s + sum t} det M[s,t] det M[s^c,t^c],
    for every row set s and several M."""
    cases = 0
    for n in range(1, nmax + 1):
        for seed in (1, 2, 3, 5, 7):
            M = int_matrix(n, seed, 7, 11, 3)
            det = M.det()
            for r in range(n + 1):
                for s in combinations(range(n), r):
                    rhs = laplace_rhs(M, M, n, s, sign_house)
                    assert sp.simplify(det - rhs) == 0, (
                        f"set-Laplace failed at n={n} seed={seed} s={s}: "
                        f"det={det} rhs={rhs}")
                    cases += 1
    print(f"(1) set-Laplace along a row set: {cases} (n, seed, s) cases, exact match")
    return cases


# --------------------------------------------------------------------------
# (2) which sign convention is the true one
# --------------------------------------------------------------------------

def sign_one_based(s, t):
    """1-based indices.  Shifts the exponent by 2|s|, so it must agree."""
    return (-1) ** (sum(i + 1 for i in s) + sum(j + 1 for j in t))


def sign_complementary(n):
    """(-1)^{sum s^c + sum t^c}.  Shifts by 2*(0+...+(n-1)), so it must agree."""
    def f(s, t):
        sc = complement(n, s)
        tc = complement(n, t)
        return (-1) ** (sum(sc) + sum(tc))
    return f


def sign_rows_only(s, t):
    """(-1)^{sum s}.  Not the convention; must fail."""
    return (-1) ** sum(s)


def sign_card(s, t):
    """(-1)^{|s|}.  Not the convention; must fail."""
    return (-1) ** len(s)


def check_sign_discrimination(nmax=4):
    """Confirm the two equivalent readings agree everywhere and the two
    inequivalent ones do not."""
    equivalent = {"1-based indices": lambda n: sign_one_based,
                  "complementary sets": sign_complementary}
    wrong = {"(-1)^{sum s}": lambda n: sign_rows_only,
             "(-1)^{|s|}": lambda n: sign_card}

    agree = 0
    for name, mk in equivalent.items():
        for n in range(1, nmax + 1):
            for seed in (1, 3, 5):
                M = int_matrix(n, seed, 7, 11, 3)
                det = M.det()
                for r in range(n + 1):
                    for s in combinations(range(n), r):
                        rhs = laplace_rhs(M, M, n, s, mk(n))
                        assert sp.simplify(det - rhs) == 0, (
                            f"{name} was expected to agree but failed at "
                            f"n={n} s={s}")
                        agree += 1
        print(f"(2) equivalent reading confirmed: {name}")

    for name, mk in wrong.items():
        witness = None
        for n in range(2, nmax + 1):
            if witness:
                break
            for seed in (1, 3, 5):
                M = int_matrix(n, seed, 7, 11, 3)
                det = M.det()
                for r in range(n + 1):
                    for s in combinations(range(n), r):
                        rhs = laplace_rhs(M, M, n, s, mk(n))
                        if sp.simplify(det - rhs) != 0:
                            witness = (n, seed, s, det, rhs)
                            break
                    if witness:
                        break
                if witness:
                    break
        assert witness is not None, f"{name} should have failed somewhere"
        n, seed, s, det, rhs = witness
        print(f"(2) rejected reading {name}: first failure at n={n}, seed={seed}, "
              f"s={s} -- det={det}, rhs={rhs}")
    return agree


# --------------------------------------------------------------------------
# (3) the row-piecewise form
# --------------------------------------------------------------------------

def piecewise(A, B, n, s):
    """Rows in s taken from A, the remaining rows from B."""
    return sp.Matrix(n, n, [(A[i, j] if i in s else B[i, j])
                            for i in range(n) for j in range(n)])


def check_piecewise(nmax=5):
    """det(s.piecewise A B) = sum_{|t|=|s|} (-1)^{sum s+sum t}
    det A[s,t] det B[s^c,t^c]."""
    cases = 0
    for n in range(1, nmax + 1):
        for seed in (1, 2, 4, 6):
            A = int_matrix(n, seed, 7, 11, 3)
            B = int_matrix(n, seed, 5, 13, 2)
            for r in range(n + 1):
                for s in combinations(range(n), r):
                    lhs = piecewise(A, B, n, s).det()
                    rhs = laplace_rhs(A, B, n, s, sign_house)
                    assert sp.simplify(lhs - rhs) == 0, (
                        f"piecewise Laplace failed at n={n} seed={seed} s={s}")
                    cases += 1
    print(f"(3) piecewise row-set Laplace: {cases} (n, seed, s) cases, exact match")
    return cases


# --------------------------------------------------------------------------
# (4) the column-split matrices behind the proof
# --------------------------------------------------------------------------

def column_split(M, n, s, t):
    """X_t: entry (i,j) is M[i,j] when (i in s) <-> (j in t), and 0 otherwise.

    Multilinearity in the columns writes det M as the sum of det X_t over all
    t, so the two facts checked here are the whole of the proof.
    """
    return sp.Matrix(n, n, [(M[i, j] if ((i in s) == (j in t)) else 0)
                            for i in range(n) for j in range(n)])


def check_column_split(nmax=4):
    """Two claims: det X_t = 0 when |t| != |s|, and det X_t is the signed
    product of the two minors when |t| = |s|.  Also that summing det X_t over
    all t returns det M, which is the multilinear step."""
    vanishing = 0
    matching = 0
    for n in range(1, nmax + 1):
        for seed in (1, 3, 8):
            M = int_matrix(n, seed, 7, 11, 3)
            det = M.det()
            for r in range(n + 1):
                for s in combinations(range(n), r):
                    sc = complement(n, s)
                    total = sp.Integer(0)
                    for k in range(n + 1):
                        for t in combinations(range(n), k):
                            d = column_split(M, n, s, t).det()
                            total += d
                            if k != r:
                                assert d == 0, (
                                    f"X_t should vanish at n={n} s={s} t={t}, got {d}")
                                vanishing += 1
                            else:
                                tc = complement(n, t)
                                want = (sign_house(s, t)
                                        * submatrix_det(M, s, t)
                                        * submatrix_det(M, sc, tc))
                                assert sp.simplify(d - want) == 0, (
                                    f"X_t block value wrong at n={n} s={s} t={t}")
                                matching += 1
                    assert sp.simplify(total - det) == 0, (
                        f"multilinear column split failed at n={n} s={s}")
    print(f"(4) column-split matrices: {vanishing} vanishing terms (|t| != |s|), "
          f"{matching} signed-product terms, and every column split resums to det M")
    return vanishing, matching


# --------------------------------------------------------------------------
# (5) the full chain, symbolic in p
# --------------------------------------------------------------------------

def check_pencil_chain(nmax=4):
    """det(pA + (1-p)B) = sum_s p^{|s|} (1-p)^{|s^c|}
       sum_{|t|=|s|} (-1)^{sum s+sum t} det A[s,t] det B[s^c,t^c]."""
    p = sp.symbols('p')
    cases = 0
    for n in range(1, nmax + 1):
        for seed in (1, 4, 9):
            A = int_matrix(n, seed, 7, 11, 3)
            B = int_matrix(n, seed, 5, 13, 2)
            lhs = sp.expand((p * A + (1 - p) * B).det())
            rhs = sp.Integer(0)
            for r in range(n + 1):
                for s in combinations(range(n), r):
                    rhs += (p ** r * (1 - p) ** (n - r)
                            * laplace_rhs(A, B, n, s, sign_house))
            assert sp.expand(lhs - rhs) == 0, (
                f"pencil chain failed at n={n} seed={seed}")
            cases += 1
    print(f"(5) pencil expanded over rows then columns: {cases} (n, seed) cases, "
          f"identical as polynomials in p")
    return cases


# --------------------------------------------------------------------------
# (6) the shift matrix, whose minors select the surviving terms
# --------------------------------------------------------------------------

def shift_pow_T(n, k):
    """(S_n^k)^T, the k-fold upper shift: entry (i,j) is 1 exactly when j = i+k.

    The Lean development carries the transposed pencil, so this is the matrix
    whose minors appear there; the transpose changes neither the determinant nor
    the sign, and the roles of the two index sets swap.
    """
    return sp.Matrix(n, n, [(1 if j == i + k else 0)
                            for i in range(n) for j in range(n)])


def check_shift_minors(nmax=5, kmax=4):
    """det S^T[u,v] is 1 when v is u shifted by k, and 0 for every other pair of
    equal-size selections.  With u = s^c and v = t^c this is what leaves one term
    per shiftable C in \\eqref{eq:app-Laplace}."""
    ones = 0
    zeros = 0
    for n in range(1, nmax + 1):
        for k in range(0, min(kmax, n) + 1):
            S = shift_pow_T(n, k)
            for r in range(n + 1):
                for u in combinations(range(n), r):
                    for v in combinations(range(n), r):
                        d = submatrix_det(S, u, v)
                        is_shift = all(vv == uu + k for uu, vv in zip(u, v))
                        if is_shift:
                            assert d == 1, (
                                f"shift minor should be 1 at n={n} k={k} "
                                f"u={u} v={v}, got {d}")
                            ones += 1
                        else:
                            assert d == 0, (
                                f"shift minor should vanish at n={n} k={k} "
                                f"u={u} v={v}, got {d}")
                            zeros += 1
    print(f"(6) shift-matrix minors: {ones} unit minors (v = u + k), "
          f"{zeros} vanishing minors")
    return ones, zeros


# --------------------------------------------------------------------------
# (7) the sign collapse at a shifted complementary pair
# --------------------------------------------------------------------------

def check_sign_collapse(nmax=6, kmax=4):
    """At a surviving term, s^c = C and t^c = C + k, and the Laplace sign
    collapses: (-1)^{sum s + sum t} = (-1)^{k|C|}.  This is what makes every term
    of \\eqref{eq:app-Laplace} at a fixed exponent m_C carry the one sign
    (-1)^{k(n-m)}, which is the fixed-sign hypothesis the valuation statement
    \\eqref{eq:app-valuation-minor} runs on."""
    cases = 0
    for n in range(1, nmax + 1):
        for k in range(0, min(kmax, n) + 1):
            for r in range(0, n - k + 1):
                for C in combinations(range(n - k), r):
                    Ck = tuple(c + k for c in C)
                    s = complement(n, C)
                    t = complement(n, Ck)
                    assert (-1) ** (sum(s) + sum(t)) == (-1) ** (k * len(C)), (
                        f"sign collapse failed at n={n} k={k} C={C}")
                    assert len(s) == n - len(C) and len(t) == n - len(C)
                    cases += 1
    print(f"(7) sign collapse (-1)^{{sum s + sum t}} = (-1)^{{k|C|}}: "
          f"{cases} (n, k, C) cases")
    return cases


# --------------------------------------------------------------------------
# (8) the appendix's own form of eq:app-Laplace
# --------------------------------------------------------------------------

def check_appendix_form(nmax=5, kmax=3):
    """det(S^k + q T) = sum_{C subset {0,...,n-k-1}} (-1)^{k|C|} q^{m_C} Delta_C,
    with m_C = n - |C| and Delta_C the Toeplitz minor on rows I_C = [n]\\(C+k),
    columns J_C = [n]\\C.  Run in the paper's own orientation, so it tests the
    statement as \\eqref{eq:app-Laplace} prints it rather than the transposed one
    the Lean file carries."""
    q = sp.symbols('q')
    cases = 0
    for n in range(1, nmax + 1):
        for k in range(0, min(kmax, n) + 1):
            for seed in (1, 3, 7):
                d = [((seed * (3 * m + 2)) % 17) + 1 for m in range(2 * n + k + 2)]

                def dd(m):
                    return sp.Integer(d[m]) if 0 <= m < len(d) else sp.Integer(0)

                T = sp.Matrix(n, n, [dd(k + j - i) if 0 <= k + j - i else sp.Integer(0)
                                     for i in range(n) for j in range(n)])
                S = sp.Matrix(n, n, [(1 if i == j + k else 0)
                                     for i in range(n) for j in range(n)])
                lhs = sp.expand((S + q * T).det())
                rhs = sp.Integer(0)
                for r in range(n - k + 1):
                    for C in combinations(range(n - k), r):
                        Ck = tuple(c + k for c in C)
                        I = complement(n, Ck)
                        J = complement(n, C)
                        rhs += ((-1) ** (k * len(C)) * q ** (n - len(C))
                                * submatrix_det(T, I, J))
                assert sp.expand(lhs - rhs) == 0, (
                    f"eq:app-Laplace failed at n={n} k={k} seed={seed}: "
                    f"lhs={lhs} rhs={sp.expand(rhs)}")
                cases += 1
    print(f"(8) eq:app-Laplace in the appendix's own indexing: {cases} "
          f"(n, k, seed) cases, identical as polynomials in q")
    return cases


# --------------------------------------------------------------------------

def main():
    check_general()
    check_sign_discrimination()
    check_piecewise()
    check_column_split()
    check_pencil_chain()
    check_shift_minors()
    check_sign_collapse()
    check_appendix_form()
    print("PASS verify_appB_laplace_row_set")


if __name__ == "__main__":
    main()
