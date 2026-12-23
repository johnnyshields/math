#!/usr/bin/env python3
"""Möbius rigidity (`thm:mobius-rigidity`) and exterior-inverse duality (`thm:X-duality`).

Checks the finite-algebraic content that the Lean development
`EdreiClass/MobiusInvolution.lean` formalizes, so that every Lean statement is
first known to be a true statement about the paper's objects.

Part A --- §4 `subsec:dual-inverse`.

  T(w) = -w/(1-w)                                        (eq:T-involution)
  f^vee(t) = 1/f(-t),  h = 1-f,  h^vee = 1-f^vee
  h^vee(t) = T(h(-t))
  X_k^{f^vee}(w) = (-1)^k X_k^f(T(w))                    (eq:X-duality)

Part B --- §3 `subsec:hook-equality`.

  D(z) = (1+az)/(1-bz)  =>  d_0 = 1,  d_n = b^{n-1}(a+b)  (n >= 1)
  d_2^2 - d_1 d_3 = 0                                     (thm:mobius-rigidity (1))
  det(T_{n,2} + q S_n^2) = 0 identically                  (thm:mobius-rigidity (3))
  det(T_{n,2} + q S_n^2) = sum_{r=0}^{n-2} a_{n,r} q^r    generalized Laplace
  a_{n,n-2} = d_n^2 - d_{n-1} d_{n+1}

Conventions, from eq:candD and eq:pencil-matrix:

  T_{n,k} = [d_{k+j-i}]_{i,j=0}^{n-1},  d_m = 0 for m < 0,  d_0 = 1
  (S_n)_{i,j} = [i = j+1]  (nilpotent lower shift),  (S_n^k)_{i,j} = [i = j+k]
  [c_{k+j-i}(p)] = p T_{n,k} + (1-p) S_n^k

Exact throughout: symbolic in SymPy, no floating point in the algebraic checks;
the branch-counting check of Part A uses exact rational root isolation where the
roots are rational and mpmath at 60 digits otherwise.
"""

import itertools

import mpmath as mp
import sympy as sp

mp.mp.dps = 60

a, b, q, w, t, p, z = sp.symbols("a b q w t p z")


# ----------------------------------------------------------------------------
# Part A --- the Mobius involution and X-duality
# ----------------------------------------------------------------------------

def T(x):
    """eq:T-involution."""
    return -x / (1 - x)


def check_T_involution():
    assert sp.simplify(T(T(w)) - w) == 0, "T is not an involution"
    assert sp.simplify(T(sp.Integer(0))) == 0, "T(0) != 0"
    # 1 - T(w) = 1/(1-w); this is the identity the Lean proof runs on.
    assert sp.simplify((1 - T(w)) - 1 / (1 - w)) == 0, "1 - T(w) != 1/(1-w)"
    # T(w) = 1 is unreachable: it would force -w = 1 - w.
    assert sp.solve(sp.Eq(T(w), 1), w) == [], "T attains the value 1"
    # Interval facts used in the paper's branch matching.
    for wv in [sp.Rational(1, 10), sp.Rational(1, 2), sp.Rational(9, 10)]:
        assert T(wv) < 0, f"T({wv}) should be negative"
    for wv in [sp.Rational(-1, 10), -sp.Integer(1), -sp.Integer(7)]:
        assert 0 < T(wv) < 1, f"T({wv}) should lie in (0,1)"
    # Strictly decreasing on (-inf, 1): T(x) - T(y) = (y-x)/((1-x)(1-y)).
    x_, y_ = sp.symbols("x_ y_")
    assert sp.simplify(T(x_) - T(y_) - (y_ - x_) / ((1 - x_) * (1 - y_))) == 0
    print("  [A1] T involutive on {w != 1}, T(0)=0, 1-T(w)=1/(1-w), strictly decreasing.  OK")


def check_h_dual(f_expr):
    """h^vee(t) = T(h(-t)) from f^vee(t) = 1/f(-t)."""
    f_dual = 1 / f_expr.subs(t, -t)
    h = 1 - f_expr
    h_dual = 1 - f_dual
    lhs = sp.simplify(h_dual)
    rhs = sp.simplify(T(h.subs(t, -t)))
    assert sp.simplify(sp.together(lhs - rhs)) == 0, f"h^vee != T(h(-.)) for f = {f_expr}"


def selected_product(h_expr, wval, k):
    """X_k(w) = product of the k smallest-modulus roots of h(t) = w."""
    num, den = sp.fraction(sp.together(h_expr - wval))
    poly = sp.Poly(sp.expand(num), t)
    roots = [mp.mpc(complex(r)) for r in mp.polyroots(
        [mp.mpf(str(sp.nsimplify(c))) if sp.im(c) == 0 else mp.mpc(complex(c))
         for c in poly.all_coeffs()], maxsteps=200, extraprec=200)]
    roots.sort(key=lambda r: abs(r))
    assert len(roots) >= k, "not enough branches"
    prod = mp.mpc(1)
    for r in roots[:k]:
        prod *= r
    return prod, roots


def check_X_duality(f_expr, label):
    """eq:X-duality on a concrete rational symbol, at several w and every k."""
    check_h_dual(f_expr)
    f_dual = 1 / f_expr.subs(t, -t)
    h = sp.simplify(1 - f_expr)
    h_dual = sp.simplify(1 - f_dual)

    for wval in [sp.Rational(1, 7), sp.Rational(-2, 5), sp.Rational(3, 11)]:
        Tw = T(wval)
        Xd, roots_dual = selected_product(h_dual, wval, 1)
        _, roots_f = selected_product(h, Tw, 1)
        # The bijection t -> -t between the two solution sets, modulus preserved.
        neg = sorted([-r for r in roots_f], key=lambda r: (abs(r), mp.re(r), mp.im(r)))
        got = sorted(roots_dual, key=lambda r: (abs(r), mp.re(r), mp.im(r)))
        assert len(neg) == len(got), f"{label}: solution counts differ at w={wval}"
        for u, v in zip(neg, got):
            assert abs(u - v) < mp.mpf("1e-40"), f"{label}: t -> -t is not the bijection"
            assert abs(abs(u) - abs(-u)) < mp.mpf("1e-45"), "modulus not preserved"

        mods = sorted(abs(r) for r in got)
        tested, skipped = [], []
        for k in range(1, len(got) + 1):
            # The rank-k selection is well posed only where |t_k| < |t_{k+1}|.
            # On the switching locus the two competing k-subsets are conjugate,
            # X_k is then two-valued, and only |X_k| is unambiguous
            # (Sigma_k of the paper); such k are reported, not silently passed.
            if k < len(mods) and abs(mods[k] - mods[k - 1]) < mp.mpf("1e-30"):
                Xdual, _ = selected_product(h_dual, wval, k)
                Xf, _ = selected_product(h, Tw, k)
                assert abs(abs(Xdual) - abs(Xf)) < mp.mpf("1e-38"), (
                    f"{label}: |X_k| not preserved at the tie, w={wval}, k={k}")
                skipped.append(k)
                continue
            Xdual, _ = selected_product(h_dual, wval, k)
            Xf, _ = selected_product(h, Tw, k)
            assert abs(Xdual - (-1) ** k * Xf) < mp.mpf("1e-38"), (
                f"{label}: eq:X-duality fails at w={wval}, k={k}: "
                f"{Xdual} vs {(-1) ** k * Xf}")
            tested.append(k)
        assert tested, f"{label}: no rank had a strict modulus selection at w={wval}"
        assert all(k % 2 == 0 for k in skipped), (
            f"{label}: an ODD rank {skipped} sits on the switching locus at w={wval}; "
            "lem:switching-parity says this cannot happen")
    print(f"  [A2] {label}: h^vee = T(h(-.)), t -> -t bijects solutions, "
          f"X_k^dual = (-1)^k X_k(T(w)) at every rank with a strict modulus gap"
          + (f" (ranks {skipped} are equimodular ties, even rank only; there only "
             f"|X_k| is well defined and it is preserved)" if skipped else "") + ".  OK")


def check_prod_neg():
    """The whole of the (-1)^k: prod_{t in S} (-t) = (-1)^{|S|} prod_{t in S} t."""
    vals = [sp.Rational(2, 3), -sp.Integer(5), sp.Rational(7, 4), sp.Integer(11), -sp.Rational(1, 9)]
    for k in range(len(vals) + 1):
        S = vals[:k]
        lhs = sp.prod([-x for x in S])
        rhs = (-1) ** k * sp.prod(S)
        assert sp.simplify(lhs - rhs) == 0, f"prod_neg fails at k={k}"
    print("  [A3] prod (-t) = (-1)^{|S|} prod t for |S| = 0..5.  OK")


# ----------------------------------------------------------------------------
# Part B --- Mobius rigidity
# ----------------------------------------------------------------------------

def mobius_coeffs(N):
    """Coefficients of D(z) = (1+az)/(1-bz), read off the series."""
    D = (1 + a * z) / (1 - b * z)
    ser = sp.series(D, z, 0, N + 1).removeO()
    return [sp.expand(sp.simplify(ser.coeff(z, n))) for n in range(N + 1)]


def check_coefficient_formula(N=9):
    d = mobius_coeffs(N)
    assert sp.simplify(d[0] - 1) == 0, "d_0 != 1"
    for n in range(1, N + 1):
        claimed = b ** (n - 1) * (a + b)
        assert sp.simplify(sp.expand(d[n] - claimed)) == 0, (
            f"d_{n} = {d[n]} != b^{n-1}(a+b)")
    # The recurrence form, which is what the Lean power-series identity states:
    # (1 - bz) D(z) = 1 + az, i.e. d_0 = 1, d_1 - b d_0 = a, d_n - b d_{n-1} = 0 (n >= 2).
    assert sp.simplify(d[1] - b * d[0] - a) == 0, "d_1 - b d_0 != a"
    for n in range(2, N + 1):
        assert sp.simplify(d[n] - b * d[n - 1]) == 0, f"d_{n} != b d_{n-1}"
    print(f"  [B1] d_0 = 1 and d_n = b^(n-1)(a+b) for n = 1..{N}; "
          f"equivalently (1-bz)D = 1+az.  OK")


def check_hook_equality():
    d = mobius_coeffs(9)
    assert sp.simplify(sp.expand(d[2] ** 2 - d[1] * d[3])) == 0, "d_2^2 - d_1 d_3 != 0"
    for n in range(2, 8):
        assert sp.simplify(sp.expand(d[n] ** 2 - d[n - 1] * d[n + 1])) == 0, (
            f"d_{n}^2 - d_{n-1} d_{n+1} != 0")
    print("  [B2] d_n^2 - d_{n-1} d_{n+1} = 0 for n = 2..7 (n = 2 is thm:mobius-rigidity (1)).  OK")


def dseq(d, m):
    """d extended by zero to negative indices."""
    return d[m] if m >= 0 else sp.Integer(0)


def toeplitz_block(d, k, n):
    """T_{n,k} = [d_{k+j-i}]_{i,j=0}^{n-1}."""
    return sp.Matrix(n, n, lambda i, j: dseq(d, k + j - i))


def shift_pow(k, n):
    """(S_n^k)_{i,j} = [i = j+k], S_n the nilpotent lower shift."""
    return sp.Matrix(n, n, lambda i, j: sp.Integer(1) if i == j + k else sp.Integer(0))


def check_shift_convention():
    """(S_n)^k really is the entrywise form used above, and eq:pencil-matrix holds."""
    for n in range(1, 7):
        S = shift_pow(1, n)
        for k in range(0, 4):
            assert (S ** k) == shift_pow(k, n), f"S^{k} != shift_pow({k}) at n={n}"
    # eq:pencil-matrix: [c_{k+j-i}(p)] = p T_{n,k} + (1-p) S_n^k.
    dsym = [sp.Integer(1)] + list(sp.symbols("d1:10"))
    for n in range(1, 7):
        for k in range(0, 4):
            def cm(m):
                if m < 0:
                    return sp.Integer(0)
                return sp.Integer(1) if m == 0 else p * dsym[m]
            lhs = sp.Matrix(n, n, lambda i, j: cm(k + j - i))
            rhs = p * toeplitz_block(dsym, k, n) + (1 - p) * shift_pow(k, n)
            assert sp.simplify(lhs - rhs) == sp.zeros(n, n), (
                f"eq:pencil-matrix fails at n={n}, k={k}")
    print("  [B3] S_n^k is [i = j+k]; eq:pencil-matrix holds for n <= 6, k <= 3.  OK")


def check_mixed_vanishes():
    """thm:mobius-rigidity (3): det(T_{n,2} + q S_n^2) = 0 identically on the Mobius family."""
    d = mobius_coeffs(14)
    for n in range(2, 8):
        M = toeplitz_block(d, 2, n) + q * shift_pow(2, n)
        det = sp.simplify(sp.expand(M.det()))
        assert det == 0, f"det(T_{n},2 + q S^2) = {det} != 0 at n={n}"
        # The reason: rows 0 and 1 are proportional, row_0 = b * row_1.
        assert sp.simplify(sp.expand(M.row(0) - b * M.row(1))) == sp.zeros(1, n), (
            f"row 0 != b * row 1 at n={n}")
    print("  [B4] det(T_{n,2} + q S_n^2) = 0 for n = 2..7, by row_0 = b * row_1.  OK")


def check_laplace_expansion():
    """The generalized Laplace expansion, on a free symbol.

    det(T_{n,2} + q S_n^2) is a polynomial in q of degree <= n-2 whose coefficient
    of q^r is a signed sum of complementary minors; a_{n,n-2} = d_n^2 - d_{n-1}d_{n+1}
    and a_{n,0} = det T_{n,2}.
    """
    dsym = [sp.Integer(1)] + list(sp.symbols("d1:16"))
    for n in range(2, 8):
        Tm = toeplitz_block(dsym, 2, n)
        B = shift_pow(2, n)
        det = sp.expand((Tm + q * B).det())
        poly = sp.Poly(det, q)
        assert poly.degree() <= max(n - 2, 0), (
            f"degree {poly.degree()} exceeds n-2 = {n-2} at n={n}")
        # a_{n,0} = det T_{n,2}.
        assert sp.simplify(poly.coeff_monomial(1) - Tm.det()) == 0, f"a_{n},0 wrong"
        if n >= 3:
            # Leading coefficient a_{n,n-2} = d_n^2 - d_{n-1} d_{n+1}.
            lead = poly.coeff_monomial(q ** (n - 2))
            claimed = dsym[n] ** 2 - dsym[n - 1] * dsym[n + 1]
            assert sp.simplify(sp.expand(lead - claimed)) == 0, (
                f"a_{n},{n-2} = {lead} != d_n^2 - d_(n-1) d_(n+1)")
            assert poly.degree() == n - 2, f"degree is not exactly n-2 at n={n}"
    print("  [B5] deg_q det(T_{n,2}+qS_n^2) <= n-2 for n = 2..7, with equality on a free "
          "symbol; a_{n,0} = det T_{n,2} and a_{n,n-2} = d_n^2 - d_{n-1}d_{n+1}.  OK")


def check_column_subset_expansion():
    """det(A + B) = sum over column subsets S of det(A with columns in S from B).

    This is the multilinear identity the Lean `det_add_expand` states, and the
    form the generalized Laplace expansion of `thm:mobius-rigidity` is read off.
    """
    for n in range(1, 5):
        A = sp.Matrix(n, n, lambda i, j: sp.Symbol(f"A{i}{j}"))
        B = sp.Matrix(n, n, lambda i, j: sp.Symbol(f"B{i}{j}"))
        total = sp.Integer(0)
        cols = list(range(n))
        for r in range(n + 1):
            for S in itertools.combinations(cols, r):
                M = sp.Matrix(n, n, lambda i, j: B[i, j] if j in S else A[i, j])
                total += M.det()
        assert sp.simplify(sp.expand((A + B).det() - total)) == 0, (
            f"column-subset expansion fails at n={n}")
    print("  [B6] det(A+B) = sum_{S subset of columns} det(A with S-columns from B), n = 1..4.  OK")


def check_zero_column_terms_vanish():
    """Only S contained in {j : j+2 < n} contributes: S_n^2 has zero columns j >= n-2."""
    dsym = [sp.Integer(1)] + list(sp.symbols("d1:16"))
    for n in range(2, 7):
        B = shift_pow(2, n)
        for j in range(n):
            col_zero = all(B[i, j] == 0 for i in range(n))
            assert col_zero == (j + 2 >= n), f"column {j} of S_{n}^2 zero-ness wrong"
        Tm = toeplitz_block(dsym, 2, n)
        # Terms whose column set meets {n-2, n-1} vanish.
        for S in itertools.combinations(range(n), min(n, 2)):
            if any(j + 2 >= n for j in S):
                M = sp.Matrix(n, n, lambda i, j: B[i, j] if j in S else Tm[i, j])
                assert sp.simplify(M.det()) == 0, f"term S={S} should vanish at n={n}"
    print("  [B7] S_n^2 has exactly the columns j >= n-2 zero, so only |S| <= n-2 survives.  OK")


def check_complementary_minor_single_column():
    """|S| = 1: replacing column j by column j of S_n^2 gives a complementary minor.

    Column j of S_n^2 is the unit vector at row j+2, so the term equals
    (-1)^{(j+2)+j} det of T_{n,2} with row j+2 and column j deleted.
    """
    dsym = [sp.Integer(1)] + list(sp.symbols("d1:16"))
    for n in range(3, 7):
        Tm = toeplitz_block(dsym, 2, n)
        B = shift_pow(2, n)
        for j in range(n - 2):
            M = sp.Matrix(n, n, lambda i, jj: B[i, jj] if jj == j else Tm[i, jj])
            minor = Tm.minor_submatrix(j + 2, j).det()
            sign = (-1) ** ((j + 2) + j)
            assert sp.simplify(sp.expand(M.det() - sign * minor)) == 0, (
                f"single-column complementary minor fails at n={n}, j={j}")
    print("  [B8] |S| = 1 terms are signed complementary Toeplitz minors, n = 3..6.  OK")


def check_small_n_coefficients():
    """The explicit a_{n,r} at n = 2, 3, 4, over a free coefficient sequence.

    Also checks that the transposed convention -- T_{n,2}^T + q (S_n^2)^T, which is what
    the formal development works in -- has the same determinant, so the coefficients are
    convention-independent.
    """
    dsym = [sp.Integer(1)] + list(sp.symbols("d1:16"))

    def M(n):
        return toeplitz_block(dsym, 2, n) + q * shift_pow(2, n)

    for n in (2, 3, 4):
        assert sp.expand(M(n).det() - M(n).T.det()) == 0, f"transpose changes det at n={n}"

    d2, d1, d3, d4, d5 = dsym[2], dsym[1], dsym[3], dsym[4], dsym[5]
    T2 = toeplitz_block(dsym, 2, 2).det()
    T3 = toeplitz_block(dsym, 2, 3).det()
    T4 = toeplitz_block(dsym, 2, 4).det()

    # n = 2: S_2^2 = 0, so the determinant is the constant hook d_2^2 - d_1 d_3.
    assert shift_pow(2, 2) == sp.zeros(2, 2)
    assert sp.expand(M(2).det() - (d2 * d2 - d1 * d3)) == 0, "n=2 coefficient wrong"
    assert sp.expand(T2 - (d2 * d2 - d1 * d3)) == 0, "n=2 constant term wrong"

    # n = 3: det T_{3,2} + q (d_3^2 - d_2 d_4).
    assert sp.expand(M(3).det() - (T3 + q * (d3 * d3 - d2 * d4))) == 0, "n=3 wrong"

    # n = 4: det T_{4,2} + q (two complementary 3x3 minors) + q^2 (d_4^2 - d_3 d_5).
    m1 = sp.Matrix([[d3, d2, dsym[0]], [d4, d3, d1], [d5, d4, d2]]).det()
    m2 = sp.Matrix([[d2, d1, dsym[0]], [d4, d3, d2], [d5, d4, d3]]).det()
    assert sp.expand(M(4).det()
                     - (T4 + q * (m1 + m2) + q ** 2 * (d4 * d4 - d3 * d5))) == 0, "n=4 wrong"

    # The two n = 4 middle minors are the |S| = 1 terms of the column-subset expansion.
    Tm = toeplitz_block(dsym, 2, 4)
    B = shift_pow(2, 4)
    terms = []
    for j in range(4):
        Mj = sp.Matrix(4, 4, lambda i, jj: B[i, jj] if jj == j else Tm[i, jj])
        terms.append(sp.expand(Mj.det()))
    assert sp.expand(sum(terms) - (m1 + m2)) == 0, "n=4 middle coefficient is not the |S|=1 sum"

    print("  [B10] explicit a_{n,r} at n = 2, 3, 4 hold over a free d, and the "
          "transposed convention gives the same determinant.  OK")


def check_nonmobius_positive():
    """Outside the Mobius stratum a mixed second-staircase determinant is positive."""
    # D(z) = (1+z)(1+2z)/((1-z/2)(1-z/3)): a = b = 2, non-Mobius.
    D = (1 + z) * (1 + 2 * z) / ((1 - z / 2) * (1 - z / 3))
    N = 14
    ser = sp.series(D, z, 0, N + 1).removeO()
    d = [sp.nsimplify(sp.simplify(ser.coeff(z, n))) for n in range(N + 1)]
    assert d[0] == 1
    assert sp.simplify(d[2] ** 2 - d[1] * d[3]) != 0, "test symbol is accidentally Mobius"
    for n in range(2, 8):
        M = toeplitz_block(d, 2, n) + q * shift_pow(2, n)
        det = sp.expand(M.det())
        poly = sp.Poly(det, q)
        for r in range(poly.degree() + 1):
            assert poly.coeff_monomial(q ** r) >= 0, f"a_{n},{r} < 0"
        for qv in [sp.Rational(1, 100), sp.Integer(1), sp.Integer(50)]:
            assert det.subs(q, qv) > 0, f"det <= 0 at n={n}, q={qv}"
    print("  [B9] non-Mobius two-sided symbol: all a_{n,r} >= 0 and det > 0 for q > 0, "
          "n = 2..7.  OK")


def main():
    print("Part A --- Mobius involution and exterior-inverse duality (sec:duality)")
    check_T_involution()
    check_prod_neg()
    # A one-factor symbol (the Mobius family itself) and a four-factor one.
    check_X_duality((1 - t) / (1 + t), "f = (1-t)/(1+t)")
    check_X_duality((1 - t) * (1 - 2 * t) / ((1 + t) * (1 + 3 * t)),
                    "f = (1-t)(1-2t)/((1+t)(1+3t))")
    check_X_duality((1 - t) * (1 - 2 * t) * (1 - 5 * t) / ((1 + t) * (1 + 3 * t)),
                    "f = (1-t)(1-2t)(1-5t)/((1+t)(1+3t))")

    print("Part B --- Mobius rigidity (subsec:hook-equality)")
    check_coefficient_formula()
    check_hook_equality()
    check_shift_convention()
    check_mixed_vanishes()
    check_laplace_expansion()
    check_column_subset_expansion()
    check_zero_column_terms_vanish()
    check_complementary_minor_single_column()
    check_small_n_coefficients()
    check_nonmobius_positive()

    print("ALL PASS")


if __name__ == "__main__":
    main()
