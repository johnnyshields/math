#!/usr/bin/env python3
r"""Section 3 (\label{sec:toeplitz}): the three identities the Lean spectral bridge rests on.

Checked here, exactly over Q, in the index conventions the Lean development uses
(`ExtSinc.staircaseMinor`, `ExtSinc.toeplitzLower`, `ExtSinc.BlockPerm`,
`ExtSinc.JacobiMinor`, `ExtSinc.PencilSpectrum`):

1. Jacobi's complementary-minor identity in the sign-free bijection form
       det (A^{-1})_{f,g} * det A_{G,F} = det A_{g',f'},
   with F = (f, f') and G = (g, g') the bijections assembled from an increasing
   selection and the increasing enumeration of its complement, together with the
   sign of the assembled permutation,
       sgn(rho_f) = (-1)^{sum_a (f(a) - a)}.

2. The dual Jacobi--Trudi identity eq:dual-JT in the *signed* Lean coordinates:
   with a_m = [t^m](1 - p h) and b_m = [t^m]F_p, the k x k staircase minor
   det[b_{n-i+j}] carries a factor (-1)^{kn} against the n x n minor
   det[a_{k+j-i}] -- the Jacobi sign, which the checkerboard of the a-coefficients
   then cancels, leaving eq:pencil-general with no sign at all:
       D_{n,k}(p) = det(p T_{n,k} + (1-p) S_n^k),   T_{n,k} = [d_{k+j-i}].

3. The spectral half.  With Sigma = diag((-1)^i) and K = Sigma T^{-1} Sigma,
       Sigma A_{n,k} Sigma = (-1)^{k+1} K S_n^k,   A_{n,k} = -T^{-1} S_n^k,
   and K S_n^k is totally nonnegative, so its spectrum is real and nonnegative.
   The parameter zeros of D_{n,k} are the images p = mu/(1+mu) of that spectrum,
   which is checked in the radical-free form
       D_{n,k}(p) = det(T_{n,k}) * sum_j c_j p^j (1-p)^{n-j},  charpoly_A = sum_j c_j X^j.

Run:  python3 check_jacobi_pencil_bridge.py
"""

from fractions import Fraction
from itertools import combinations

import sympy as sp


# ---------------------------------------------------------------- helpers


def det_frac(rows):
    """Exact determinant of a list-of-lists over Fraction, by fraction-free elimination."""
    return sp.Matrix(rows).det()


def submatrix(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def complement(sel, N):
    return [i for i in range(N) if i not in set(sel)]


def det_exact(rows):
    """Determinant of a square list-of-lists of Fractions, by Gaussian elimination."""
    a = [row[:] for row in rows]
    n = len(a)
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            det = -det
        det *= a[c][c]
        inv = Fraction(1) / a[c][c]
        for r in range(c + 1, n):
            if a[r][c] != 0:
                f = a[r][c] * inv
                for j in range(c, n):
                    a[r][j] -= f * a[c][j]
    return det


def perm_sign(p):
    """Sign of the permutation p given as a list of images."""
    s = 1
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                s = -s
    return s


# ---------------------------------------------------- 1. Jacobi minor identity


def check_jacobi(N, seed):
    """det (A^{-1})_{f,g} * det A_{G,F} = det A_{g',f'} and the sign of rho_f."""
    rng = sp.Rational
    # A deterministic pseudo-random invertible rational matrix.
    A = sp.Matrix(
        N, N, lambda i, j: rng(((i * 7 + j * 11 + seed * 13) % 17) - 8, ((i + j + seed) % 5) + 1)
    )
    A = A + sp.eye(N) * 23  # keep it invertible
    detA = A.det()
    assert detA != 0
    Ainv = A.inv()
    for k in range(0, N + 1):
        for f in combinations(range(N), k):
            fc = complement(f, N)
            F = list(f) + fc
            sgnF = perm_sign(F)
            # sign lemma
            expected = (-1) ** sum(f[a] - a for a in range(k))
            assert sgnF == expected, (N, k, f, sgnF, expected)
            for g in combinations(range(N), k):
                gc = complement(g, N)
                G = list(g) + gc
                # every entry is an exact Rational, so `== 0` needs no simplification
                lhs_minor = Ainv[list(f), list(g)].det() if k > 0 else sp.Integer(1)
                rhs = A[gc, fc].det() if len(gc) > 0 else sp.Integer(1)
                assert sp.expand(lhs_minor * A[G, F].det() - rhs) == 0, (N, k, f, g)
                # the signed form
                assert sp.expand(
                    lhs_minor * perm_sign(G) * perm_sign(F) * detA - rhs
                ) == 0, ("signed", N, k, f, g)


# ------------------------------------- the paper's coefficient conventions


def d_from_roots(ys, nmax):
    """f(-t) = prod_v (1 + y_v t): d_m = e_m(y)."""
    d = [Fraction(0)] * (nmax + 1)
    d[0] = Fraction(1)
    cur = [Fraction(1)]
    for y in ys:
        nxt = [Fraction(0)] * (len(cur) + 1)
        for i, c in enumerate(cur):
            nxt[i] += c
            nxt[i + 1] += c * y
        cur = nxt
    for m in range(min(len(cur), nmax + 1)):
        d[m] = cur[m]
    return d


def pencil_a(p, d, nmax):
    """a_m = [t^m](1 - p h),  h = 1 - f,  [t^j]h = (-1)^{j+1} d_j.  a_0 = 1, a_m = (-1)^m p d_m."""
    return [Fraction(1) if m == 0 else (-1) ** m * p * d[m] for m in range(nmax + 1)]


def pencil_b(a, nmax):
    """b = a^{-1} as a power series: B_n(p)."""
    b = [Fraction(0)] * (nmax + 1)
    b[0] = Fraction(1) / a[0]
    for n in range(1, nmax + 1):
        b[n] = -sum(a[j] * b[n - j] for j in range(1, n + 1)) / a[0]
    return b


def staircase_B(b, k, n):
    """det[b_{n-i+j}]_{i,j=0}^{k-1}, with b_m = 0 for m < 0 (paper eq:staircase-intro)."""
    if k == 0:
        return Fraction(1)
    rows = [[b[n - i + j] if 0 <= n - i + j else Fraction(0) for j in range(k)] for i in range(k)]
    return det_frac(rows)


def staircase_a(a, k, n):
    """det[a_{k+j-i}]_{i,j=0}^{n-1}, a_m = 0 for m < 0 (Lean-signed eq:Dnk-general)."""
    if n == 0:
        return Fraction(1)
    rows = [[a[k + j - i] if 0 <= k + j - i < len(a) else Fraction(0) for j in range(n)]
            for i in range(n)]
    return det_frac(rows)


# ------------------------------------------- 2. dual Jacobi-Trudi, signed form


def check_dual_jt():
    """det[b_{n-i+j}]_{k x k} = det[a_{k+j-i}]_{n x n} in the signed Lean coordinates."""
    for ys in ([Fraction(1)], [Fraction(1), Fraction(2)],
               [Fraction(1, 2), Fraction(3), Fraction(5, 7)],
               [Fraction(2), Fraction(3), Fraction(5), Fraction(7)]):
        for p in (Fraction(1, 3), Fraction(2, 5), Fraction(4, 3), Fraction(-1, 2)):
            nmax = 14
            d = d_from_roots(ys, nmax)
            a = pencil_a(p, d, nmax)
            b = pencil_b(a, nmax)
            for k in range(1, 5):
                for n in range(1, 7):
                    lhs = staircase_B(b, k, n)
                    rhs = (-1) ** (k * n) * staircase_a(a, k, n)
                    assert lhs == rhs, ("dual-JT", ys, p, k, n, lhs, rhs)


# ------------------------------- 3. the pencil matrix and the Moebius spectrum


def toeplitz_window(d, k, n):
    """T_{n,k} = [d_{k+j-i}]_{i,j=0}^{n-1}."""
    return [[d[k + j - i] if 0 <= k + j - i < len(d) else Fraction(0) for j in range(n)]
            for i in range(n)]


def shift_pow(k, n):
    """S_n^k: entry (i,j) = 1 iff i = j + k."""
    return [[Fraction(1) if i == j + k else Fraction(0) for j in range(n)] for i in range(n)]


def sigma_conj(M):
    n = len(M)
    return [[(-1) ** (i + j) * M[i][j] for j in range(n)] for i in range(n)]


def check_pencil_matrix():
    r"""[a_{k+j-i}] = (-1)^k Sigma (p T_{n,k} + (1-p) S_n^k) Sigma entrywise, hence
    D_{n,k}(p) = det(p T_{n,k} + (1-p) S_n^k) with no sign (eq:pencil-general)."""
    for ys in ([Fraction(1), Fraction(2)], [Fraction(1, 2), Fraction(3), Fraction(5, 7)],
               [Fraction(2), Fraction(3), Fraction(5), Fraction(7)]):
        for p in (Fraction(1, 3), Fraction(4, 3), Fraction(-1, 2)):
            nmax = 14
            d = d_from_roots(ys, nmax)
            a = pencil_a(p, d, nmax)
            b = pencil_b(a, nmax)
            for k in range(1, 4):
                for n in range(1, 7):
                    lhs = [[a[k + j - i] if 0 <= k + j - i < len(a) else Fraction(0)
                            for j in range(n)] for i in range(n)]
                    T = toeplitz_window(d, k, n)
                    Sk = shift_pow(k, n)
                    pencil = [[p * T[i][j] + (1 - p) * Sk[i][j] for j in range(n)]
                              for i in range(n)]
                    rhs = [[(-1) ** (k + i + j) * pencil[i][j] for j in range(n)]
                           for i in range(n)]
                    assert lhs == rhs, ("pencil-matrix", ys, p, k, n, lhs, rhs)
                    if k <= n:
                        assert staircase_B(b, k, n) == det_frac(pencil), \
                            ("pencil-det", ys, p, k, n)


def check_moebius_spectrum():
    r"""K S^k is totally nonnegative with a real nonnegative spectrum, and

        D_{n,k}(p) = det(T_{n,k}) * sum_j c_j p^j (1-p)^{n-j},   charpoly_A = sum_j c_j X^j,

    which is the Moebius factorization D = det T * prod_mu ((1+mu) p - mu) cleared of
    radicals.  Both sides are expanded exactly over Q, so no root is ever evaluated --
    which also keeps sympy's radical forms out of the reality test, where they would
    hide the reality of a casus-irreducibilis root."""
    x, p, s_, mu = sp.symbols("x p s mu")
    for ys in ([sp.Rational(1), sp.Rational(2), sp.Rational(3), sp.Rational(5)],
               [sp.Rational(1, 2), sp.Rational(3), sp.Rational(5, 7), sp.Rational(2)]):
        nmax = 12
        dq = d_from_roots([Fraction(sp.Rational(y).p, sp.Rational(y).q) for y in ys], nmax)
        d = [sp.Rational(v.numerator, v.denominator) for v in dq]
        for k in (1, 2, 3):
            for n in range(k, 6):
                T = sp.Matrix(toeplitz_window(d, k, n))
                if T.det() == 0:
                    continue
                Sk = sp.Matrix(shift_pow(k, n))
                Sig = sp.diag(*[(-1) ** i for i in range(n)])
                M = Sig * T.inv() * Sig * Sk
                # reality, by a Sturm count on the squarefree part
                cp = sp.Poly(M.charpoly(x).as_expr(), x)
                sqf = cp.sqf_part()
                assert sqf.count_roots() == sqf.degree(), ("nonreal", ys, k, n, cp)
                # nonnegativity, by the sign pattern of (-1)^n charpoly(-s) = prod (s + mu)
                q = sp.Poly(sp.expand((-1) ** n * cp.as_expr().subs(x, -s_)), s_)
                assert all(c >= 0 for c in q.all_coeffs()), ("negative eigenvalue", ys, k, n)
                # total nonnegativity of K S^k, swept over Fraction so it stays cheap
                Mf = [[Fraction(int(sp.Rational(M[i, j]).p), int(sp.Rational(M[i, j]).q))
                       for j in range(n)] for i in range(n)]
                for r in range(1, n + 1):
                    for I in combinations(range(n), r):
                        for J in combinations(range(n), r):
                            assert det_exact([[Mf[i][j] for j in J] for i in I]) >= 0, \
                                ("not TN", ys, k, n, I, J)
                # Sigma A Sigma = (-1)^{k+1} K S^k, so odd k makes A's spectrum that of K S^k
                A = -T.inv() * Sk
                assert sp.expand(Sig * A * Sig - (-1) ** (k + 1) * M) == sp.zeros(n, n), \
                    ("conjugation", ys, k, n)
                # det(mu T + S^k) = det T * charpoly_A(mu)
                lhs = sp.expand(sp.Matrix(n, n, lambda i, j: mu * T[i, j] + Sk[i, j]).det())
                rhs = sp.expand(T.det() * A.charpoly(mu).as_expr())
                assert sp.expand(lhs - rhs) == 0, ("pencil charpoly", ys, k, n)
                # the Moebius factorization, cleared of radicals
                coeffs = sp.Poly(A.charpoly(x).as_expr(), x).all_coeffs()[::-1]
                moebius = sum(c * p ** j * (1 - p) ** (n - j) for j, c in enumerate(coeffs))
                D = sp.Matrix(n, n, lambda i, j: p * T[i, j] + (1 - p) * Sk[i, j]).det()
                assert sp.expand(D - T.det() * moebius) == 0, ("moebius", ys, k, n)


if __name__ == "__main__":
    for N in (1, 2, 3, 4):
        for seed in (0, 1, 2):
            check_jacobi(N, seed)
    print("Jacobi complementary-minor identity and the block-permutation sign: OK")
    check_dual_jt()
    print("eq:dual-JT in the signed Lean coordinates: OK")
    check_pencil_matrix()
    print("eq:pencil-general as D_{n,k}(p) = det(p T + (1-p) S^k): OK")
    check_moebius_spectrum()
    print("Moebius spectrum, total nonnegativity of K S^k, the factorization: OK")
    print("ALL PASS")
