"""Index bookkeeping for the pencil identities of Section 5, checked before formalization.

Four checks, all on the staircase minor
    D_{n,k}(p) = det[B_{n+j-i}(p)]_{i,j=0}^{k-1},   B_m = 0 for m < 0,
with B_m the coefficients of F_p = 1/(1 - p h), h = 1 - f, f(-t) = sum_m d_m t^m.

1. `eq:pencil-matrix`: [c_{k+j-i}(p)] = p T_{n,k} + (1-p) S_n^k, and the paper's
   claim that its determinant is D_{n,k}(p).
2. `eq:Toda-new`: D_{n,k}^2 = D_{n+1,k} D_{n-1,k} + D_{n,k-1} D_{n,k+1}, as an
   identity in the free entries B_{n-k}, ..., B_{n+k}.  This fixes which
   (k+1) x (k+1) matrix Desnanot-Jacobi is applied to, and which corner minor is
   which.
3. The order of D_{n,k} at p = 0.  The paper reads the coefficient of p^k off a
   Laplace expansion of `eq:pencil-matrix` and gets det T_{k,n}.  The route taken
   in the Lean proof instead evaluates P_{n,k} = D_{n,k}/p^k at p = 0 directly on
   the B-side; the two must agree, up to the sign computed here:
       P_{n,k}(0) = (-1)^{k(n+1)} det T_{k,n},
   equivalently sgn P_{n,k}(0) = (-1)^{k(n-k)}, which is the endpoint sign quoted
   in the proof of `thm:sturm`.
4. `prop:degree-parity-new`'s two conclusions on a concrete Polya-frequency
   symbol: deg P_{n,k} = n - k with all zeros in (0,1) for odd k, and
   D_{n,k}(p) > 0 on (0,1) for even k.
"""

import itertools

import sympy as sp

p = sp.Symbol("p")


def pencil_coeffs(d, N, pv=p):
    """B_0, ..., B_N for the symbol coefficients d (d[0] = 1)."""
    t = sp.Symbol("t")
    h = sum((-1) ** (j + 1) * d[j] * t**j for j in range(1, len(d)))
    F = sp.series(1 / (1 - pv * h), t, 0, N + 1).removeO()
    F = sp.Poly(sp.expand(F), t)
    return [sp.expand(F.coeff_monomial(t**m)) for m in range(N + 1)]


def staircase(B, n, k):
    """D_{n,k} = det[B_{n+j-i}], with B_m = 0 for m < 0."""
    if k == 0:
        return sp.Integer(1)
    M = sp.Matrix(
        k, k, lambda i, j: B[n + j - i] if 0 <= n + j - i < len(B) else sp.Integer(0)
    )
    return sp.expand(M.det())


def T_window(d, n, k):
    """T_{k,n} = [d_{n+j-i}]_{i,j=0}^{k-1}, with d_m = 0 outside range."""
    def entry(i, j):
        m = n + j - i
        return d[m] if 0 <= m < len(d) else sp.Integer(0)

    return sp.Matrix(k, k, entry)


# ---------------------------------------------------------------- check 1

def check_pencil_matrix():
    """[c_{k+j-i}(p)] = p T_{n,k} + (1-p) S_n^k has determinant D_{n,k}(p)."""
    for n, k in [(1, 1), (2, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 4)]:
        d = [sp.Integer(1)] + [sp.Symbol(f"d{j}") for j in range(1, n + k + 2)]
        B = pencil_coeffs(d, n + k + 1)

        # c_0 = 1, c_m = p d_m for m >= 1; the pencil matrix is [c_{k+j-i}].
        def c(m):
            if m < 0:
                return sp.Integer(0)
            if m == 0:
                return sp.Integer(1)
            return p * d[m]

        C = sp.Matrix(n, n, lambda i, j: c(k + j - i))

        T = sp.Matrix(
            n, n, lambda i, j: d[k + j - i] if 0 <= k + j - i < len(d) else sp.Integer(0)
        )
        S = sp.Matrix(n, n, lambda i, j: 1 if i == j + 1 else 0)  # nilpotent lower shift
        assert sp.expand(sp.Matrix(C - (p * T + (1 - p) * S**k))) == sp.zeros(n, n), (n, k)

        lhs = sp.expand(C.det())
        rhs = staircase(B, n, k)
        assert sp.simplify(lhs - rhs) == 0, (n, k, lhs, rhs)
    print("check 1  eq:pencil-matrix  = p T_{n,k} + (1-p) S_n^k, det = D_{n,k}   PASS")


# ---------------------------------------------------------------- check 2

def check_toda():
    """eq:Toda-new as a polynomial identity in free entries B_{n-k},...,B_{n+k}.

    Free entries: the identity does not use that the B_m come from a pencil, so
    treating them as independent indeterminates is the strongest form and is what
    Desnanot-Jacobi actually proves.
    """
    for n, k in [(1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (4, 2), (3, 3), (4, 3), (5, 4)]:
        top = n + k + 1
        B = [sp.Integer(1)] + [sp.Symbol(f"B{m}") for m in range(1, top + 1)]
        lhs = staircase(B, n, k) ** 2
        rhs = (
            staircase(B, n + 1, k) * staircase(B, n - 1, k)
            + staircase(B, n, k - 1) * staircase(B, n, k + 1)
        )
        assert sp.expand(lhs - rhs) == 0, (n, k)
    print("check 2  eq:Toda-new  D_{n,k}^2 = D_{n+1,k}D_{n-1,k} + D_{n,k-1}D_{n,k+1}  PASS")


def check_toda_corners():
    """The four corner minors of the (k+1)x(k+1) staircase matrix at offset n.

    Deleting row/column 0 or row/column k from M = [B_{n+j-i}]_{i,j=0}^{k} gives
    D_{n,k} (both diagonal corners), D_{n+1,k} (delete row k, column 0) and
    D_{n-1,k} (delete row 0, column k); deleting both rows and both columns gives
    D_{n,k-1}, and det M = D_{n,k+1}.  This is the assignment the Lean proof
    hard-codes, so it is checked symbolically rather than assumed.
    """
    for n, k in [(1, 1), (2, 1), (3, 2), (4, 2), (4, 3), (5, 3)]:
        top = n + k + 1
        B = [sp.Integer(1)] + [sp.Symbol(f"B{m}") for m in range(1, top + 1)]

        def b(m):
            return B[m] if 0 <= m < len(B) else sp.Integer(0)

        M = sp.Matrix(k + 1, k + 1, lambda i, j: b(n + j - i))
        keep_lo = list(range(1, k + 1))   # delete index 0
        keep_hi = list(range(0, k))       # delete index k

        assert sp.expand(M.det() - staircase(B, n, k + 1)) == 0, ("det", n, k)
        assert sp.expand(M[keep_lo, keep_lo].det() - staircase(B, n, k)) == 0, ("00", n, k)
        assert sp.expand(M[keep_hi, keep_hi].det() - staircase(B, n, k)) == 0, ("ll", n, k)
        assert sp.expand(M[keep_hi, keep_lo].det() - staircase(B, n + 1, k)) == 0, ("l0", n, k)
        assert sp.expand(M[keep_lo, keep_hi].det() - staircase(B, n - 1, k)) == 0, ("0l", n, k)
        assert sp.expand(M[keep_lo[:-1], keep_lo[:-1]].det() - staircase(B, n, k - 1)) == 0, (
            "int", n, k)
    print("check 2b corner minors of the (k+1)x(k+1) staircase window            PASS")


# ---------------------------------------------------------------- check 3

def check_order_at_zero():
    """P_{n,k}(0) = (-1)^{k(n+1)} det T_{k,n}, and the p^k coefficient of D_{n,k}."""
    for n, k in [(1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (4, 2), (3, 3), (4, 3), (5, 3)]:
        d = [sp.Integer(1)] + [sp.Symbol(f"d{j}") for j in range(1, n + k + 2)]
        B = pencil_coeffs(d, n + k + 1)
        D = sp.Poly(staircase(B, n, k), p)

        # order exactly k
        assert all(D.coeff_monomial(p**m) == 0 for m in range(k)), (n, k)
        ck = sp.expand(D.coeff_monomial(p**k))
        assert ck != 0, (n, k)

        detT = sp.expand(T_window(d, n, k).det())
        assert sp.expand(ck - (-1) ** (k * (n + 1)) * detT) == 0, (n, k, ck, detT)

        # P_{n,k}(0) is that same coefficient, and equals det of the h-coefficients
        P = sp.simplify(sp.expand(staircase(B, n, k) / p**k))
        assert sp.expand(P.subs(p, 0) - ck) == 0, (n, k)

        H = sp.Matrix(
            k, k,
            lambda i, j: (-1) ** (n + j - i + 1) * d[n + j - i]
            if 0 <= n + j - i < len(d) else sp.Integer(0),
        )
        assert sp.expand(H.det() - ck) == 0, (n, k)

        # the sign quoted in the proof of thm:sturm
        assert (-1) ** (k * (n + 1)) == (-1) ** (k * (n - k)), (n, k)
    print("check 3  P_{n,k}(0) = (-1)^{k(n+1)} det T_{k,n} = (-1)^{k(n-k)} |T_{k,n}|  PASS")


# ---------------------------------------------------------------- check 4

def check_parity_conclusions():
    """prop:degree-parity-new on f(-t) = prod (1 + y_i t), a finite PF symbol.

    Both hypotheses are tested rather than assumed: the conclusions are asserted
    only on the (n, k) with Delta_{n,k} > 0 and Delta_{k,n} > 0, and the strata
    where Delta_{k,n} = 0 are collected to confirm that the second hypothesis is
    load-bearing for the exactness clause -- there P_{n,k}(0) = 0, so the order at
    p = 0 exceeds k and a zero escapes the open interval.
    """
    tested = degenerate = 0
    for ys in ([sp.Rational(1, 2), 1, 2, 3], [1, 1, 2, 5, 7, sp.Rational(3, 2), 4, 9]):
        t = sp.Symbol("t")
        N = len(ys)
        top = 12
        poly = sp.Poly(sp.expand(sp.prod([1 + y * t for y in ys])), t)
        d = [poly.coeff_monomial(t**j) for j in range(N + 1)] + [sp.Integer(0)] * top
        B = pencil_coeffs(d, top)
        for k in range(1, 5):
            for n in range(k, min(k + 4, 9)):
                D = sp.Poly(staircase(B, n, k), p)
                P = sp.Poly(sp.cancel(staircase(B, n, k) / p**k), p)
                dnk = T_window(d, k, n).det()   # Delta_{n,k} = det[d_{k+j-i}]_{n x n}
                dkn = T_window(d, n, k).det()   # Delta_{k,n} = det[d_{n+j-i}]_{k x k}
                assert P.degree() <= n - k, (ys, n, k)
                if dkn == 0:
                    assert P.eval(0) == 0, (ys, n, k)
                    degenerate += 1
                    continue
                assert dnk > 0 and dkn > 0, (ys, n, k, dnk, dkn)
                tested += 1
                assert P.eval(0) != 0, (ys, n, k)
                if k % 2 == 1:
                    assert P.degree() == n - k, (ys, n, k, P.degree())
                    roots = sp.Poly(P, p).all_roots()
                    assert len(roots) == n - k
                    for r in roots:
                        assert r.is_real and 0 < r < 1, (ys, n, k, r)
                else:
                    for q in [sp.Rational(a, 40) for a in range(1, 40)]:
                        assert D.eval(q) > 0, (ys, n, k, q)
    print(f"         ({tested} strata satisfy both hypotheses; on {degenerate} strata "
          f"Delta_{{k,n}} = 0 and P_{{n,k}}(0) = 0, so the hypothesis is load-bearing)")
    print("check 4  odd k: deg P = n-k, zeros in (0,1);  even k: D_{n,k} > 0 on (0,1)  PASS")


if __name__ == "__main__":
    check_pencil_matrix()
    check_toda()
    check_toda_corners()
    check_order_at_zero()
    check_parity_conclusions()
    print("ALL PASS")
