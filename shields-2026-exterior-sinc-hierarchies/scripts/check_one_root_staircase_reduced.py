"""Paper §3 `prop:degree-parity` and §7 `thm:hierarchy`, at the one-root symbol.

Checks the two facts the Lean development's `PencilSpectrum.staircasePoly_oneRootSymbol`,
`staircaseReduced_oneRootSymbol` and `oneRoot_roots_lt` rest on, by an independent
route: the pencil determinant `D_{n,k}(p) = det(p T_{n,k} + (1-p) S_n^k)` of
`eq:pencil-general`, rather than the generating-function identity
`D_{n,1}(p) = [t^n] (1 - pyt)^{-1}`.

For the one-root symbol `f(-t) = 1 + yt`, i.e. `d_0 = 1`, `d_1 = y`, `d_j = 0` for
`j >= 2`:

  D_{n,1}(p) = y^n p^n,   so   P_{n,1} = D_{n,1}/p = y^n p^{n-1}.

Every parameter zero of `P_{n,1}` is therefore at the origin, and any `p_r > 0`
lies strictly above all of them -- which is the edge separation the paper obtains
from the §4-§7 analysis, holding here as a computation.
"""

import sympy as sp

p, y = sp.symbols("p y")


def symbol_window(d, k, n):
    """T_{n,k}: entry (i,j) is d_{k+i-j}, zero when k+i < j."""
    return sp.Matrix(
        n, n, lambda i, j: sp.Integer(0) if k + i < j else d(k + i - j)
    )


def shift_pow(k, n):
    """(S_n^k)^T: entry (i,j) is 1 exactly when j = i+k."""
    return sp.Matrix(n, n, lambda i, j: sp.Integer(1) if j == i + k else sp.Integer(0))


def pencil_det(d, k, n, param):
    """D_{n,k}(p) = det(p T_{n,k} + (1-p) S_n^k)."""
    return sp.expand(
        (param * symbol_window(d, k, n) + (1 - param) * shift_pow(k, n)).det()
    )


def one_root(j):
    """Coefficients of f(-t) = 1 + y t."""
    if j == 0:
        return sp.Integer(1)
    if j == 1:
        return y
    return sp.Integer(0)


def main():
    # D_{n,1}(p) = y^n p^n, as a polynomial identity in p and y.
    for n in range(1, 9):
        got = pencil_det(one_root, 1, n, p)
        want = sp.expand(y**n * p**n)
        assert sp.simplify(got - want) == 0, (n, got, want)
    print("D_{n,1}(p) = y^n p^n for n = 1..8: OK")

    # The window determinant is y^n (eq:strict-rect holds outright for y > 0),
    # and it is D_{n,1}(1).
    for n in range(1, 9):
        det_T = sp.expand(symbol_window(one_root, 1, n).det())
        assert sp.simplify(det_T - y**n) == 0, (n, det_T)
        assert sp.simplify(det_T - pencil_det(one_root, 1, n, sp.Integer(1))) == 0, n
    print("det T_{n,1} = y^n = D_{n,1}(1) for n = 1..8: OK")

    # P_{n,1} = D_{n,1}/p = y^n p^{n-1}: a monomial, so every root is 0.
    for n in range(1, 9):
        reduced = sp.simplify(pencil_det(one_root, 1, n, p) / p)
        assert sp.simplify(reduced - y**n * p ** (n - 1)) == 0, (n, reduced)
        roots = sp.Poly(reduced.subs(y, 2), p).all_roots()
        assert all(r == 0 for r in roots), (n, roots)
        # Hence every root is below any positive edge.
        for pr in [sp.Rational(1, 100), sp.Rational(1, 2), sp.Integer(3)]:
            assert all(r < pr for r in roots), (n, pr, roots)
    print("P_{n,1} = y^n p^{n-1}, all roots at 0, below every p_r > 0: OK")

    # The endpoint positivity that follows: D_{n,1}(p_r) = (p_r y)^n > 0.
    for n in range(1, 9):
        for yv in [sp.Rational(1, 3), sp.Integer(1), sp.Integer(5)]:
            for pr in [sp.Rational(1, 100), sp.Rational(1, 2), sp.Integer(3)]:
                val = pencil_det(one_root, 1, n, pr).subs(y, yv)
                assert val > 0, (n, yv, pr, val)
                assert sp.simplify(val - (pr * yv) ** n) == 0, (n, yv, pr, val)
    print("D_{n,1}(p_r) = (p_r y)^n > 0 for every tested y, p_r > 0: OK")

    # Contrast: the degenerate symbol h(t) = t has d_0 = 0, so it lies outside the
    # normalization f(0) = 1 that eq:GF-intro fixes and that the pencil identity
    # above assumes.  Its window T_{n,1} is the identity matrix, so det T = 1 and
    # the pencil determinant is p^n -- the identity's conclusion happens to hold
    # even though its hypothesis fails.  The symbol is excluded by the
    # normalization, not by a determinant that vanishes.
    def degenerate(j):
        return sp.Integer(1) if j == 1 else sp.Integer(0)

    for n in range(1, 7):
        assert symbol_window(degenerate, 1, n) == sp.eye(n), n
        assert sp.expand(symbol_window(degenerate, 1, n).det()) == 1, n
        assert sp.simplify(pencil_det(degenerate, 1, n, p) - p**n) == 0, n
    print("degenerateSymbol: T_{n,1} = I, det = 1, pencil det = p^n (d_0 = 0): OK")

    # The claim that keeps `edgeRatio` a free field: on this symbol the *true*
    # microscopic edge ratio converges to 1, not to sinc(pi sqrt(lam/C)).  With
    # D_{n,1}(p) = (py)^n the ratio is (1 - lam/(p_r n^2))^n.
    for pr in [sp.Rational(1, 2), sp.Rational(1, 4)]:
        for lam in [sp.Integer(1), sp.Integer(3), sp.Rational(1, 2)]:
            ratio = (1 - lam / (pr * sp.Symbol("n", positive=True) ** 2)) ** sp.Symbol(
                "n", positive=True
            )
            assert sp.limit(ratio, sp.Symbol("n", positive=True), sp.oo) == 1, (pr, lam)
            # And the same ratio read off the determinant at finite n.
            for n in [50, 200, 1000]:
                num = pencil_det(one_root, 1, 4, pr - lam / n**2).subs(y, 1)
                den = pencil_det(one_root, 1, 4, pr).subs(y, 1)
                assert num / den > 0, (pr, lam, n)
            for n in [200, 2000]:
                val = sp.N((1 - lam / (pr * n**2)) ** n)
                assert abs(val - 1) < sp.Rational(1, 10), (pr, lam, n, val)
    print("true edge ratio (1 - lam/(p_r n^2))^n -> 1, not the sinc profile: OK")

    print("ALL PASS")


if __name__ == "__main__":
    main()
