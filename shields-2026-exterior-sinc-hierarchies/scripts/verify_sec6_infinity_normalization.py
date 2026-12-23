"""Section 6, thm:exterior-cluster: the normalization used in the chart at infinity.

The finite-z disk argument needs R_k zero-free and D_{n,k} entire.  Neither holds
at w = 1/z = 0: eq:exterior-R-infty gives R_k(1/w) = w r_k(w) with r_k(0) = a_k,
so R_k(1/w)^{-n} has a pole of order n there, and D_{n,k}(1/w) has one too.  The
two cancel in eps_{n,k} exactly when

    deg_p D_{n,k} = n,

which is what this script asserts.  prop:degree-parity supplies it, via
deg P_{n,k} = n - k and D_{n,k} = p^k P_{n,k}; the same proposition's
sgn P_{n,k}(0) = (-1)^{k(n-k)} is checked alongside, since it is what forbids the
order at the origin from exceeding k.

The test symbol is a finite product, so it is a polynomial rather than a member
of the paper's class.  That is harmless only when the zero count is at least n:
below that the reciprocal's coefficients degenerate and ord_{p=0} D_{n,k} rises
to k + (n - N), which is a truncation artifact and not a statement about the
class, whose symbols carry infinitely many zeros.
"""
import sympy as sp

p, t = sp.symbols("p t")


def staircase(n, k, xs):
    f = sp.prod([(1 - t / x) for x in xs])
    F = sp.series(1 / (1 - p + p * f), t, 0, n + k + 2).removeO()
    B = [sp.expand(F).coeff(t, m) for m in range(n + k + 1)]
    M = sp.Matrix(k, k, lambda i, j: B[n - (i + 1) + (j + 1)])
    return sp.Poly(sp.expand(sp.simplify(M.det())), p)


def check(n, k, xs):
    assert len(xs) >= n, "symbol needs at least n zeros; see the module docstring"
    d = staircase(n, k, xs)
    coeffs = list(reversed(d.all_coeffs()))
    order = min(m for m, c in enumerate(coeffs) if c != 0)
    assert d.degree() == n, "deg_p D_{%d,%d} = %d, want %d" % (n, k, d.degree(), n)
    assert order == k, "ord_{p=0} D_{%d,%d} = %d, want %d" % (n, k, order, k)
    assert sp.sign(coeffs[k]) == (-1) ** (k * (n - k)), \
        "sgn P_{%d,%d}(0) disagrees with prop:degree-parity" % (n, k)
    return d.degree(), order


def main():
    sets = {
        "integers":  [sp.Integer(i) for i in range(1, 15)],
        "irregular": [sp.Rational(1, 2), 1, sp.Rational(5, 2), 4, 6, 9, 12,
                      sp.Rational(27, 2), 16, 19, 23, 28, 33, 40],
    }
    for name, xs in sets.items():
        for k in (1, 3, 5):
            for n in (k, k + 1, k + 2, k + 3, k + 5):
                deg, order = check(n, k, xs)
                print("  %-9s k=%d n=%-2d  deg_p D = %-2d  ord_0 D = %d" %
                      (name, k, n, deg, order))
    print("\nALL PASS -- deg_p D_{n,k} = n, so w^n D_{n,k}(1/w) is holomorphic and")
    print("nonzero at w = 0 and cancels the order-n pole of R_k(1/w)^{-n}.")


if __name__ == "__main__":
    main()
