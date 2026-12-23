"""Paper section 3 (Staircase Toeplitz pencils and Sturm arrays), Lemma 3.  Is the
dual Jacobi-Trudi identity of `lem:jt-toda` true for n < k under the convention
B_j = 0 for j < 0?

The lemma asserts, for n,k >= 1,

    D_{n,k}(p) = det[B_{n-i+j}(p)]_{i,j=1..k}          (eq:staircase-intro)
               = det[c_{k+j-i}(p)]_{i,j=0..n-1}        (eq:Dnk-general)

with 1-p+p f(t) = sum (-1)^n c_n t^n and F_p = 1/(1-p+p f) = sum B_n t^n.  For
n < k the B-side acquires negative subscripts (at n=1, k=3 the (3,1) entry is
B_{-1}), so the identity is a genuine claim about the convention, not a
definition.  Checked symbolically in p over several symbols and all small (n,k).

Also checks the order shift used in `sec:0f1`: the zeros of phi_a carry Bessel
order a-1 while its critical points carry order a.
"""

import sympy as sp

t, p = sp.symbols("t p")

# Type-I Laguerre-Polya symbols f with simple positive zeros, f(0)=1.
# Truncations suffice: only finitely many Taylor coefficients are used.
SYMBOLS = {
    "(1-t)(1-t/2)": (1 - t) * (1 - t / 2),
    "(1-t)(1-t/2)(1-t/3)": (1 - t) * (1 - t / 2) * (1 - t / 3),
    "exp(-t)(1-t)": sp.exp(-t) * (1 - t),
    "0F1-like": 1 - t + t**2 / 12 - t**3 / 360,
}

MAXORD = 24


def coeffs(expr, n):
    """Taylor coefficients [x^0..x^n] of expr in t."""
    s = sp.series(expr, t, 0, n + 1).removeO()
    poly = sp.Poly(sp.expand(s), t)
    return [sp.simplify(poly.coeff_monomial(t**i)) for i in range(n + 1)]


def check_symbol(name, f):
    denom = 1 - p + p * f
    B = coeffs(sp.series(1 / denom, t, 0, MAXORD).removeO(), MAXORD - 1)
    # 1-p+p f = sum (-1)^n c_n t^n  =>  c_n = (-1)^n [t^n](1-p+p f)
    D = coeffs(denom, MAXORD - 1)
    c = [sp.simplify((-1) ** i * D[i]) for i in range(len(D))]

    def Bidx(j):
        return sp.Integer(0) if j < 0 else B[j]

    bad = []
    for k in range(1, 6):
        for n in range(1, 6):
            lhs = sp.Matrix(k, k, lambda i, j: Bidx(n - (i + 1) + (j + 1))).det()
            rhs = sp.Matrix(n, n, lambda i, j: c[k + j - i] if 0 <= k + j - i
                            else sp.Integer(0)).det()
            diff = sp.simplify(sp.expand(lhs - rhs))
            tag = "n<k" if n < k else "n>=k"
            if diff != 0:
                bad.append((n, k, tag, diff))
            else:
                print("    n=%d k=%d %-5s OK" % (n, k, tag))
    assert not bad, "identity FAILED for %s: %s" % (name, bad)


def check_bessel_order_shift():
    """Zeros of phi_a at j_{a-1,m}^2/4; critical points at j_{a,m}^2/4."""
    import mpmath as mp
    mp.mp.dps = 30
    # a >= 1 only: mpmath's besseljzero rejects negative order, and for
    # 0 < a < 1 the zeros of J_{a-1} are not reachable through it.  The order
    # shift being checked does not depend on a.
    for a in (mp.mpf(1), mp.mpf("2.5"), mp.mpf(4)):
        phi = lambda x: mp.hyp0f1(a, -x)
        dphi = lambda x: mp.diff(phi, x)
        for m in (1, 2, 3):
            x_zero = mp.besseljzero(a - 1, m) ** 2 / 4
            x_crit = mp.besseljzero(a, m) ** 2 / 4
            assert abs(phi(x_zero)) < mp.mpf("1e-20"), (a, m, phi(x_zero))
            assert abs(dphi(x_crit)) < mp.mpf("1e-18"), (a, m, dphi(x_crit))
        print("    a=%-4s zeros at order a-1, critical points at order a  OK" % a)


if __name__ == "__main__":
    print("dual Jacobi-Trudi with B_j = 0 (j < 0):")
    for name, f in SYMBOLS.items():
        print("  symbol %s" % name)
        check_symbol(name, f)
    print("\nsec:0f1 Bessel order shift:")
    check_bessel_order_shift()
    print("\nALL PASS: check_jt_negative_index")
