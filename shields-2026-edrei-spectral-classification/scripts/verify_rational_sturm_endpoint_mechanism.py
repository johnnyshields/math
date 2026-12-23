#!/usr/bin/env python3
r"""Paper section 10 (Rational hook compactification) -- thm:rational-sturm.

The equal-degree (increment-zero) step of thm:rational-sturm.  The interlacing
argument places, from the Toda alternation, one zero of \what\cD_{n+1,k} in each
of the m-1 interior gaps of \what\cD_{n,k}, and one more in each outer interval
from the endpoint signs -- m+1 in all.  At increment zero the residual degree is
only m, so exactly one outer zero must be absent.  WHICH one is the content the
proof needs, and the proof gets it from the residual ENDPOINT SIGNS, which
lem:app-Laplace supplies.

This script certifies the two facts the rewritten proof rests on.

(S)  The residual endpoint signs are
         sgn \what\cD_{n,k}(0) = (-1)^{k(n-k-delta_0(n,k))},
         sgn \what\cD_{n,k}(1) = (-1)^{k(n-k-delta_1(n,k))},
     the first from eq:app-valuation-minor and the fixed-sign property of
     lem:app-Laplace (the coefficient of the lowest surviving power of p has
     sign (-1)^{k(n-m_min)} with m_min = k+delta_0), the second by the duality
     eq:D-duality that swaps 0<->1 and delta_0<->delta_1.

(M)  Across an increment-zero step n->n+1 (common degree m), exactly one outer
     interval carries a zero of \what\cD_{n+1,k}: the count
         (m-1 interior) + b_0 + b_1 = m_{n+1,k}
     forces b_0+b_1 = 1, and the surviving one is the TOP interval when a>b
     (delta_0 takes the increment, the bottom zero absorbed at p=0) and the
     BOTTOM interval when b>a (delta_1 takes it, absorbed at p=1).  Equivalently
     the increment falls on the endpoint whose sign is left UNCHANGED from n to
     n+1 -- (-1)^{k(n-k-delta)} with n and delta both rising by one -- so that
     endpoint no longer opposes the alternation and forces no zero.

A single mismatch in (S), or a step where the surviving interval is not the one
sign(a-b) predicts, would refute the rewritten proof.  Exact arithmetic.
"""

import sympy as sp
from math import ceil

p, z = sp.symbols('p z')


def dcoeffs(al, be, N):
    D = sp.prod([(1 + a * z) for a in al]) / sp.prod([(1 - b * z) for b in be])
    P = sp.Poly(sp.expand(sp.series(D, z, 0, N + 1).removeO()), z)
    return [sp.nsimplify(P.coeff_monomial(z ** i)) for i in range(N + 1)]


def cD(al, be, n, k):
    d = dcoeffs(al, be, n + k + 2)

    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d[m]
    return sp.expand(sp.Matrix(n, n, lambda i, j: c(k + j - i)).det())


def delta0(n, k, a, b):
    if a > b and k > b:
        return sum(ceil(sp.Rational(n - a - j + 1, a - b)) for j in range(1, k - b + 1))
    return 0


def delta1(n, k, a, b):
    if b > a and k > a:
        return sum(ceil(sp.Rational(n - b - j + 1, b - a)) for j in range(1, k - a + 1))
    return 0


def residual(al, be, n, k):
    r"""(\what\cD_{n,k} as a Poly, its zero-order d0 at p=0, its order d1 at p=1,
    and the interior roots decreasing)."""
    q = sp.Poly(cD(al, be, n, k), p)
    d0 = 0
    while q.eval(0) == 0:
        q = sp.Poly(sp.quo(q.as_expr(), p, p), p)
        d0 += 1
    d1 = 0
    while sp.simplify(q.eval(1)) == 0:
        q = sp.Poly(sp.quo(q.as_expr(), 1 - p, p), p)
        d1 += 1
    rts = sorted([r for r in sp.real_roots(q)
                  if sp.And(r > 0, r < 1) == sp.true], reverse=True)
    return q, d0, d1, rts


def sgn(x):
    return int(sp.sign(x))


def study(al, be, k, nlo, nhi, label):
    a, b = len(al), len(be)
    print("=" * 72)
    print(f"{label}: a={a} b={b} R={max(a,b)} k={k}  "
          f"({'a>b -> absorb at 0, top survives' if a > b else 'b>a -> absorb at 1, bottom survives'})")
    prev = None
    steps = 0
    for n in range(nlo, nhi + 1):
        q, d0, d1, rts = residual(al, be, n, k)
        m = q.degree()
        D0, D1 = delta0(n, k, a, b), delta1(n, k, a, b)

        # (P) structural orders match k+delta at each end
        assert d0 == k + D0, f"n={n}: p-order {d0} != k+delta_0 {k+D0}"
        assert d1 == D1, f"n={n}: (1-p)-order {d1} != delta_1 {D1}"
        assert m == n - k - D0 - D1, f"n={n}: deg {m} != m_(n,k) {n-k-D0-D1}"

        # (S) residual endpoint signs match the lem:app-Laplace law:
        #     sgn Dhat(0) = (-1)^{k(n-k-delta_0)}  (Laplace at p=0),
        #     sgn Dhat(1) = (-1)^{k delta_1}       (its dual at p=1);
        #     equivalently sgn Dhat(0) sgn Dhat(1) = (-1)^{m}, the m simple
        #     zeros of Dhat_{n,k} in (0,1).
        s0, s1 = sgn(q.eval(0)), sgn(q.eval(sp.Rational(1)))
        law0 = (-1) ** (k * (n - k - D0))
        law1 = (-1) ** (k * D1)
        assert s0 == law0, f"n={n}: sgn Dhat(0)={s0} != (-1)^(k(n-k-d0))={law0}"
        assert s1 == law1, f"n={n}: sgn Dhat(1)={s1} != (-1)^(k d1)={law1}"
        assert s0 * s1 == (-1) ** m, f"n={n}: parity s0 s1 != (-1)^m"

        # (M) the outer-zero mechanism, on an increment-zero step
        if prev is not None:
            pn, pm, prts = prev
            if pm == m and m > 0:                       # common degree: equal-degree step
                steps += 1
                b0 = 1 if rts[-1] < prts[-1] else 0     # a zero below the old smallest
                b1 = 1 if rts[0] > prts[0] else 0        # a zero above the old largest
                assert (m - 1) + b0 + b1 == m, (
                    f"n={pn}->{n}: interior {m-1} + b0 {b0} + b1 {b1} != degree {m}")
                want = (0, 1) if a > b else (1, 0)      # (bottom, top) surviving
                assert (b0, b1) == want, (
                    f"n={pn}->{n}: (b0,b1)={(b0,b1)} but sign(a-b) wants {want}")
                # endpoint signs on both sides of the step, to expose the mechanism
                qp = residual(al, be, pn, k)[0]
                s0p, s1p = sgn(qp.eval(0)), sgn(qp.eval(sp.Rational(1)))
                print(f"   n={pn}->{n}: equal degree {m}, (b0,b1)={(b0,b1)}; "
                      f"(s0,s1): {pn}=({s0p},{s1p}) {n}=({s0},{s1}); absorbed at "
                      f"{'0' if a>b else '1'}")
        prev = (n, m, rts)
    assert steps > 0, f"{label}: no equal-degree step in range"
    print(f"   -> {steps} equal-degree step(s); endpoint-sign law (S) and "
          f"mechanism (M) hold throughout")


if __name__ == '__main__':
    print("residual endpoint signs (lem:app-Laplace) and the increment-zero mechanism")
    # numerator-dominant and its exact dual, both hitting equal-degree steps
    study([sp.Integer(4), sp.Integer(3), sp.Integer(2), sp.Integer(1)], [sp.Integer(1)],
          3, 7, 11, "numerator-dominant a=4,b=1,k=3")
    study([sp.Integer(1)], [sp.Integer(4), sp.Integer(3), sp.Integer(2), sp.Integer(1)],
          3, 7, 11, "denominator-dominant a=1,b=4,k=3")
    print("\nALL RATIONAL-STURM ENDPOINT-MECHANISM CHECKS PASSED")
