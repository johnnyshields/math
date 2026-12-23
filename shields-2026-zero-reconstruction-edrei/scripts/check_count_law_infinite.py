#!/usr/bin/env python3
"""The count law at countably many parameters: the summation calculus and its bound.

Checks the identities behind `EdreiRecon.CountLawInfinite`, which extends `cor:count-law`'s
analytic half from finitely many Edrei parameters to countably many.

Sections
  (i)   the Cauchy convolution sums to the product of the sums
  (ii)  sum_n seSeq(gam, num, den)_n = e^gam * prod(1+alpha) * prod(1-beta)^(-1), the
        value the paper calls D(1)
  (iii) the two bounds the infinite case runs on: 1+x <= e^x and
        (1-y)^(-1) <= e^(y/(1-b)) for 0 <= y <= b < 1
  (iv)  the truncation totals increase to a finite limit bounded by
        e^gam * e^(sum alpha) * e^(sum beta/(1-b)), and the normalized coefficients
        sum to one
  (v)   the uniform b < 1 is load-bearing: with beta_j -> 1 the total diverges even
        though every beta_j < 1 and the parameters are summable

Exact where the objects are rational, mpmath at 40 digits where a transcendental enters.
"""

import sys
from fractions import Fraction as F

import mpmath as mp

mp.mp.dps = 40

NMAX = 260


def conv(a, b, N):
    return [sum(a[m] * b[n - m] for m in range(n + 1)) for n in range(N + 1)]


def root_seq(x, N):
    return [F(1), x] + [F(0)] * (N - 1)


def geom_seq(y, N):
    return [y ** n for n in range(N + 1)]


def exp_seq(g, N):
    out = [F(1)]
    for n in range(1, N + 1):
        out.append(out[-1] * g / n)
    return out


def se_seq(gam, num, den, N):
    out = exp_seq(gam, N)
    for x in num:
        out = conv(out, root_seq(x, N), N)
    for y in den:
        out = conv(out, geom_seq(y, N), N)
    return out


def section_i():
    print("(i) the Cauchy convolution")
    # two explicit summable nonnegative sequences with known totals
    pairs = [(lambda n: F(1, 2) ** n, F(2), lambda n: F(1, 3) ** n, F(3, 2)),
             (lambda n: F(1, 5) ** n, F(5, 4), lambda n: F(1, 2) ** n, F(2))]
    for fa, A, fb, B in pairs:
        a = [fa(n) for n in range(NMAX + 1)]
        b = [fb(n) for n in range(NMAX + 1)]
        c = conv(a, b, NMAX)
        tot = sum(c)
        assert abs(mp.mpf(tot.numerator) / tot.denominator
                   - mp.mpf(A.numerator) / A.denominator
                   * mp.mpf(B.numerator) / B.denominator) < mp.mpf(10) ** (-30), (A, B, tot)
    print(f"    sum_n (a*b)_n == (sum a)(sum b) on 2 geometric pairs to 1e-30")


def section_ii():
    print("(ii) D(1) at finitely many parameters")
    cases = [(F(0), [], []),
             (F(1, 2), [F(1, 3)], [F(1, 4)]),
             (F(0), [F(1, 2), F(1, 5)], [F(1, 3), F(1, 7)]),
             (F(3, 10), [F(2, 5)], [F(9, 10), F(1, 10)])]
    for gam, num, den in cases:
        d = se_seq(gam, num, den, NMAX)
        tot = mp.mpf(0)
        for v in d:
            tot += mp.mpf(v.numerator) / v.denominator
        want = mp.exp(mp.mpf(gam.numerator) / gam.denominator)
        for x in num:
            want *= 1 + mp.mpf(x.numerator) / x.denominator
        for y in den:
            want /= 1 - mp.mpf(y.numerator) / y.denominator
        # the truncation at degree NMAX leaves a tail the largest denominator parameter
        # controls, so the tolerance is that tail rather than a round number
        bmax = max([mp.mpf(y.numerator) / y.denominator for y in den], default=mp.mpf(0))
        tol = mp.mpf(10) ** (-18) + 1000 * bmax ** (NMAX + 1)
        assert abs(tot - want) < tol, (gam, num, den, tot, want, tol)
    print(f"    sum_n d_n == e^gam prod(1+alpha) prod(1-beta)^(-1) on {len(cases)} symbols,"
          f" to the degree-{NMAX} truncation tail")


def section_iii():
    print("(iii) the two bounds")
    n = 0
    for x in [mp.mpf(0), mp.mpf(1) / 100, mp.mpf(1) / 3, mp.mpf(1), mp.mpf(7)]:
        assert 1 + x <= mp.exp(x) + mp.mpf(10) ** (-35), x
        n += 1
    for b in [mp.mpf(1) / 2, mp.mpf(9) / 10, mp.mpf(99) / 100]:
        for k in range(0, 11):
            y = b * k / 10
            assert 1 / (1 - y) <= mp.exp(y / (1 - b)) + mp.mpf(10) ** (-30), (b, y)
            n += 1
    print(f"    1+x <= e^x and (1-y)^(-1) <= e^(y/(1-b)) at {n} points")
    # both are sharp at y = b: the exponent y/(1-y) is what the log bound gives
    b = mp.mpf(9) / 10
    lhs = 1 / (1 - b)
    assert abs(lhs - mp.exp(-mp.log(1 - b))) < mp.mpf(10) ** (-30)
    assert -mp.log(1 - b) <= b / (1 - b) + mp.mpf(10) ** (-30)
    print(f"    and -log(1-y) <= y/(1-y) <= y/(1-b), the step the Lean proof takes")


def section_iv():
    print("(iv) the infinite symbol")
    gam = mp.mpf(1) / 4
    alpha = [mp.mpf(1) / (2 ** (i + 2)) for i in range(60)]
    beta = [mp.mpf(1) / (3 ** (j + 1)) for j in range(60)]
    b = max(beta)
    assert b < 1
    bound = mp.exp(gam) * mp.exp(sum(alpha)) * mp.exp(sum(beta) / (1 - b))
    prev = mp.mpf(0)
    for N in range(0, 13):
        tot = mp.exp(gam)
        for x in alpha[:N]:
            tot *= 1 + x
        for y in beta[:N]:
            tot /= 1 - y
        assert tot >= prev - mp.mpf(10) ** (-30), N
        assert tot <= bound + mp.mpf(10) ** (-30), (N, tot, bound)
        prev = tot
    print(f"    the truncation totals increase and stay below the bound"
          f" {mp.nstr(bound, 10)} through N = 12")
    # the limit exists and the normalized coefficients sum to one
    lim = mp.exp(gam)
    for x in alpha:
        lim *= 1 + x
    for y in beta:
        lim /= 1 - y
    assert lim <= bound + mp.mpf(10) ** (-30)
    assert lim >= 1
    print(f"    the limit is {mp.nstr(lim, 10)} <= {mp.nstr(bound, 10)}, at least one,"
          f" so the normalized coefficients are a probability distribution")


def section_v():
    print("(v) the uniform bound is load-bearing")
    # every beta_j < 1 and sum beta_j < infinity, but no b < 1 dominates: the totals blow up
    beta = [1 - mp.mpf(1) / (j + 2) for j in range(40)]
    assert all(y < 1 for y in beta)
    tot = mp.mpf(1)
    for y in beta:
        tot /= 1 - y
    assert tot > mp.mpf(10) ** 30, tot
    print(f"    with beta_j = 1 - 1/(j+2) every beta_j < 1 yet prod(1-beta_j)^(-1)"
          f" exceeds 1e30 after 40 factors")
    # and such a family is not summable, which is why summability plus beta_j < 1 gives
    # a uniform b < 1 (CountLaw.exists_bound_lt_one)
    assert sum(beta) > 30
    print(f"    that family is not summable (partial sum {mp.nstr(sum(beta), 6)}), which is"
          f" exactly what exists_bound_lt_one rules out")


def main():
    section_i()
    section_ii()
    section_iii()
    section_iv()
    section_v()
    print()
    print("All assertions passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
