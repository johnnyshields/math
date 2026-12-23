#!/usr/bin/env python3
"""Check eq:scalar-moments and eq:exact-power-sums (paper Sec. 10, thm:scalar-exact).

The Lean non-vacuity witness `ExtSinc.power_sum_eq_degenerate` instantiates the hypotheses of
`ExtSinc.power_sum_eq` at the degenerate symbol h(t) = t, where every term is zero.  That
certifies consistency but not content.  This script supplies the content, on symbols whose
reversed array has genuine nonzero roots.

With h = 1 - f, chi the compositional inverse (h(chi(w)) = w), q = chi/w and p = 1/q:

    m_ell     = [w^(ell-1)] (q'(w) p(w))          = [t^ell] (t/h(t))^ell      (eq:scalar-moments)
    gamma_ell = m_ell - [w^(ell-1)] (chi''(w)/chi'(w))
    sum_j rho_{n,j}^ell = n * m_ell + gamma_ell   for 1 <= ell <= n           (eq:exact-power-sums)

where rho_{n,j} are the roots of the reversed array Q~_n, whose w^j coefficient is
d_1^(-n) [t^n] h(t)^(n-j).

Everything is exact rational coefficient arithmetic -- no floating point anywhere, and no root
extraction, the power sums being read off the coefficients by Newton's identity.  The final
block confirms the range hypothesis ell <= n is load-bearing by exhibiting a failure at
ell = n+1.
"""

import sys
from fractions import Fraction

N = 20  # number of series coefficients carried


def trunc(cs):
    cs = list(cs[:N])
    return cs + [Fraction(0)] * (N - len(cs))


def mul(a, b):
    out = [Fraction(0)] * N
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j in range(0, N - i):
            if b[j]:
                out[i + j] += ai * b[j]
    return out


def power(a, k):
    out = trunc([Fraction(1)])
    for _ in range(k):
        out = mul(out, a)
    return out


def deriv(a):
    return trunc([(i + 1) * a[i + 1] for i in range(N - 1)])


def inv(a):
    """Reciprocal series; requires a[0] != 0."""
    assert a[0] != 0, "not invertible"
    out = [Fraction(0)] * N
    out[0] = 1 / a[0]
    for n in range(1, N):
        out[n] = -sum(a[k] * out[n - k] for k in range(1, n + 1)) / a[0]
    return out


def reversion(h):
    """chi with h(chi(w)) = w, by coefficient recursion.  h[0] = 0, h[1] invertible."""
    assert h[0] == 0 and h[1] != 0
    chi = [Fraction(0)] * N
    chi[1] = 1 / h[1]
    for n in range(2, N):
        # [w^n] of sum_{j>=1} h_j chi^j, with chi_n still unknown, is
        #   h_1 chi_n + (terms in chi_1..chi_{n-1}).
        partial = list(chi)
        partial[n] = Fraction(0)
        acc = [Fraction(0)] * N
        pw = trunc([Fraction(1)])
        for j in range(1, n + 1):
            pw = mul(pw, partial)
            if h[j]:
                for i in range(N):
                    acc[i] += h[j] * pw[i]
        chi[n] = -acc[n] / h[1]
    return chi


def compose(f, g):
    """f(g(w)); requires g[0] = 0."""
    assert g[0] == 0
    out = [Fraction(0)] * N
    pw = trunc([Fraction(1)])
    for j in range(N):
        if f[j]:
            for i in range(N):
                out[i] += f[j] * pw[i]
        pw = mul(pw, g)
    return out


# ---------------------------------------------------------------- the symbols

def geometric():
    """h(t) = t/(1-t):  h_j = 1 for j >= 1."""
    return trunc([Fraction(0)] + [Fraction(1)] * (N - 1))


def log1p():
    """h(t) = log(1+t):  h_j = (-1)^(j+1)/j."""
    return trunc([Fraction(0)] + [Fraction((-1) ** (j + 1), j) for j in range(1, N)])


def bessel_like():
    """h(t) = 1 - J_0-style symbol truncated: h_j = 1/(j!)^2 for j >= 1, alternating."""
    fac = [1]
    for j in range(1, N):
        fac.append(fac[-1] * j)
    return trunc([Fraction(0)]
                 + [Fraction((-1) ** (j + 1), fac[j] * fac[j]) for j in range(1, N)])


# ------------------------------------------------------------------ the checks

def moments(h, chi, ells):
    q = trunc(chi[1:])                       # chi = w q
    p = inv(q)
    logderiv_q = mul(deriv(q), p)
    v = inv(trunc(h[1:]))                    # V(t) = t/h(t) = 1/u, where h = t u
    out = {}
    for ell in ells:
        m_log = logderiv_q[ell - 1]
        m_pow = power(v, ell)[ell]
        assert m_log == m_pow, f"eq:scalar-moments FAILED at ell={ell}: {m_log} != {m_pow}"
        out[ell] = m_log
    return out


def gammas(chi, m, ells):
    chip = deriv(chi)
    logderiv_chip = mul(deriv(chip), inv(chip))
    return {ell: m[ell] - logderiv_chip[ell - 1] for ell in ells}


def reversed_array(h, n):
    """Coefficients [w^0..w^(n-1)] of Q~_n; the w^n coefficient vanishes."""
    d1 = h[1]
    cs = [power(h, n - j)[n] / d1**n for j in range(n)]
    assert power(h, 0)[n] == 0, "the j = n coefficient should vanish for n >= 1"
    return cs


def power_sums(cs, ells):
    """The power sums sum_j rho_j^ell of the roots of Q~(w) = sum_j cs[j] w^j, read off the
    coefficients rather than the roots.  Q~ has constant term one, so it is invertible, and
    Newton's identity in logarithmic-derivative form gives

        sum_j rho_j^ell = -[w^(ell-1)] (Q~' Q~^-1).

    This is exact, and it does not care about repeated roots -- the geometric symbol has
    Q~_n = (1+w)^(n-1), an (n-1)-fold root at -1, on which numerical root-finding fails to
    converge.  `check_geometric_closed_form` cross-checks it against the explicit roots in
    the one case where they are known in closed form."""
    assert cs[0] == 1, f"the reversed array should be monic at w^0, got {cs[0]}"
    q = trunc(cs)
    ld = mul(deriv(q), inv(q))
    return {ell: -ld[ell - 1] for ell in ells}


def check_symbol(name, h, ns, ells_max):
    print(f"--- {name}")
    chi = reversion(h)
    hchi = compose(h, chi)
    assert hchi[1] == 1 and all(hchi[i] == 0 for i in range(N) if i != 1), \
        f"reversion failed: h(chi(w)) = {hchi[:6]}"
    print(f"    reversion verified: h(chi(w)) = w through w^{N - 1}")

    ells = list(range(1, ells_max + 1))
    m = moments(h, chi, ells)
    g = gammas(chi, m, ells)
    print(f"    eq:scalar-moments holds for ell = 1..{ells_max}")
    print(f"    m     = {[str(m[e]) for e in ells]}")
    print(f"    gamma = {[str(g[e]) for e in ells]}")

    for n in ns:
        cs = reversed_array(h, n)
        ps = power_sums(cs, ells)
        for ell in ells:
            if ell > n:
                continue
            lhs = ps[ell]
            rhs = n * m[ell] + g[ell]
            assert lhs == rhs, \
                f"eq:exact-power-sums FAILED at n={n}, ell={ell}: {lhs} != {rhs}"
        print(f"    n={n}: deg {len(cs) - 1}, power sums {[str(ps[e]) for e in ells if e <= n]} "
              f"= n*m_ell + gamma_ell for 1 <= ell <= {min(n, ells_max)}")


def check_geometric_closed_form(ns, ells_max):
    """Independent route for the geometric symbol, where the reversed array is known:
    Q~_n(w) = (1+w)^(n-1), so every root is -1 and sum_j rho_j^ell = (n-1)(-1)^ell.
    This confirms `power_sums` against explicit roots, since the Newton route and the Lean
    proof share a step."""
    h = geometric()
    for n in ns:
        cs = reversed_array(h, n)
        binom = [Fraction(1)]
        for k in range(1, n):
            binom.append(binom[-1] * (n - k) / k)
        assert cs == binom[:n], f"Q~_{n} is not (1+w)^{n-1}: {cs} vs {binom[:n]}"
        ps = power_sums(cs, range(1, ells_max + 1))
        for ell in range(1, ells_max + 1):
            expected = Fraction((n - 1) * (-1) ** ell)
            assert ps[ell] == expected, \
                f"explicit roots disagree at n={n}, ell={ell}: {ps[ell]} != {expected}"
    print(f"--- cross-check: Q~_n = (1+w)^(n-1) and sum rho^ell = (n-1)(-1)^ell "
          f"for n in {list(ns)}, ell <= {ells_max}")


def main():
    check_symbol("h(t) = t/(1-t)   [geometric; Q~_n = (1+w)^(n-1), every root -1]",
                 geometric(), ns=[2, 3, 4, 5, 6], ells_max=5)
    check_symbol("h(t) = log(1+t)  [nothing elementary]",
                 log1p(), ns=[2, 3, 4, 5], ells_max=4)
    check_symbol("h(t) = 1 - J_0-type symbol  [the Sec. 11 shape]",
                 bessel_like(), ns=[2, 3, 4, 5], ells_max=4)
    check_geometric_closed_form(ns=[2, 3, 4, 5, 6], ells_max=5)

    # Is the range 1 <= ell <= n of thm:scalar-exact sharp?  Measured, not assumed.
    # The congruence of lem:reversed-inverse holds through degree n, and
    # `ExtSinc.coeff_logDeriv_congr` spends one order of it on the derivative, so the Lean
    # statement stops at ell = n.  On both non-degenerate symbols the identity does fail at
    # ell = n+1, so the bound is exactly sharp and not a limitation of the proof.
    #
    # The geometric symbol does NOT exhibit this: its reversed array is (1+w)^(n-1) exactly,
    # so its power sums are (n-1)(-1)^ell -- affine in n for every ell, not merely for
    # ell <= n.  It is too special to probe the boundary, which is why the sharpness check
    # runs on the other two.
    for name, hf in [("log(1+t)", log1p), ("1 - J_0-type", bessel_like)]:
        h = hf()
        chi = reversion(h)
        ells = list(range(1, 9))
        m = moments(h, chi, ells)
        g = gammas(chi, m, ells)
        for n in [2, 3, 4, 5]:
            ps = power_sums(reversed_array(h, n), ells)
            assert ps[n] == n * m[n] + g[n], \
                f"{name}: identity failed inside the guaranteed range at n={n}, ell={n}"
            assert ps[n + 1] != n * m[n + 1] + g[n + 1], \
                (f"{name}: identity still holds at n={n}, ell={n + 1}; the range hypothesis "
                 f"may be weaker than thm:scalar-exact states")
        print(f"--- sharpness ({name}): holds at ell = n and fails at ell = n+1 "
              f"for n = 2..5, so ell <= n is exactly sharp")

    # ...and record that the geometric symbol is the degenerate case for this question.
    h = geometric()
    chi = reversion(h)
    ells = list(range(1, 9))
    m = moments(h, chi, ells)
    g = gammas(chi, m, ells)
    for n in [2, 3, 4, 5]:
        ps = power_sums(reversed_array(h, n), ells)
        for ell in ells:
            assert ps[ell] == n * m[ell] + g[ell], \
                f"geometric: expected the identity to hold at every ell, failed at n={n}, ell={ell}"
    print("--- sharpness (geometric): holds at every ell <= 8, so this symbol does not "
          "probe the boundary")

    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
