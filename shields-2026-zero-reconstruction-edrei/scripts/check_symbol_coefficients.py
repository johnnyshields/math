#!/usr/bin/env python3
"""The coefficient side of thm:spectral-image (1)=>(3).

The Schoenberg-Edrei symbol has two descriptions that thm:spectral-image (1)=>(3)
needs to agree.  The analytic one is

    D(u) = e^{gamma u} prod_i (1 + alpha_i u) / prod_j (1 - beta_j u),

and the combinatorial one is the coefficient sequence d_k that
`lean/EdreiRecon/InfiniteSymbol.seSeqInf` builds as the limit of the coefficient
sequences of the truncated products.  `lean/EdreiRecon/SymbolCoefficients.lean`
proves they agree; this script is the arithmetic behind it.

Sections.

  1.  The finite product expansion.  The coefficient sequence of a truncated
      symbol is the Cauchy convolution of the atoms -- one exponential sequence
      gamma^k/k!, one (1, x, 0, 0, ...) per numerator factor, one geometric y^k
      per denominator factor -- and the convolution's generating function is the
      product of theirs.  Checked exactly over the rationals against the Taylor
      coefficients of the closed form.

  2.  The bound that does not move with the truncation.  d_k^{(N)} <= B^k with
      B = 1 + gamma + sum alpha + sum beta, and the truncations increase in N, so
      the limit exists and satisfies the same bound.  This is what makes the
      passage to the limit dominated convergence rather than a Cauchy integral.

  3.  The limit.  d_k^{(N)} -> d_k, and the generating function of the limit is
      the analytic symbol at points of the disk.  Checked numerically at high
      precision on symbols with infinitely many parameters.

  4.  Scope.  The disk B|u| < 1/2 the Lean statement uses is conservative: the
      true radius is 1/sup beta_j.  The normalization gamma + sum alpha + sum beta
      = 1 of the Schoenberg-Edrei class gives alpha_i <= 1 and beta_j <= 1, which
      is what the analytic side needs for its logarithms, and B = 2 there.

Exact rational arithmetic in sections 1-2; mpmath at 40 digits in section 3.
"""

from fractions import Fraction as F
from math import factorial

import mpmath as mp

mp.mp.dps = 40

failures = []


def note(msg):
    failures.append(msg)
    print("  FAIL " + msg)


def mpf_of(q):
    """An exact rational as an mpmath float -- never via `float`, which rounds 1/20."""
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)


# ---------------------------------------------------------------------------
# coefficient sequences and their convolution
# ---------------------------------------------------------------------------


def conv(a, b, K):
    """Cauchy convolution, truncated to degree K."""
    return [sum(a[n - m] * b[m] for m in range(n + 1)) for n in range(K + 1)]


def exp_seq(gam, K):
    """gamma^k / k!, the coefficients of e^{gamma z}."""
    return [F(gam) ** k / factorial(k) for k in range(K + 1)]


def root_seq(x, K):
    """(1, x, 0, 0, ...), the coefficients of 1 + x z."""
    return [F(1)] + [F(x)] + [F(0)] * (K - 1) if K >= 1 else [F(1)]


def geom_seq(y, K):
    """y^k, the coefficients of 1 / (1 - y z)."""
    return [F(y) ** k for k in range(K + 1)]


def se_seq(gam, alphas, betas, K):
    """The coefficient sequence of the finite Schoenberg-Edrei symbol, folded as
    the Lean `seSeq` folds it: the exponential atom, then the numerator atoms,
    then the denominator atoms."""
    out = exp_seq(gam, K)
    for x in alphas:
        out = conv(out, root_seq(x, K), K)
    for y in betas:
        out = conv(out, geom_seq(y, K), K)
    return out


def se_seq_taylor(gam, alphas, betas, K):
    """The same sequence read off the closed form, by exact power-series
    arithmetic: multiply the numerator polynomial in, divide the denominator out."""
    out = exp_seq(gam, K)
    for x in alphas:
        out = [out[n] + (F(x) * out[n - 1] if n >= 1 else F(0)) for n in range(K + 1)]
    for y in betas:
        # divide by (1 - y z): c_n = out_n + y c_{n-1}
        c = []
        for n in range(K + 1):
            c.append(out[n] + (F(y) * c[n - 1] if n >= 1 else F(0)))
        out = c
    return out


SYMBOLS = [
    (F(0), [F(1, 2)], []),
    (F(0), [], [F(1, 3)]),
    (F(1, 4), [F(1, 4)], [F(1, 2)]),
    (F(1, 5), [F(1, 5), F(1, 10)], [F(1, 4), F(1, 8)]),
    (F(1, 2), [], []),
    (F(0), [F(1, 3), F(1, 3), F(1, 3)], [F(1, 6)]),
]

# ---------------------------------------------------------------------------
# 1.  The finite product expansion
# ---------------------------------------------------------------------------

print("=" * 72)
print("1. the truncated coefficients are the convolution of the atoms")
print("=" * 72)

K = 12
checked = 0
for gam, alphas, betas in SYMBOLS:
    lhs = se_seq(gam, alphas, betas, K)
    rhs = se_seq_taylor(gam, alphas, betas, K)
    checked += 1
    if lhs != rhs:
        bad = [k for k in range(K + 1) if lhs[k] != rhs[k]]
        note(f"expansion gam={gam} a={alphas} b={betas}: differs at {bad[:4]}")
print(f"  {checked} symbols, degrees 0..{K}: convolution equals the closed form's Taylor series")
assert not failures, failures[:3]

# the convolution really is the product of generating functions, at a point
for gam, alphas, betas in SYMBOLS:
    u = F(1, 20)
    lhs = sum(se_seq(gam, alphas, betas, 40)[k] * u**k for k in range(41))
    rhs = mp.e ** (mpf_of(gam) * mpf_of(u))
    for x in alphas:
        rhs *= 1 + mpf_of(x) * mpf_of(u)
    for y in betas:
        rhs /= 1 - mpf_of(y) * mpf_of(u)
    if abs(mpf_of(lhs) - rhs) > mp.mpf("1e-25"):
        note(f"generating function gam={gam} a={alphas} b={betas}: {lhs} vs {rhs}")
print("  and its generating function at u = 1/20 matches the closed form to 25 digits")
assert not failures, failures[:3]

# ---------------------------------------------------------------------------
# 2.  The truncation-independent bound, and monotonicity
# ---------------------------------------------------------------------------

print()
print("=" * 72)
print("2. the bound B^k does not move with the truncation")
print("=" * 72)


def alpha_inf(i):
    return F(1, 2) ** (i + 2)


def beta_inf(j):
    return F(1, 3) ** (j + 2)


GAM = F(1, 4)
# sums of the two geometric families, exactly
SUM_A = F(1, 4) * F(1, 1) / (1 - F(1, 2))  # sum_{i>=0} (1/2)^{i+2} = 1/2
SUM_B = F(1, 9) / (1 - F(1, 3))  # sum_{j>=0} (1/3)^{j+2} = 1/6
assert SUM_A == F(1, 2) and SUM_B == F(1, 6), (SUM_A, SUM_B)
B = 1 + GAM + SUM_A + SUM_B
print(f"  gamma = {GAM}, sum alpha = {SUM_A}, sum beta = {SUM_B}, B = {B}")

K = 8
prev = None
for N in range(0, 9):
    d = se_seq(GAM, [alpha_inf(i) for i in range(N)], [beta_inf(j) for j in range(N)], K)
    for k in range(K + 1):
        if d[k] > B**k:
            note(f"bound N={N} k={k}: {d[k]} > {B**k}")
        if prev is not None and d[k] < prev[k]:
            note(f"monotone N={N} k={k}: {d[k]} < {prev[k]}")
    prev = d
print(f"  truncations N = 0..8, degrees 0..{K}: increasing in N and bounded by B^k")
assert not failures, failures[:3]

# ---------------------------------------------------------------------------
# 3.  The limit, and its generating function
# ---------------------------------------------------------------------------

print()
print("=" * 72)
print("3. the limit coefficients generate the analytic symbol")
print("=" * 72)

NBIG = 60
d_inf = se_seq(
    GAM, [alpha_inf(i) for i in range(NBIG)], [beta_inf(j) for j in range(NBIG)], K
)
d_more = se_seq(
    GAM, [alpha_inf(i) for i in range(NBIG + 20)], [beta_inf(j) for j in range(NBIG + 20)], K
)
for k in range(K + 1):
    if not (d_inf[k] <= d_more[k] and d_more[k] - d_inf[k] < F(1, 10**14)):
        note(f"convergence k={k}: {float(d_inf[k])} -> {float(d_more[k])}")
print(f"  the truncated coefficients have settled to 14 digits by N = {NBIG}")
assert not failures, failures[:3]

# d_1 has a closed-form limit, gamma + sum alpha + sum beta, and the truncation
# approaches it from below by exactly the two tails
assert d_inf[1] < GAM + SUM_A + SUM_B
assert GAM + SUM_A + SUM_B - d_inf[1] < F(1, 10**17), float(GAM + SUM_A + SUM_B - d_inf[1])
print(f"  and d_1 rises to its exact limit gamma + sum alpha + sum beta = {GAM + SUM_A + SUM_B}")


def analytic_symbol(gam, u, nterms=400):
    """e^{gamma u} prod (1 + alpha_i u) / prod (1 - beta_j u), at high precision."""
    val = mp.e ** (mpf_of(gam) * u)
    for i in range(nterms):
        val *= 1 + mpf_of(alpha_inf(i)) * u
    for j in range(nterms):
        val /= 1 - mpf_of(beta_inf(j)) * u
    return val


# the Lean disk: B |u| < 1/2
for uval in ["0.05", "0.1", "0.15"]:
    u = mp.mpf(uval)
    assert mpf_of(B) * u < mp.mpf("0.5"), (uval, B)
    series = mp.fsum(mpf_of(d_inf[k]) * u**k for k in range(K + 1))
    exact = analytic_symbol(GAM, u)
    tail = mpf_of(B) ** (K + 1) * u ** (K + 1) / (1 - mpf_of(B) * u)
    if abs(series - exact) > 10 * tail:
        note(f"symbol at u={uval}: series {series} vs {exact}, tail bound {tail}")
    print(f"  u = {uval}: partial sum {mp.nstr(series, 12)}, symbol {mp.nstr(exact, 12)},"
          f" gap {mp.nstr(abs(series - exact), 3)} <= 10 x tail {mp.nstr(tail, 3)}")
assert not failures, failures[:3]

# ---------------------------------------------------------------------------
# 4.  Scope
# ---------------------------------------------------------------------------

print()
print("=" * 72)
print("4. scope of the disk and of the normalization")
print("=" * 72)

# The true radius is 1/sup beta_j; the Lean disk is B|u| < 1/2, which is smaller.
sup_beta = max(beta_inf(j) for j in range(50))
true_radius = 1 / sup_beta
lean_radius = F(1, 2) / B
assert lean_radius < true_radius, (lean_radius, true_radius)
print(f"  true radius 1/sup beta = {float(true_radius):.4f},"
      f" Lean disk radius {float(lean_radius):.4f}:")
print("    the hypothesis is conservative, matching the 1/2 the logarithms need")

# Beyond the true radius the coefficient series diverges, so some restriction is real.
divergent = [float(d_inf[k] * true_radius**k * F(3, 2) ** k) for k in range(K + 1)]
assert divergent[-1] > divergent[0], divergent[:3]
print("  past the true radius the terms grow, so a disk is genuinely needed")

# The paper's normalization gives alpha_i <= 1, beta_j <= 1 and B = 2.
norm_gam, norm_a, norm_b = F(1, 2), F(1, 4), F(1, 4)
assert norm_gam + norm_a + norm_b == 1
assert norm_a <= 1 and norm_b <= 1
assert 1 + norm_gam + norm_a + norm_b == 2
print("  under gamma + sum alpha + sum beta = 1 every parameter is at most 1 and B = 2,")
print("    so the analytic side's |alpha_i| <= 1 and |beta_j| <= 1 come free")

print()
if failures:
    print(f"{len(failures)} FAILURES")
    raise SystemExit(1)
print("All assertions passed.")
