"""What `padeApprox` converges to, and why it is the symbol only on the entire stratum.

`EdreiRepresentation.tendsto_padeApprox` proves, under property (P) alone, that

    padeApprox a n z  ->  E(z) = exp(recipExpParam a * z) * prod_j (1 + recipMultiplier a j * z).

`E` is ENTIRE by construction: an exponential times a convergent product with nonnegative
summable multipliers (`recipMultiplier_nonneg`, `summable_recipMultiplier`).  So whenever the
symbol's generating function `f` carries a pole, `padeApprox a n z` cannot converge to `f(z)`.

Property (P) does NOT exclude poles: `PadeTable.lean` records that `1/(1-yz)` fails property (P)
but that multiplying by `e^{gamma z}` restores it, and `e^z/(1-z/2)` is checked below to satisfy it
on a range while having a pole at `z = 2`.

So the hypothesis `IsCoeffOf d f` must be strengthened by entirety before
`Tendsto (fun n => padeApprox a n z) atTop (nhds (f z))` is even true.  On the entire stratum the
statement holds and is Edrei's theorem; off it, it is false.

Three things are measured: what `padeBetaLimit` extracts, the pole counterexample with its positive
control, and the failure of the coefficient-agreement route at the first nontrivial order.
"""

from mpmath import mp, mpf, exp, factorial, matrix, det

mp.dps = 300


def tpA(a, m, n):
    """`toeplitzA a m n`: the n x n determinant with entry (i,j) = a_{m+i-j}."""
    if n == 0:
        return mpf(1)
    M = matrix(n, n)
    for i in range(n):
        for j in range(n):
            idx = m + i - j
            M[i, j] = a(idx) if idx >= 0 else mpf(0)
    return det(M)


def pade_beta(a, m, n):
    """`padeBeta a m n` = A(m+1,n+1) A(m,n) / (A(m+1,n) A(m,n+1))."""
    den = tpA(a, m + 1, n) * tpA(a, m, n + 1)
    if den == 0:
        return None
    return tpA(a, m + 1, n + 1) * tpA(a, m, n) / den


def beta_limit(a, n, m=60):
    """`padeBetaLimit a n`, read as the limit of `padeBeta a m n`."""
    return pade_beta(a, m, n)


def inv_coeff(a, K):
    """`invCoeff`: the power-series inverse, a_0 != 0."""
    inv = [mpf(1) / a(0)]
    for n in range(1, K + 1):
        s = sum(a(i) * inv[n - i] for i in range(1, n + 1))
        inv.append(-s / a(0))
    return inv


def refl_inv(a, K):
    """`reflInvCoeff a k = (-1)^k invCoeff a k`, the coefficients of 1/f(-z)."""
    inv = inv_coeff(a, K)
    return lambda k: (mpf(-1)) ** k * inv[k]


def entire_zero(g, al):
    """e^{g z} (1 + al z)."""
    return lambda k: g ** k / factorial(k) + (al * g ** (k - 1) / factorial(k - 1) if k >= 1 else 0)


def with_pole(g, be):
    """e^{g z} / (1 - be z)."""
    return lambda k: sum(g ** i / factorial(i) * be ** (k - i) for i in range(k + 1))


print("what padeBetaLimit extracts: the pole parameter, not the zero")
A = entire_zero(mpf(1), mpf('0.5'))   # e^z (1 + z/2): zero at -2, no pole
B = with_pole(mpf(1), mpf('0.5'))     # e^z / (1 - z/2): pole at 2
bA = [beta_limit(A, 0, m) for m in (30, 45, 60)]
bB = [beta_limit(B, 0, m) for m in (30, 45, 60)]
assert all(abs(x - mpf('0.5')) < mpf('1e-20') for x in bB), bB
assert abs(bB[-1] - mpf('0.5')) < mpf('1e-40'), bB
assert bA[0] > bA[1] > bA[2] and bA[2] < mpf('0.02'), bA
print(f"  e^z/(1-z/2): padeBetaLimit -> {mp.nstr(bB[-1], 12)}  (= the pole parameter 1/2)")
print(f"  e^z(1+z/2) : padeBetaLimit -> {mp.nstr(bA[-1], 6)} and decreasing to 0 (no pole)")

print("property (P) holds for the pole symbol, so poles are not excluded by the hypothesis")
bad = [(m, n) for m in range(9) for n in range(7) if tpA(B, m, n) <= 0]
assert not bad, bad
print(f"  e^z/(1-z/2): toeplitzA a m n > 0 for all m <= 8, n <= 6 -- {9*7} determinants")

print("the counterexample: E is entire, f is not")
# recipMultiplier a j = padeBetaLimit (reflInvCoeff a) j.  For f = e^z/(1-z/2),
# 1/f(-z) = e^z(1+z/2) is entire, so every recipMultiplier vanishes.
rB = refl_inv(B, 80)
mults = [beta_limit(rB, j, 60) for j in range(3)]
assert all(abs(x) < mpf('0.02') for x in mults), mults
a1a0 = B(1) / B(0)
assert abs(a1a0 - mpf('1.5')) < mpf('1e-40'), a1a0
# every multiplier vanishing leaves E(z) = exp((a_1/a_0) z)
for z in [mpf(1), mpf(-1), mpf('0.5')]:
    E = exp(a1a0 * z)
    f = exp(z) / (1 - z / 2)
    assert abs(E - f) / abs(f) > mpf('0.01'), (z, E, f)
# and the cleanest witness: E stays finite at the pole while f blows up
for eps in ['1e-2', '1e-4', '1e-6']:
    z = mpf(2) - mpf(eps)
    E = exp(a1a0 * z)
    f = exp(z) / (1 - z / 2)
    assert E < mpf(25) and f > 1 / mpf(eps), (eps, E, f)
print(f"  recipMultiplier_j = {[mp.nstr(x, 4) for x in mults]} -> 0, so E(z) = exp({mp.nstr(a1a0,4)} z)")
print(f"  at z = 1:  E = {mp.nstr(exp(a1a0), 10)}   f = {mp.nstr(exp(1)/mpf('0.5'), 10)}")
print("  approaching the pole z -> 2: E stays under 25 while f exceeds 1/eps")
print("  E is entire and f has a pole at z = 2, so padeApprox cannot converge to f")

print("positive control: on the entire stratum E really is f")
# For f = e^z(1+z/2), 1/f(-z) = e^z/(1-z/2) has a pole at 2, so recipMultiplier_0 = 1/2.
rA = refl_inv(A, 80)
mA = [beta_limit(rA, j, 60) for j in range(3)]
assert abs(mA[0] - mpf('0.5')) < mpf('1e-25'), mA
assert all(abs(x) < mpf('0.02') for x in mA[1:]), mA
gam = A(1) / A(0) - mA[0]
assert abs(gam - mpf(1)) < mpf('1e-25'), gam
for z in [mpf(1), mpf(-1), mpf('0.5'), mpf(2)]:
    E = exp(gam * z) * (1 + mA[0] * z)
    f = exp(z) * (1 + z / 2)
    assert abs(E - f) < mpf('1e-24'), (z, E, f)
print(f"  recipMultiplier_0 = {mp.nstr(mA[0], 12)}, recipExpParam = {mp.nstr(gam, 12)}")
print("  E(z) = e^z(1 + z/2) = f(z) to 24 digits at four points: the entire case is Edrei's theorem")

print("and the coefficient-agreement route dies at the first nontrivial order")
# padeApprox a n has all multipliers zero for the pole symbol, so it IS exp(1.5 z) for every n,
# and its Taylor coefficients cannot track d_k beyond k = 1.
for k in range(4):
    dk = B(k)
    pk = a1a0 ** k / factorial(k)
    tag = "agree" if abs(dk - pk) < mpf('1e-30') else "DIFFER"
    print(f"  k = {k}: d_k = {mp.nstr(dk, 10)}   [z^k] padeApprox = {mp.nstr(pk, 10)}   {tag}")
assert abs(B(0) - mpf(1)) < mpf('1e-40')
assert abs(B(1) - a1a0) < mpf('1e-40')
assert abs(B(2) - a1a0 ** 2 / 2) > mpf('0.1'), (B(2), a1a0 ** 2 / 2)
print("  agreement stops at k = 1 for every n, so the approximants do not match the symbol")
print("  to increasing order: the coefficient-agreement sub-statement is false off the")
print("  entire stratum, and it fails at k = 2 rather than at a growing index.")

print("ALL PASS")
