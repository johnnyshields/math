#!/usr/bin/env python3
"""Checks for §3.1 `subsec:scalar-reversed` (`lem:reversed`) and §3.2 `subsec:scalar-powers`
(`thm:power-sums`), in the exact form the Lean module `EdreiRecon.ReversedPolynomial` states
them.

Every object is a truncated coefficient list over `QQ` or over `QQ[p]`, so the arithmetic is
convolution rather than `sympy.series`.  The point of the file is that the *pole-free*
restatements the Lean module works with are equivalent to the paper's displays:

    chi = X * chiQ,   h = X * hQ,   hQ * hQinv = 1,   chiQ * chiQinv = 1,

so `w^{n+1}/chi(w)^{n+1}` is `chiQinv^{n+1}`, `d_1 chi(w)/w` is `d_1 * chiQ`, `w chi'/chi` is
`chi' * chiQinv`, and `(t/(1-f(t)))^l` is `hQinv^l`.

Checks:

1.  The witness `f(t) = (1-t)/((1+t)(1+2t))`, `d_1 = 4`: the four `B_n` and `Q_n` of the
    coordinator's ground-truth table, and `B_n = p d_1^n Q_n`.

2.  `redB_eq_sum`: `B_n(p)/p = sum_{l<n} p^l [t^n] h^{l+1}`, equivalently the paper's
    `B_n(p) = sum_{l=1}^{n} p^l [t^n] h(t)^l`.

3.  `coeff_revPoly`: with `R_n = reflect_{n-1} Q_n`, `[w^j] R_n = d_1^{-n} [t^n] h^{n-j}`
    for `0 <= j <= n`, both sides vanishing at `j = n`.

4.  `coeff_pow_eq_coeff_revSeries` (`lem:reversed`, `eq:reversed-formula`):
    `[t^n] h^{n-j} = [w^j](chi' * chiQinv^{n+1})` for `0 <= j <= n`.

5.  `eq:log-reversed` in its pole-free form: `log R_n = -n log(d_1 chiQ) + log(chi' chiQinv)`
    through degree `n`.

6.  `l [w^l] log(prod_j (1 - rho_j w)) = -sum_j rho_j^l`, the Newton step the Lean module
    proves from `logOf_mul` rather than from Newton's identities.

7.  `eq:exact-powers`: `sum_j rho_{n,j}^l = n m_l + gamma_l` for `1 <= l <= n`, with
    `m_l = l [w^l] log(d_1 chiQ)` and `gamma_l = -l [w^l] log(chi' chiQinv)`; and the second
    form of `eq:moments`, `m_l = [t^l] hQinv^l`.

8.  The `l <= n` restriction is load-bearing: `eq:exact-powers` fails at `l = n+1`.
"""

import sympy as sp

N = 14  # truncation: coefficient lists carry degrees 0 .. N-1

p = sp.Symbol("p")
w = sp.Symbol("w")


# --------------------------------------------------------------------------- series algebra


def ser(expr, var, n=N):
    """Coefficient list of `expr` in `var`, degrees 0 .. n-1."""
    s = sp.series(sp.sympify(expr), var, 0, n).removeO()
    poly = sp.Poly(sp.expand(s), var)
    return [sp.simplify(poly.coeff_monomial(var**k)) for k in range(n)]


def mul(a, b):
    return [sp.expand(sum(a[i] * b[k - i] for i in range(k + 1))) for k in range(len(a))]


def add(a, b):
    return [sp.expand(x + y) for x, y in zip(a, b)]


def smul(c, a):
    return [sp.expand(c * x) for x in a]


def power(a, k):
    out = [sp.Integer(1)] + [sp.Integer(0)] * (len(a) - 1)
    for _ in range(k):
        out = mul(out, a)
    return out


def inv(a):
    """Inverse of a series with invertible constant term."""
    assert a[0] != 0
    out = [sp.Integer(0)] * len(a)
    out[0] = sp.simplify(1 / a[0])
    for k in range(1, len(a)):
        out[k] = sp.simplify(-sum(a[i] * out[k - i] for i in range(1, k + 1)) / a[0])
    return out


def deriv(a):
    return [sp.expand((k + 1) * a[k + 1]) for k in range(len(a) - 1)] + [sp.Integer(0)]


def shift_down(a):
    """`a / X` for a series with zero constant term."""
    assert sp.simplify(a[0]) == 0
    return a[1:] + [sp.Integer(0)]


def logser(a):
    """`log a` for a series with constant term 1, via `(log a)' = a'/a`."""
    assert sp.simplify(a[0] - 1) == 0
    d = mul(deriv(a), inv(a))
    return [sp.Integer(0)] + [sp.simplify(d[k - 1] / k) for k in range(1, len(a))]


def revert(a):
    """Compositional inverse of a series of order one, by Lagrange iteration."""
    assert sp.simplify(a[0]) == 0 and a[1] != 0
    out = [sp.Integer(0)] * len(a)
    out[1] = sp.simplify(1 / a[1])
    for k in range(2, len(a)):
        # solve a(out)(w) = w degree by degree
        comp = [sp.Integer(0)] * len(a)
        acc = [sp.Integer(1)] + [sp.Integer(0)] * (len(a) - 1)
        for j in range(1, k + 1):
            acc = mul(acc, out)
            comp = add(comp, smul(a[j], acc))
        out[k] = sp.simplify((0 - comp[k]) / a[1])
    return out


# --------------------------------------------------------------------------- the witness

f_expr = (1 - sp.Symbol("t")) / ((1 + sp.Symbol("t")) * (1 + 2 * sp.Symbol("t")))
t = sp.Symbol("t")

fc = ser(f_expr, t)
h = [sp.expand(-x) for x in fc]
h[0] = sp.expand(1 - fc[0])
assert sp.simplify(h[0]) == 0, "h = 1 - f must have zero constant term"
d1 = h[1]
assert d1 == 4, f"expected d_1 = 4, got {d1}"

hQ = shift_down(h)          # h = X * hQ
hQinv = inv(hQ)             # t / h(t)
assert sp.simplify(hQ[0] - d1) == 0

chi = revert(h)             # h(chi(w)) = w
_comp = [sp.Integer(0)] * N
_acc = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
for _j in range(1, N):
    _acc = mul(_acc, chi)
    _comp = add(_comp, smul(h[_j], _acc))
assert all(sp.simplify(_comp[k] - (1 if k == 1 else 0)) == 0 for k in range(N)), \
    "chi must invert h"
chiQ = shift_down(chi)      # chi = X * chiQ
chiQinv = inv(chiQ)
assert sp.simplify(chiQ[0] - sp.Rational(1, 4)) == 0


# --------------------------------------------------------------------------- 1. ground truth

one = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
Fp = inv(add(one, smul(-p, h)))                      # F_p = 1/(1 - p h)
B = [sp.expand(Fp[n]) for n in range(N)]

ground_B = {
    1: 4 * p,
    2: 16 * p**2 - 10 * p,
    3: 64 * p**3 - 80 * p**2 + 22 * p,
    4: 256 * p**4 - 480 * p**3 + 276 * p**2 - 46 * p,
}
for n, expected in ground_B.items():
    assert sp.expand(B[n] - expected) == 0, f"B_{n} mismatch: {sp.expand(B[n])}"

Q = {n: sp.expand(sp.cancel(B[n] / (p * d1**n))) for n in range(1, N)}
ground_Q = {
    1: sp.Integer(1),
    2: p - sp.Rational(5, 8),
    3: p**2 - sp.Rational(5, 4) * p + sp.Rational(11, 32),
    4: p**3 - sp.Rational(15, 8) * p**2 + sp.Rational(69, 64) * p - sp.Rational(23, 128),
}
for n, expected in ground_Q.items():
    assert sp.expand(Q[n] - expected) == 0, f"Q_{n} mismatch: {Q[n]}"
    assert sp.expand(B[n] - p * d1**n * Q[n]) == 0, f"B_{n} = p d_1^n Q_n fails"
print("1. witness B_1..B_4, Q_1..Q_4 and B_n = p d_1^n Q_n: OK")


# --------------------------------------------------------------------------- 2. redB_eq_sum

for n in range(0, 9):
    lhs = sp.expand(sp.cancel(B[n] / p)) if n >= 1 else sp.Integer(0)
    rhs = sp.expand(sum(p**l * power(h, l + 1)[n] for l in range(n)))
    assert sp.expand(lhs - rhs) == 0, f"redB_eq_sum fails at n = {n}"
print("2. redB_eq_sum, B_n(p)/p = sum_{l<n} p^l [t^n] h^{l+1}: OK")


# --------------------------------------------------------------------------- 3. coeff_revPoly


def revpoly_coeff(n, j):
    """`[w^j] R_n` with `R_n = reflect_{n-1} Q_n`, i.e. `[p^{n-1-j}] Q_n`."""
    qp = sp.Poly(Q[n], p)
    idx = (n - 1) - j if j <= n - 1 else j
    return qp.coeff_monomial(p**idx) if idx <= qp.degree() else sp.Integer(0)


for n in range(1, 9):
    for j in range(0, n + 1):
        lhs = sp.simplify(revpoly_coeff(n, j))
        rhs = sp.simplify(sp.Rational(1, 1) / d1**n * power(h, n - j)[n])
        assert sp.simplify(lhs - rhs) == 0, f"coeff_revPoly fails at n={n}, j={j}"
    assert sp.simplify(revpoly_coeff(n, n)) == 0, f"[w^n] R_n should vanish, n = {n}"
print("3. coeff_revPoly, [w^j] R_n = d_1^{-n} [t^n] h^{n-j} for j <= n: OK")


# --------------------------------------------------------------------------- 4. lem:reversed

chi_deriv = deriv(chi)
for n in range(1, 9):
    rev = mul(chi_deriv, power(chiQinv, n + 1))
    for j in range(0, n + 1):
        lhs = sp.simplify(power(h, n - j)[n])
        rhs = sp.simplify(rev[j])
        assert sp.simplify(lhs - rhs) == 0, f"eq:reversed-formula fails at n={n}, j={j}"
print("4. lem:reversed, [t^n] h^{n-j} = [w^j](chi' chiQinv^{n+1}) for j <= n: OK")


# --------------------------------------------------------------------------- 5. eq:log-reversed

logA = logser(smul(d1, chiQ))                    # log(d_1 chi(w)/w)
logB = logser(mul(chi_deriv, chiQinv))           # log(w chi'(w)/chi(w))

for n in range(1, 9):
    Rn = [sp.simplify(revpoly_coeff(n, j)) for j in range(N)]
    assert sp.simplify(Rn[0] - 1) == 0, f"R_n must have constant term one, n = {n}"
    lhs = logser(Rn)
    for l in range(0, n + 1):
        rhs = sp.simplify(-n * logA[l] + logB[l])
        assert sp.simplify(lhs[l] - rhs) == 0, f"eq:log-reversed fails at n={n}, l={l}"
print("5. eq:log-reversed through degree n: OK")


# --------------------------------------------------------------------------- 6. the log-product step

rho = [sp.Rational(1, 3), sp.Rational(2, 7), sp.Rational(5, 11), sp.Integer(0), sp.Rational(9, 10)]
prod = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
for r in rho:
    prod = mul(prod, [sp.Integer(1), sp.expand(-r)] + [sp.Integer(0)] * (N - 2))
lp = logser(prod)
for l in range(1, N):
    assert sp.simplify(l * lp[l] + sum(r**l for r in rho)) == 0, f"Newton step fails at l = {l}"
print("6. l [w^l] log(prod (1 - rho_j w)) = -sum rho_j^l: OK")


# --------------------------------------------------------------------------- 7. eq:exact-powers

m = [sp.simplify(l * logA[l]) for l in range(N)]
gamma = [sp.simplify(-l * logB[l]) for l in range(N)]

# `shift_down` and `deriv` each cost one coefficient, so only degrees well inside the
# truncation carry information; `LMAX` is the safe range.
LMAX = N - 4
for l in range(1, LMAX + 1):
    assert sp.simplify(m[l] - power(hQinv, l)[l]) == 0, f"eq:moments second form fails at l = {l}"
print("7a. eq:moments, m_l = [t^l] (t/h(t))^l = [t^l] hQinv^l: OK")

for n in range(1, 9):
    roots = sp.Poly(Q[n], p).all_roots() if n >= 2 else []
    assert len(roots) == n - 1, f"Q_{n} should have n-1 = {n-1} roots, got {len(roots)}"
    for l in range(1, n + 1):
        lhs = sp.simplify(sum(r**l for r in roots))
        rhs = sp.simplify(n * m[l] + gamma[l])
        assert sp.simplify(sp.nsimplify(lhs - rhs, rational=False)) == 0 or \
            abs(complex(lhs - rhs)) < 1e-20, \
            f"eq:exact-powers fails at n={n}, l={l}: {sp.N(lhs)} vs {sp.N(rhs)}"
print("7b. eq:exact-powers, sum_j rho_{n,j}^l = n m_l + gamma_l for 1 <= l <= n: OK")


# --------------------------------------------------------------------------- 8. the range is sharp

failures = 0
for n in range(2, 8):
    roots = sp.Poly(Q[n], p).all_roots()
    l = n + 1
    lhs = sum(r**l for r in roots)
    rhs = n * m[l] + gamma[l]
    if abs(complex(lhs - rhs)) > 1e-12:
        failures += 1
assert failures >= 4, "the restriction l <= n should be violated at l = n+1"
print(f"8. the restriction l <= n is load-bearing: fails at l = n+1 for {failures}/6 degrees: OK")

print("ALL PASS")
