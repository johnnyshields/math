#!/usr/bin/env python3
"""Checks for the Lagrange--Burmann material of App. A (`app:spectral-tests`).

All series are truncated coefficient lists over the rational function field, so the
arithmetic is convolution rather than `sympy.series`; that keeps the symbolic reversion
to seconds.

Checks:

1.  `eq:app-dhat`.  With `L = sum_j m_j w^j / j` and `Xi = w e^L`, the compositional
    inverse `eta = Xi^{<-1>}` satisfies `n [w^n] eta = [w^{n-1}] e^{-nL}`.

2.  `eq:app-first-coefficients`.  The six displayed `dhat_n`, `n = 0..5`, against
    `dhat_n = ((-1)^(n+1)/n) [w^{n-1}] e^{-nL}`; and that `dhat_n` involves only
    `m_1..m_{n-1}`.

3.  `eq:moments`, second form.  With `h` of order 1 and `chi` its compositional
    inverse, `m_l = l [w^l] log(d_1 chi(w)/w)` equals `[t^l] (t/h(t))^l`.

4.  The key power-series lemma the Lean proof turns on:
        `[w^j] (v^(j+1) * D(X*u))  =  [j = 0]`,   `v = u^{-1}`,
    which is formal-residue change of variables with the Laurent series eliminated;
    and its monomial change-of-variables consequence
        `[w^{m-1}] ((X^k o f) * v^m * f')  =  [w^{m-1}] X^k`.
"""

import sympy as sp

N = 10  # truncation: coefficient lists carry degrees 0 .. N-1


def mul(a, b):
    """Truncated product of two coefficient lists."""
    out = [sp.Integer(0)] * N
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if i + j >= N:
                break
            if bj != 0:
                out[i + j] += ai * bj
    return [sp.expand(c) for c in out]


def power(a, k):
    out = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
    for _ in range(k):
        out = mul(out, a)
    return out


def inv(a):
    """Truncated inverse; a[0] must be a unit."""
    out = [sp.Integer(0)] * N
    out[0] = sp.cancel(1 / a[0])
    for n in range(1, N):
        out[n] = sp.cancel(-sum(a[i] * out[n - i] for i in range(1, n + 1)) / a[0])
    return out


def series_exp(a):
    """exp of a coefficient list with a[0] == 0."""
    assert sp.simplify(a[0]) == 0
    out = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
    term = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
    for k in range(1, N):
        term = mul(term, a)
        f = sp.Rational(1, sp.factorial(k))
        out = [sp.expand(o + f * t) for o, t in zip(out, term)]
    return out


def series_log(a):
    """log of a coefficient list with a[0] == 1."""
    assert sp.simplify(a[0] - 1) == 0
    b = [sp.Integer(0)] + list(a[1:])  # a - 1
    out = [sp.Integer(0)] * N
    term = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
    for k in range(1, N):
        term = mul(term, b)
        f = sp.Rational((-1) ** (k + 1), k)
        out = [sp.expand(o + f * t) for o, t in zip(out, term)]
    return out


def deriv(a):
    return [sp.expand((k + 1) * a[k + 1]) for k in range(N - 1)] + [sp.Integer(0)]


def revert(c):
    """Compositional inverse of sum_{k>=1} c[k] w^k, with c[0] == 0 and c[1] a unit."""
    assert sp.simplify(c[0]) == 0
    e = [sp.Integer(0)] * N
    e[1] = sp.cancel(1 / c[1])
    for m in range(2, N):
        # [w^m] of sum_{k>=1} c[k] eta^k, with e[m] set to 0, plus c[1]*e[m].
        partial = e[:]
        partial[m] = sp.Integer(0)
        comp = [sp.Integer(0)] * N
        term = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
        for k in range(1, m + 1):
            term = mul(term, partial)
            comp = [sp.expand(x + c[k] * y) for x, y in zip(comp, term)]
        e[m] = sp.cancel(-comp[m] / c[1])
    return e


def compose(a, b):
    """a(b(w)) for b[0] == 0."""
    assert sp.simplify(b[0]) == 0
    out = [sp.Integer(0)] * N
    term = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
    for k in range(N):
        if k > 0:
            term = mul(term, b)
        out = [sp.expand(x + a[k] * y) for x, y in zip(out, term)]
    return out


def is_zero(x):
    return sp.simplify(sp.cancel(sp.expand(x))) == 0


ms = sp.symbols("m1:10")

# L = sum_{j>=1} m_j w^j / j
Lc = [sp.Integer(0)] + [sp.Rational(1, j) * ms[j - 1] for j in range(1, N)]
u = series_exp(Lc)                     # e^L
Xi = [sp.Integer(0)] + u[: N - 1]      # w e^L
eta = revert(Xi)

# sanity: Xi(eta(w)) = w and eta(Xi(w)) = w
assert all(is_zero(c - (1 if k == 1 else 0)) for k, c in enumerate(compose(Xi, eta)))
assert all(is_zero(c - (1 if k == 1 else 0)) for k, c in enumerate(compose(eta, Xi)))
print("sanity: Xi o eta = eta o Xi = id   OK")

# ---------------------------------------------------------------------------
# 1.  eq:app-dhat
# ---------------------------------------------------------------------------
print("\ncheck 1: eq:app-dhat,  n [w^n] eta  ==  [w^{n-1}] e^{-nL}")
for n in range(1, N - 1):
    negnL = [sp.expand(-n * c) for c in Lc]
    rhs = series_exp(negnL)[n - 1]
    assert is_zero(n * eta[n] - rhs), (n, sp.expand(n * eta[n] - rhs))
    print(f"  n={n}: OK")

# ---------------------------------------------------------------------------
# 2.  eq:app-first-coefficients
# ---------------------------------------------------------------------------
m1, m2, m3, m4 = ms[0], ms[1], ms[2], ms[3]


def dhat(n):
    if n == 0:
        return sp.Integer(1)
    negnL = [sp.expand(-n * c) for c in Lc]
    return sp.expand(sp.Rational((-1) ** (n + 1), n) * series_exp(negnL)[n - 1])


paper = {
    0: sp.Integer(1),
    1: sp.Integer(1),
    2: m1,
    3: (3 * m1**2 - m2) / 2,
    4: (8 * m1**3 - 6 * m1 * m2 + m3) / 3,
    5: (125 * m1**4 - 150 * m1**2 * m2 + 40 * m1 * m3 + 15 * m2**2 - 6 * m4) / 24,
}

print("\ncheck 2: eq:app-first-coefficients")
bad = []
for n in range(6):
    got, want = dhat(n), sp.expand(paper[n])
    ok = is_zero(got - want)
    print(f"  dhat_{n} = {got}   [{'OK' if ok else 'MISMATCH'}]")
    if not ok:
        print(f"    paper: {want}")
        print(f"    got - paper: {sp.expand(got - want)}")
        bad.append(n)
assert not bad, f"paper mismatch at n = {bad}"

print("\n  dependence (dhat_n uses only m_1..m_{n-1}):")
for n in range(2, 8):
    used = sorted(str(s) for s in dhat(n).free_symbols)
    allowed = {f"m{j}" for j in range(1, n)}
    assert set(used) <= allowed, (n, used, allowed)
    print(f"    dhat_{n}: {used}   OK")

# ---------------------------------------------------------------------------
# 3.  eq:moments, second form
# ---------------------------------------------------------------------------
print("\ncheck 3: eq:moments,  l[w^l] log(d1 chi(w)/w)  ==  [t^l] (t/h(t))^l")
ds = sp.symbols("d1:10")
h = [sp.Integer(0)] + [ds[j - 1] for j in range(1, N)]
chi = revert(h)
hQ = h[1:] + [sp.Integer(0)]                 # h/t, constant term d1
chiQ = chi[1:] + [sp.Integer(0)]             # chi/w, constant term 1/d1
d1chiQ = [sp.expand(ds[0] * c) for c in chiQ]
logc = series_log(d1chiQ)
hQinv = inv(hQ)

for ell in range(1, N - 3):
    lhs = sp.expand(ell * logc[ell])
    rhs = power(hQinv, ell)[ell]
    assert is_zero(lhs - rhs), (ell, sp.expand(lhs - rhs))
    print(f"  l={ell}: OK")

# and the residue form  m_l = [t^l] (t/h)^l  with h = 1 - f
print("\n  (paper writes h = 1 - f, so (t/(1-f))^l = (t/h)^l -- same object)")

# ---------------------------------------------------------------------------
# 4.  the key lemma driving the Lean proof
# ---------------------------------------------------------------------------
print("\ncheck 4: key lemma  [w^j] (v^(j+1) * D(w*u))  ==  [j = 0]")
us = sp.symbols("u0:10")
uu = list(us[:N])
vv = inv(uu)
f = [sp.Integer(0)] + uu[: N - 1]
fp = deriv(f)

for j in range(0, 7):
    cj = power(vv, j + 1)
    cj = mul(cj, fp)[j]
    want = sp.Integer(1) if j == 0 else sp.Integer(0)
    assert is_zero(cj - want), (j, sp.cancel(cj))
    print(f"  j={j}: {sp.cancel(cj)}   OK")

print("\ncheck 5: change of variables  [w^{m-1}]((X^k o f) v^m f')  ==  [w^{m-1}] X^k")
for m in range(1, 7):
    for k in range(0, 8):
        lhs = mul(mul(power(f, k), power(vv, m)), fp)[m - 1]
        rhs = sp.Integer(1) if k == m - 1 else sp.Integer(0)
        assert is_zero(lhs - rhs), (m, k, sp.cancel(lhs))
    print(f"  m={m}: OK for k=0..7")

print("\nALL PASS")
