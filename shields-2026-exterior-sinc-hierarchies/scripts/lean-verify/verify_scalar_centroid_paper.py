"""Independent check that `cor:exact-centroid` holds for concrete symbols f.

Builds B_n(p) from the paper's recurrence (`sec:scalar`),
    B_0 = 1,  B_n(p) = p * sum_{j=1}^n (-1)^{j+1} d_j B_{n-j}(p),
sets Q_n(p) = B_n(p)/(p d_1^n) -- monic of degree n-1 -- and compares the
centroid of its zeros, -[p^{n-2}] Q_n / (n-1), against d_2/d_1^2.

This validates the *statement* formalized in ScalarCentroid.lean, in particular
the d_n convention f(-t) = sum d_n t^n.
"""

import sympy as sp

p = sp.symbols("p")


def centroid(dcoeffs, n):
    """Centroid of the zeros of Q_n, from the B_n recurrence."""
    B = [sp.Integer(1)]
    for m in range(1, n + 1):
        B.append(sp.expand(p * sum((-1) ** (j + 1) * dcoeffs[j] * B[m - j]
                                   for j in range(1, m + 1))))
    Q = sp.Poly(sp.cancel(B[n] / (p * dcoeffs[1] ** n)), p)
    assert Q.degree() == n - 1, f"Q_{n} has degree {Q.degree()}, expected {n-1}"
    assert Q.LC() == 1, f"Q_{n} is not monic (LC = {Q.LC()})"
    return -Q.coeff_monomial(p ** (n - 2)) / (n - 1)


cases = {
    # f(t) = exp(-t):  f(-t) = exp(t),  d_n = 1/n!
    "exp(-t)": [sp.Rational(1, sp.factorial(k)) for k in range(0, 12)],
    # f(t) = 1/(1+t):  f(-t) = 1/(1-t),  d_n = 1
    "1/(1+t)": [sp.Integer(1)] * 12,
    # f(t) = exp(-t)/((1+t)(1+3t)):  d_n = coefficients of exp(t)/((1-t)(1-3t))
    "exp(-t)/((1+t)(1+3t))": None,
}

t = sp.symbols("t")
ser = sp.series(sp.exp(t) / ((1 - t) * (1 - 3 * t)), t, 0, 12).removeO()
cases["exp(-t)/((1+t)(1+3t))"] = [sp.expand(ser).coeff(t, k) for k in range(0, 12)]

for name, d in cases.items():
    target = d[2] / d[1] ** 2
    for n in range(2, 9):
        got = sp.simplify(centroid(d, n))
        assert sp.simplify(got - target) == 0, \
            f"{name}, n={n}: centroid {got} != d_2/d_1^2 = {target}"
    print(f"PASS  {name}:  centroid = d_2/d_1^2 = {target}  for n = 2..8")

print("\nALL PASS")
