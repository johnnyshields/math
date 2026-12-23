r"""Independent check of the Lean statements in EdreiClass/HEInvolution.lean.

Everything is recomputed from the *tableau* definitions the Lean module works
from, not from a symmetric-function library, so this tests the reading of

    completeHom b p beta = skewSchur (rect 1 p) bot b beta
    elemHom    a q alpha = skewSchur (rect q 1) bot a alpha

as h_p and e_q, and then the four Lean claims:

(A) completeHom n p x = h_p(x_0,...,x_{n-1})   (row tableaux = multisets)
    elemHom    n q x = e_q(x_0,...,x_{n-1})   (column tableaux = subsets)
(B) completeHom (n+1) (p+1) = completeHom n (p+1) + x_n * completeHom (n+1) p
(C) elemHom (n+1) (q+1) = elemHom n (q+1) + x_n * elemHom n q
(D) sum_{p+q=m} (-1)^q completeHom n p x * elemHom n q x = 0 for m >= 1
(E) superGF duality: (sum_m d_m t^m)(sum_m (-1)^m dv_m t^m) = 1 with
    d_m = superHom(b,a,m,beta,alpha), dv_m = superHom(a,b,m,alpha,beta)

Exact rational arithmetic throughout (fractions.Fraction).
"""
import itertools
from fractions import Fraction

# ---------------------------------------------------------------- tableau side


def row_tableaux(p, n):
    """BoundedSSYT of shape rect 1 p with entries < n: weakly increasing rows."""
    if p == 0:
        return [()]
    out = []
    for t in itertools.product(range(n), repeat=p):
        if all(t[j] <= t[j + 1] for j in range(p - 1)):
            out.append(t)
    return out


def col_tableaux(q, n):
    """BoundedSSYT of shape rect q 1 with entries < n: strictly increasing cols."""
    if q == 0:
        return [()]
    return [t for t in itertools.combinations(range(n), q)]


def completeHom(n, p, x):
    return sum((prod([x[i] for i in T]) for T in row_tableaux(p, n)), Fraction(0))


def elemHom(n, q, x):
    return sum((prod([x[i] for i in T]) for T in col_tableaux(q, n)), Fraction(0))


def prod(vals):
    r = Fraction(1)
    for v in vals:
        r *= v
    return r


def superHom(b, a, m, beta, alpha):
    return sum((completeHom(b, p, beta) * elemHom(a, m - p, alpha)
                for p in range(m + 1)), Fraction(0))


# ------------------------------------------------- reference symmetric functions


def h_ref(n, p, x):
    """Complete homogeneous: sum over multisets of size p from x_0..x_{n-1}."""
    if n == 0:
        return Fraction(1) if p == 0 else Fraction(0)
    return sum((prod([x[i] for i in c])
                for c in itertools.combinations_with_replacement(range(n), p)),
               Fraction(0))


def e_ref(n, q, x):
    """Elementary: sum over q-subsets of x_0..x_{n-1}."""
    return sum((prod([x[i] for i in c])
                for c in itertools.combinations(range(n), q)), Fraction(0))


# ---------------------------------------------------------------------- checks

X = [Fraction(2), Fraction(-3, 5), Fraction(7, 4), Fraction(1), Fraction(-1, 3),
     Fraction(5, 2)]

print("(A) tableau definitions equal h_p and e_q")
for n in range(0, 5):
    for m in range(0, 6):
        assert completeHom(n, m, X) == h_ref(n, m, X), ("h", n, m)
        assert elemHom(n, m, X) == e_ref(n, m, X), ("e", n, m)
print("  n <= 4, degree <= 5  OK")

print("(B) completeHom_succ_var: h^{n+1}_{p+1} = h^n_{p+1} + x_n h^{n+1}_p")
for n in range(0, 4):
    for p in range(0, 5):
        lhs = completeHom(n + 1, p + 1, X)
        rhs = completeHom(n, p + 1, X) + X[n] * completeHom(n + 1, p, X)
        assert lhs == rhs, ("B", n, p, lhs, rhs)
print("  n <= 3, p <= 4  OK")

print("(C) elemHom_succ_var: e^{n+1}_{q+1} = e^n_{q+1} + x_n e^n_q")
for n in range(0, 5):
    for q in range(0, 5):
        lhs = elemHom(n + 1, q + 1, X)
        rhs = elemHom(n, q + 1, X) + X[n] * elemHom(n, q, X)
        assert lhs == rhs, ("C", n, q, lhs, rhs)
print("  n <= 4, q <= 4  OK")

print("(D) sum_completeHom_mul_elemHom: sum_{p+q=m} (-1)^q h_p e_q = 0, m >= 1")
for n in range(0, 5):
    for m in range(0, 8):
        s = sum(((-1) ** (m - p) * completeHom(n, p, X) * elemHom(n, m - p, X)
                 for p in range(m + 1)), Fraction(0))
        want = Fraction(1) if m == 0 else Fraction(0)
        assert s == want, ("D", n, m, s)
print("  n <= 4, m <= 7  OK (m = 0 gives 1)")

print("(E) superGF duality: sum_{u+v=m} d_u (-1)^v dv_v = delta_{m,0}")
BETA = [Fraction(3, 2), Fraction(1, 5), Fraction(-2)]
ALPHA = [Fraction(4), Fraction(-1, 7), Fraction(2, 3)]
for b in range(0, 4):
    for a in range(0, 4):
        for m in range(0, 7):
            s = sum((superHom(b, a, u, BETA, ALPHA)
                     * (-1) ** (m - u) * superHom(a, b, m - u, ALPHA, BETA)
                     for u in range(m + 1)), Fraction(0))
            want = Fraction(1) if m == 0 else Fraction(0)
            assert s == want, ("E", b, a, m, s)
print("  b,a <= 3, m <= 6  OK")

print("ALL PASS")
