r"""Paper section: rs:observations ("What the whole function observes") and rs:regular-end-seed
(the reflection \Psi), "Reflection uses the two own native caps G, C, with
\Psi(Z) = (GC)^{-1} J Z^T J (GC)".

Checks on random profiles, in exact rational arithmetic, the two facts behind the reflected run:

  1. the negative embedded proper inverse P = -E_C (h_{xi_i - zeta_j})^{-1} E_I^t of the half-turned
     profile (xi' = N - zeta_rev, zeta' = N - xi_rev) is P' = J P^T J on the coordinates 0..N,
     where J reverses the coordinate order;
  2. with Toeplitz units G, C (lower triangular), Psi(U) = (GC)^{-1} J U^T J (GC) is an involution,
     fixes every lower Toeplitz matrix, and is the conjugate of U -> J U^T J, so Psi(U) = -U'
     whenever the reflected block is the transposed-reversed one.
"""
import random
from fractions import Fraction
import sympy as sp

random.seed(11)


def build_profile(k, N):
    """xi_0 > xi_1 > ... > xi_k > 0 with xi_0 = N, zeta_0 > ... > zeta_k = 0, zeta_i <= xi_{i+1}."""
    while True:
        xs = sorted(random.sample(range(1, N), k), reverse=True)
        xi = [N] + xs
        zs = sorted(random.sample(range(1, N), k), reverse=True)
        zeta = zs + [0]
        if all(zeta[i] <= xi[i + 1] for i in range(k)):
            return xi, zeta


def hh(h, n):
    return h[n] if n >= 0 else 0


def embedded_P(xi, zeta, h, N):
    k = len(xi) - 1
    A = sp.Matrix(k, k, lambda i, j: hh(h, xi[i + 1] - zeta[j]))
    if A.det() == 0:
        return None
    Ainv = A.inv()
    P = sp.zeros(N + 1, N + 1)
    for j in range(k):
        for i in range(k):
            P[zeta[j], xi[i + 1]] += -Ainv[j, i]
    return P


def Jmat(n):
    return sp.Matrix(n, n, lambda i, j: 1 if i + j == n - 1 else 0)


def toeplitz_lower(c, n):
    return sp.Matrix(n, n, lambda i, j: c[i - j] if i >= j else 0)


checked = 0
for trial in range(60):
    k = random.randint(1, 3)
    N = random.randint(2 * k + 2, 9)
    xi, zeta = build_profile(k, N)
    h = [Fraction(1)] + [Fraction(random.randint(1, 9), random.randint(1, 9)) for _ in range(N)]
    P = embedded_P(xi, zeta, h, N)
    if P is None:
        continue
    xi_r = [N - zeta[k - i] for i in range(k + 1)]
    zeta_r = [N - xi[k - i] for i in range(k + 1)]
    # the rotated lists form a profile of the same kind
    assert xi_r[0] == N and zeta_r[-1] == 0
    assert all(xi_r[i] > xi_r[i + 1] for i in range(k)) and all(zeta_r[i] > zeta_r[i + 1] for i in range(k))
    assert all(zeta_r[i] <= xi_r[i + 1] for i in range(k))
    Pr = embedded_P(xi_r, zeta_r, h, N)
    J = Jmat(N + 1)
    assert Pr == J * P.T * J, (xi, zeta)
    # Psi algebra on a window of length d
    d = random.randint(2, 5)
    g = [Fraction(1)] + [Fraction(random.randint(-4, 4)) for _ in range(d - 1)]
    cc = [Fraction(1)] + [Fraction(random.randint(-4, 4)) for _ in range(d - 1)]
    G, C = toeplitz_lower(g, d), toeplitz_lower(cc, d)
    GC = G * C
    Jd = Jmat(d)
    assert Jd * GC.T * Jd == GC               # Toeplitz matrices are persymmetric
    Psi = lambda U: GC.inv() * Jd * U.T * Jd * GC
    U = sp.Matrix(d, d, lambda i, j: random.randint(-5, 5))
    assert Psi(Psi(U)) == U                   # involution
    T = toeplitz_lower([Fraction(random.randint(-3, 3)) for _ in range(d)], d)
    assert Psi(T) == T                        # fixes lower Toeplitz matrices
    # Psi(G^{-1} V G) = C^{-1} (J V^T J) C
    V = sp.Matrix(d, d, lambda i, j: random.randint(-5, 5))
    assert Psi(G.inv() * V * G) == C.inv() * (Jd * V.T * Jd) * C
    checked += 1
assert checked >= 30, checked
print("rotation/reflection checks:", checked, "profiles")
print("ALL PASS")
