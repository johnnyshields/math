"""The three coordinates of the terminal Laguerre inequality are ONE expression.

The inequality `a_1^2 >= 2 a_0 a_2` has been stated three ways, and they are sometimes described
as equivalent.  They are not merely equivalent -- they are the same polynomial in the same
coefficients, up to a positive factor:

  (1) a_1^2 - 2 a_0 a_2                      the Laguerre expression f'(0)^2 - f(0) f''(0)
  (2) 2 h_2 - h_1^2,  h_n = A_1^(n)          the reciprocal's head, and this one is EQUAL to (1)
  (3) padeBeta(0,1) - padeBeta(1,0)          the n = 1 Pade antidiagonal gap, equal to (1)/(a_0 a_1)

because A_1^(1) = a_1 and A_1^(2) = a_1^2 - a_0 a_2, while A_0^(1) = a_0, A_0^(2) = a_0^2,
A_1^(0) = A_2^(0) = 1 and A_2^(1) = a_2.

The script also pins the terminal identity the three coordinates share,

    a_1^2 - 2 a_0 a_2 = sum alpha_j^2 - sum beta_j^2,

with gamma absent, and the separation it produces: an entire symbol has slack, a symbol with a
pole violates the inequality always, and the exponential's tails b_n = m!/(n+m)! are entire with
nonnegative coefficients and violate it for every m >= 1.

Exact rational arithmetic throughout; no floating point anywhere.
"""

from fractions import Fraction as F


def coeffs(gamma, alphas, betas, N):
    """Exact Taylor coefficients of exp(gamma z) prod(1+a z)/prod(1-b z)."""
    L = []
    for m in range(N + 1):
        v = F(gamma) if m == 0 else F(0)
        for a in alphas:
            v += F(a) * (-F(a)) ** m
        for b in betas:
            v += F(b) ** (m + 1)
        L.append(v)
    a = [F(1)] + [F(0)] * N
    for n in range(N):
        s = F(0)
        for m in range(n + 1):
            s += L[m] * a[n - m]
        a[n + 1] = s / (n + 1)
    return a


def det_exact(M):
    n = len(M)
    if n == 0:
        return F(1)
    A = [row[:] for row in M]
    sign = 1
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        for row in range(col + 1, n):
            f = A[row][col] / pv
            if f == 0:
                continue
            for k in range(col, n):
                A[row][k] -= f * A[col][k]
    out = F(sign)
    for i in range(n):
        out *= A[i][i]
    return out


def Amn(a, m, n):
    """A_m^(n) = det[a_{m+i-j}]_{i,j=1..n}, a_mu = 0 for mu < 0."""
    if n == 0:
        return F(1)

    def entry(i, j):
        k = m + i - j
        return a[k] if 0 <= k < len(a) else F(0)

    return det_exact([[entry(i, j) for j in range(1, n + 1)] for i in range(1, n + 1)])


def padeBeta(a, m, n):
    return Amn(a, m + 1, n + 1) * Amn(a, m, n) / (Amn(a, m + 1, n) * Amn(a, m, n + 1))


FAMILIES = [
    ("gamma=0, one alpha", F(0), [F(1)], []),
    ("gamma=0, one beta", F(0), [], [F(1, 2)]),
    ("gamma=3, pure exp", F(3), [], []),
    ("mixed 2+2", F(1, 2), [F(2), F(1, 3)], [F(1, 4), F(1, 5)]),
    ("many params", F(0), [F(1, 2) ** i for i in range(1, 8)], [F(1, 3) ** j for j in range(1, 6)]),
    ("repeated alphas", F(7, 3), [F(1), F(1), F(1)], [F(1, 2), F(1, 7)]),
    ("pure pole triple", F(0), [], [F(1, 2), F(1, 3), F(1, 5)]),
    ("gamma large, one pole", F(11, 2), [], [F(1, 4)]),
]


def main():
    print("[1] the three coordinates are the SAME expression, not merely equivalent")
    for name, gamma, al, be in FAMILIES:
        a = coeffs(gamma, al, be, 8)
        target = a[1] ** 2 - 2 * a[0] * a[2]

        # coordinate (2): h_n = A_1^(n)
        h1, h2 = Amn(a, 1, 1), Amn(a, 1, 2)
        assert h1 == a[1], (name, h1, a[1])
        assert 2 * h2 - h1 ** 2 == target, (name, 2 * h2 - h1 ** 2, target)

        # coordinate (3): the n = 1 antidiagonal gap
        gap = padeBeta(a, 0, 1) - padeBeta(a, 1, 0)
        assert gap * (a[0] * a[1]) == target, (name, gap * a[0] * a[1], target)
        assert a[0] > 0 and a[1] > 0, (name, a[0], a[1])

        print(f"    {name:22s}  target = {str(target):>14s}   gap*(a0 a1) = {str(gap * a[0] * a[1]):>14s}")

    print("    2 h_2 - h_1^2 = a_1^2 - 2 a_0 a_2 IDENTICALLY (h_1 = a_1, h_2 = a_1^2 - a_0 a_2)")
    print("    padeBeta(0,1) - padeBeta(1,0) = (a_1^2 - 2 a_0 a_2) / (a_0 a_1), and a_0, a_1 > 0")
    print()

    print("[2] the terminal identity, and gamma dropping out")
    for name, gamma, al, be in FAMILIES:
        a = coeffs(gamma, al, be, 8)
        target = a[1] ** 2 - 2 * a[0] * a[2]
        rhs = sum((x * x for x in al), F(0)) - sum((y * y for y in be), F(0))
        assert target == rhs, (name, target, rhs)
        print(f"    {name:22s}  a_1^2 - 2a_0a_2 = {str(target):>14s} = sum alpha^2 - sum beta^2")

    # gamma really is absent: vary gamma alone, target must not move
    base = None
    for g in [F(0), F(1, 3), F(2), F(17, 5), F(100)]:
        a = coeffs(g, [F(2), F(1, 3)], [F(1, 4)], 6)
        t = a[1] ** 2 - 2 * a[0] * a[2]
        if base is None:
            base = t
        assert t == base, (g, t, base)
    print(f"    gamma swept over 0, 1/3, 2, 17/5, 100 at fixed parameters: target constant = {base}")
    print()

    print("[3] the separation the target makes")
    a = coeffs(F(0), [], [F(1, 2), F(1, 3), F(1, 5)], 8)
    t = a[1] ** 2 - 2 * a[0] * a[2]
    assert t < 0, t
    print(f"    pure-pole symbol violates:  target = {t} < 0")
    a = coeffs(F(4), [F(1), F(2)], [], 8)
    t = a[1] ** 2 - 2 * a[0] * a[2]
    assert t == F(5), t
    print(f"    entire symbol has slack:    target = {t} = 1^2 + 2^2, independent of gamma = 4")

    # the entire violators with nonnegative coefficients: b_n = m!/(n+m)!
    print("    entire violators with nonnegative coefficients, b_n = m!/(n+m)!:")
    import math
    for m in range(0, 5):
        b = [F(math.factorial(m), math.factorial(n + m)) for n in range(6)]
        t = b[1] ** 2 - 2 * b[0] * b[2]
        flag = "violates" if t < 0 else "control (exp)"
        print(f"        m = {m}: target = {str(t):>8s}  {flag}")
        if m >= 1:
            assert t < 0, (m, t)
        else:
            assert t == 0, (m, t)

    print()
    print("check_coordinate_identity.py: ALL PASS")


if __name__ == "__main__":
    main()
