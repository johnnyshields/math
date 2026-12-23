"""The reciprocal involution acts on the Newton ladder by PARITY, not uniformly.

Claim: N_k(recipSeq d) = (-1)^(k-1) N_k(d).  So the involution NEGATES the even rungs -- which is
what closes them to any argument from {IsPF, d_0 = 1} -- and FIXES the odd ones, which it
therefore says nothing about.

N_k is the k-th Newton-Girard polynomial in the coefficients: on prod(1 + alpha z) it is
sum alpha^k, and on the general Edrei form it is sum alpha^k + (-1)^(k-1) sum beta^k.

Exact rationals throughout.
"""

from fractions import Fraction as F


def coeffs(gamma, alphas, betas, N):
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


def recip(a, N):
    """Coefficients of 1/f(-z): sum_{k<=n} (-1)^k a_k e_{n-k} = [n=0]."""
    e = [F(1)] + [F(0)] * N
    for n in range(1, N + 1):
        s = F(0)
        for k in range(1, n + 1):
            s += (-1) ** k * a[k] * e[n - k]
        e[n] = -s
    return e


def newton(a, k):
    """N_k from the coefficients by Newton's identities, with a_0 = 1 assumed.

    e_j = (-1)^j? No: for f = prod(1 + alpha z), a_j is the j-th elementary symmetric function
    of the alphas.  Newton: p_k = sum_{i=1}^{k-1} (-1)^(i-1) e_i p_{k-i} + (-1)^(k-1) k e_k.
    """
    p = [F(0)] * (k + 1)
    for m in range(1, k + 1):
        s = F(0)
        for i in range(1, m):
            s += (-1) ** (i - 1) * a[i] * p[m - i]
        s += (-1) ** (m - 1) * m * a[m]
        p[m] = s
    return p[k]


def main():
    print("[1] N_k is the power sum on a pure product, and gamma enters only N_1")
    for name, gamma, al, be in [
        ("3 alphas", F(0), [F(1), F(1, 2), F(1, 3)], []),
        ("repeated alpha", F(0), [F(2), F(2), F(2)], []),
        ("gamma = 5, 2 alphas", F(5), [F(1), F(1, 4)], []),
    ]:
        a = coeffs(gamma, al, be, 14)
        for k in range(1, 8):
            got = newton(a, k)
            want = sum((x ** k for x in al), F(0)) + (F(gamma) if k == 1 else F(0))
            assert got == want, (name, k, got, want)
        print(f"    {name:22s}  N_k = sum alpha^k for k = 1..7  (gamma only in N_1)")
    print()

    print("[2] on the general Edrei form, N_k = sum alpha^k + (-1)^(k-1) sum beta^k")
    fams = [
        ("2 alphas, 2 betas", F(1, 2), [F(2), F(1, 3)], [F(1, 4), F(1, 5)]),
        ("pure pole triple", F(0), [], [F(1, 2), F(1, 3), F(1, 5)]),
        ("mixed, gamma large", F(7), [F(1)], [F(1, 2)]),
    ]
    for name, gamma, al, be in fams:
        a = coeffs(gamma, al, be, 16)
        for k in range(1, 9):
            got = newton(a, k)
            want = (sum((x ** k for x in al), F(0))
                    + (-1) ** (k - 1) * sum((y ** k for y in be), F(0))
                    + (F(gamma) if k == 1 else F(0)))
            assert got == want, (name, k, got, want)
        print(f"    {name:22s}  matches for k = 1..8")
    print()

    print("[3] THE PARITY LAW:  N_k(recip d) = (-1)^(k-1) N_k(d)")
    for name, gamma, al, be in fams + [("3 alphas", F(0), [F(1), F(1, 2), F(1, 3)], [])]:
        a = coeffs(gamma, al, be, 18)
        e = recip(a, 18)
        row = []
        for k in range(1, 9):
            lhs = newton(e, k)
            rhs = (-1) ** (k - 1) * newton(a, k)
            assert lhs == rhs, (name, k, lhs, rhs)
            row.append("fixed" if k % 2 == 1 else "negated")
        print(f"    {name:22s}  k=1..8: {', '.join(row)}")
    print()

    print("[4] the consequence, on one totally positive symbol")
    # geometric d_n = 1: PF to every order
    a = [F(1)] * 20
    n2, n3 = newton(a, 2), newton(a, 3)
    print(f"    d_n = 1 (PF to every order):  N_2 = {n2},  N_3 = {n3}")
    assert n2 < 0 and n3 > 0, (n2, n3)
    print("    N_2 < 0 refutes the EVEN rung from {IsPF, d_0 = 1}; N_3 > 0 does not refute the odd one")
    # and no PF symbol can refute N_3 >= 0, since N_3 = sum alpha^3 + sum beta^3 >= 0
    for name, gamma, al, be in fams:
        a = coeffs(gamma, al, be, 16)
        assert newton(a, 3) >= 0, name
    print("    N_3 = sum alpha^3 + sum beta^3 >= 0 on every family tested, poles included")
    print()
    print("check_parity_ladder.py: ALL PASS")


if __name__ == "__main__":
    main()
