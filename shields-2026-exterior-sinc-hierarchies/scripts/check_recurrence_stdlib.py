#!/usr/bin/env python3
r"""Dependency-free audit (Python standard-library ``fractions`` only --- no
sympy, no mpmath, no floating point).

Covers the exactly-rational algebra of

  * Section 3 (Staircase Toeplitz pencils and Sturm arrays), and
  * the exact centroid of Section 10 (Exact identities at exterior rank one),

for the reciprocal pencil  F_p(t) = 1/(1-p+p f(t)) = sum_n B_n(p) t^n  with
staircase minor  D_{n,k}(p) = det[B_{n-i+j}(p)]_{i,j=1}^k
                            = det[c_{k+j-i}(p)]_{i,j=0}^{n-1},  c_0=1, c_n=p d_n.

Every quantity is a polynomial in p with rational coefficients, so each identity
is checked as an *exact* polynomial equality (or an exact rational inequality),
with no tolerance.  Verified here:

  * B_n(p) via the reciprocal recurrence  vs  the independent geometric sum
    B_n = sum_{l=1}^n p^l [t^n] h(t)^l,  h = 1-f                 (eq:GF-intro, sec:scalar proof)
  * dual Jacobi--Trudi   det[c_{k+j-i}]_{n} = det[B_{n-i+j}]_{k}  (Lemma 3, eq:dual-JT)
  * Toda / Desnanot--Jacobi
        D_{n,k}^2 = D_{n+1,k}D_{n-1,k} + D_{n,k-1}D_{n,k+1}       (Lemma 3, eq:Toda)
  * strict Polya-frequency minor  det T_{n,k} > 0                (Lemma 4, eq:strict-rect)
  * degree, parity, endpoint signs                              (Prop 5, eq:Pk-endpoints)
        p^k | D_{n,k};  sgn P_{n,k}(0) = (-1)^{k(n-k)};  P_{n,k}(1) = det T_{n,k} > 0;
        odd k: deg P_{n,k} = n-k with positive leading coefficient
  * even k positivity  D_{n,k}(p) > 0 on (0,1)                   (Prop 5, eq:D-even-positive)
  * exact centroid  (1/(n-1)) sum_j rho_{n,j} = d_2/d_1^2        (cor:exact-centroid)

Two Polya-frequency symbols are used: a finite product f(t)=prod(1-t/x_j) with
rational zeros (fully exact) and the neutral cosine f(t)=cos(2 sqrt t) truncated
as a rational power series.  Everything below prints PASS/ALL PASS or aborts.
"""
from fractions import Fraction as Fr


# ---------------------------------------------------------------------------
# Minimal exact polynomial ring over Fraction.  A polynomial is a list of
# Fraction coefficients; index = degree; [Fr(0)] is zero.  The same list type
# doubles as a truncated power series in t (used for the h^l route).
# ---------------------------------------------------------------------------
def ptrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else Fr(0)) + (b[i] if i < len(b) else Fr(0))
                  for i in range(n)])


def psub(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else Fr(0)) - (b[i] if i < len(b) else Fr(0))
                  for i in range(n)])


def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            r[i + j] += ai * bj
    return ptrim(r)


def pshift(a, m):                 # multiply by p^m
    return ptrim([Fr(0)] * m + list(a))


def peval(a, x):
    s = Fr(0)
    for c in reversed(a):
        s = s * x + c
    return s


ZERO = [Fr(0)]
ONE = [Fr(1)]


def pdet(M):
    """Exact determinant of a matrix of polynomials by Laplace (division-free)."""
    n = len(M)
    if n == 0:
        return ONE
    if n == 1:
        return M[0][0]
    if n == 2:
        return psub(pmul(M[0][0], M[1][1]), pmul(M[0][1], M[1][0]))
    total = ZERO
    for j in range(n):
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        term = pmul(M[0][j], pdet(minor))
        total = padd(total, term) if j % 2 == 0 else psub(total, term)
    return total


def fact(m):
    r = 1
    for i in range(2, m + 1):
        r *= i
    return r


# ---------------------------------------------------------------------------
# Polya-frequency symbols, as coefficient lists d_n = [t^n] f(-t) >= 0.
# ---------------------------------------------------------------------------
def d_finite(xs):
    r"""f(t) = prod_j (1 - t/x_j);  d_n = [t^n] f(-t) = e_n(1/x_1,...) >= 0."""
    poly = ONE
    for x in xs:
        poly = pmul(poly, [Fr(1), Fr(1) / Fr(x)])   # (1 + t/x_j)
    return poly


def d_cosine(N):
    r"""f(t) = cos(2 sqrt t);  f(-t) = cosh(2 sqrt t);  d_n = 4^n/(2n)!."""
    return [Fr(4) ** n / fact(2 * n) for n in range(N + 1)]


def dget(d, i):
    return d[i] if 0 <= i < len(d) else Fr(0)


# ---------------------------------------------------------------------------
# Pencil objects as polynomials in p.
# ---------------------------------------------------------------------------
def c_entry(idx, d):
    r"""c_{idx}(p): c_0 = 1, c_n = p d_n (n>=1), 0 for idx<0 or beyond deg f."""
    if idx < 0:
        return ZERO
    if idx == 0:
        return ONE
    dv = dget(d, idx)
    return ZERO if dv == 0 else pshift([dv], 1)


def B_recurrence(d, N):
    r"""B_0=1, B_n(p) = sum_{i=1}^n (-1)^{i+1} c_i(p) B_{n-i}(p)  (eq:GF-intro)."""
    B = [ONE]
    for n in range(1, N + 1):
        acc = ZERO
        for i in range(1, n + 1):
            term = pmul(c_entry(i, d), B[n - i])
            acc = padd(acc, term) if i % 2 == 1 else psub(acc, term)
        B.append(acc)
    return B


def B_via_h_powers(d, n):
    r"""Independent route: B_n(p) = sum_{l=1}^n p^l [t^n] h(t)^l, h=1-f,
    h_m = (-1)^{m+1} d_m (m>=1), h_0=0  (Section 10 proof of lem:reversed-inverse).
    Valid for n>=1; B_0=1 is the empty-sum base handled separately."""
    if n == 0:
        return ONE
    h = [Fr(0)] * (n + 1)
    for m in range(1, n + 1):
        h[m] = (Fr(-1)) ** (m + 1) * dget(d, m)
    Bp = ZERO
    hp = ONE                                  # h^0 in t
    for l in range(1, n + 1):
        hp = pmul(hp, h)[:n + 1]              # h^l truncated to t^n
        coeff_tn = hp[n] if n < len(hp) else Fr(0)
        Bp = padd(Bp, pshift([coeff_tn], l))  # + p^l [t^n] h^l
    return Bp


def Dnk_c(n, k, d):
    r"""D_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}  (eq:Dnk-general)."""
    if n == 0:
        return ONE
    M = [[c_entry(k + j - i, d) for j in range(n)] for i in range(n)]
    return pdet(M)


def Dnk_B(n, k, B):
    r"""D_{n,k}(p) = det[B_{n-i+j}(p)]_{i,j=1}^{k}  (eq:dual-JT / eq:staircase-intro)."""
    if k == 0:
        return ONE
    Bidx = lambda m: B[m] if 0 <= m < len(B) else ZERO
    M = [[Bidx(n - i + j) for j in range(1, k + 1)] for i in range(1, k + 1)]
    return pdet(M)


def T_det(n, k, d):
    r"""det T_{n,k} = det[d_{k+j-i}]_{i,j=0}^{n-1}  (Lemma 4), an exact rational."""
    M = [[[dget(d, k + j - i)] for j in range(n)] for i in range(n)]
    return peval(pdet(M), Fr(0))


# ===========================================================================
# The audit.
# ===========================================================================
# Each model carries a flag `entire`: True for a genuine type-I Laguerre--Polya
# function with infinitely many positive zeros (the paper's hypothesis).  The
# finite product has only finitely many zeros, so the endpoint-sign law of
# Prop 5 --- whose proof needs det T_{k,n} = s_{(k^n)} > 0, a Schur function
# that VANISHES once the partition (k^n) has more rows n than the number of
# variables (here 3) --- holds only while n does not exceed the zero count.
# The hypothesis-free determinant identities (recurrence, dual JT, Toda,
# rectangular minor with k <= #zeros, and the formal centroid) hold for both.
MODELS = [
    ("finite product f=(1-t)(1-t/2)(1-t/3)", d_finite([1, 2, 3]), False),
    ("neutral cosine f=cos(2 sqrt t)", d_cosine(14), True),
]

for name, d, entire in MODELS:
    Nmax = 7
    B = B_recurrence(d, Nmax + 3)

    # -- eq:GF-intro: reciprocal recurrence == independent h-power sum -------
    for n in range(0, Nmax + 1):
        assert B[n] == B_via_h_powers(d, n), (name, "B_n mismatch", n)
    print(f"PASS: B_n recurrence == geometric h-power sum (eq:GF-intro) [{name}]")

    for k in (1, 2, 3):
        for n in range(k, Nmax + 1):
            # -- Lemma 3 (eq:dual-JT): the two staircase determinants agree
            Dc = Dnk_c(n, k, d)
            Db = Dnk_B(n, k, B)
            assert Dc == Db, (name, "dual-JT", n, k)
        print(f"PASS: dual Jacobi--Trudi det[c]=det[B] (eq:dual-JT), k={k} [{name}]")

    # -- Lemma 3 (eq:Toda): Desnanot--Jacobi condensation ------------------
    for k in (1, 2, 3):
        for n in range(k + 1, Nmax):
            lhs = pmul(Dnk_c(n, k, d), Dnk_c(n, k, d))
            rhs = padd(pmul(Dnk_c(n + 1, k, d), Dnk_c(n - 1, k, d)),
                       pmul(Dnk_c(n, k - 1, d), Dnk_c(n, k + 1, d)))
            assert lhs == rhs, (name, "Toda", n, k)
    print(f"PASS: Toda / Desnanot--Jacobi D_{{n,k}}^2 = D_{{n+1,k}}D_{{n-1,k}}+D_{{n,k-1}}D_{{n,k+1}} (eq:Toda) [{name}]")

    # -- Lemma 4 (eq:strict-rect): strict positivity of the PF minor ------
    for k in (1, 2, 3):
        for n in range(1, Nmax + 1):
            assert T_det(n, k, d) > 0, (name, "strict-rect", n, k)
    print(f"PASS: strict Polya-frequency minor det T_{{n,k}} > 0 (eq:strict-rect) [{name}]")

    # -- Prop 5 (eq:Pk-endpoints, eq:D-even-positive) ----------------------
    # Requires the entire-function hypothesis (det T_{k,n} > 0 for all n); on the
    # finite product it holds only up to n = #zeros, so restrict n there.
    for k in (1, 2, 3):
        n_hi = Nmax if entire else 3
        for n in range(k, n_hi + 1):
            D = Dnk_c(n, k, d)
            # p^k | D_{n,k}: the k lowest coefficients vanish
            assert all(i >= len(D) or D[i] == 0 for i in range(k)), (name, "p^k | D", n, k)
            P = ptrim(D[k:])                       # P_{n,k} = D_{n,k}/p^k
            # P_{n,k}(1) = det T_{n,k} > 0
            assert peval(P, Fr(1)) == T_det(n, k, d) > 0, (name, "P(1)=detT", n, k)
            # sgn P_{n,k}(0) = (-1)^{k(n-k)}
            sgn0 = (P[0] > 0) - (P[0] < 0)
            assert sgn0 == (-1) ** (k * (n - k)), (name, "sgnP(0)", n, k)
            if k % 2 == 1:
                # odd k: exact degree n-k, positive leading coefficient
                assert len(P) - 1 == n - k and P[-1] > 0, (name, "deg/lead odd", n, k)
            else:
                # even k: D_{n,k}(p) > 0 throughout (0,1)
                for p0 in (Fr(1, 5), Fr(1, 2), Fr(4, 5)):
                    assert peval(D, p0) > 0, (name, "even>0", n, k, p0)
    print(f"PASS: degree/parity/endpoint signs + even-k positivity (eq:Pk-endpoints, eq:D-even-positive) [{name}]")

    # -- cor:exact-centroid: mean of rank-one roots = d_2/d_1^2 ----
    # P_{n,1} = B_n/p is monic-up-to-scale of degree n-1; sum of its roots is
    # -[p^{n-2}]/[p^{n-1}], which must equal (n-1) d_2/d_1^2.
    d1, d2 = dget(d, 1), dget(d, 2)
    for n in range(2, Nmax + 1):
        P = ptrim(B[n][1:])                        # divide B_n by p
        assert len(P) - 1 == n - 1, (name, "deg P_{n,1}", n)
        sum_roots = -P[n - 2] / P[n - 1]
        assert sum_roots == (n - 1) * d2 / d1 ** 2, (name, "centroid", n)
    print(f"PASS: exact centroid (1/(n-1)) sum rho = d_2/d_1^2 (cor:exact-centroid) [{name}]")

print("ALL PASS")
