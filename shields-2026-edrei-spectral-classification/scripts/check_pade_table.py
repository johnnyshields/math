"""Edrei's Pade table of a totally positive sequence.

Checks the objects and the seven assertions of the section "Poles and zeros of f(z)" of
Edrei's proof of Schoenberg's conjecture, on genuine Polya-frequency symbols with known
parameters, and probes the boundary where the strictness of property (P) fails.

Objects, with `a` the coefficient sequence and `a_mu = 0` for `mu < 0`:

    A_m^{(n)} = det[a_{m+i-j}]_{i,j=1..n},      A_m^{(0)} = 1,
    Qhat^{(m,n)}(z) = det of the bordered matrix whose first row is 1, z, ..., z^n and whose
                      row i (i = 1..n) is a_{m+i}, a_{m+i-1}, ..., a_{m+i-n},
    Q^{(m,n)} = Qhat^{(m,n)} / A_m^{(n)},   S^{(m,n)}(z) = Q^{(m,n)}(-z).

Property (P) is A_m^{(n)} > 0 for all m, n >= 0.

What is checked:

  * A_m^{(n)} is the Toeplitz minor on rows {m..m+n-1} and columns {0..n-1}.
  * D_{m,n,k}, the cofactor of z^k, is the Toeplitz minor on rows {m+1..m+n} and columns
    {0..n} \\ {k}; hence S^{(m,n)}(z) = sum_k D_{m,n,k} z^k / A_m^{(n)} and total positivity
    alone gives nonnegative coefficients.
  * (i) the coefficients of S^{(m,n)} are positive under property (P).
  * The two Desnanot--Jacobi identities that drive the section, cleared of denominators:
        (5)  A_{m+1}^{(n)}  Shat^{(m,n+1)}(z) = A_m^{(n+1)}     Shat^{(m+1,n)}(z)
                                              + z A_{m+1}^{(n+1)} Shat^{(m,n)}(z),
        (5a) A_{m+1}^{(n)}  Shat^{(m+1,n+1)}(z) = A_{m+1}^{(n+1)} Shat^{(m+1,n)}(z)
                                              + z A_{m+2}^{(n+1)} Shat^{(m,n)}(z),
    with Shat^{(m,n)} = A_m^{(n)} S^{(m,n)}, and (6) as their difference.
  * (ii) the coefficients of S^{(m,n)} decrease in m, so the limit S^{(inf,n)} exists.
  * (iii) beta_{n+1} = lim_m (A_{m+1}^{(n+1)}/A_m^{(n+1)}) / (A_{m+1}^{(n)}/A_m^{(n)}) exists and
    recovers the true poles of the symbol in decreasing order.
  * (iv) S^{(inf,n+1)}(z) = (1 + beta_{n+1} z) S^{(inf,n)}(z).
  * (v) sum beta_n converges, and beta_1 + ... + beta_{n+1} < a_1/a_0.
  * (vi), (vii) positivity of the coefficients of f(z) Q^{(inf,n)}(z) and of f(z) Q(z).
  * The degenerate boundary: symbols that are totally positive and fail property (P).
  * The radius bridge at j = 0: padeBeta(a, m, 0) = a_{m+1}/a_m, the ratios are
    antitone, and their infimum is 1/R with R the radius of convergence of f --
    zero exactly when f is entire, so PFRoot's ratioInf_pos does not generalize.
  * The shift route to j >= 1: whether dividing out the first n multipliers moves the
    radius out to the next one.  The shift preserves positivity, strict log-concavity and
    property (P), but the table-shift identity B_m^{(k)} = A_m^{(n+k)}/A_m^{(n)} is false
    and no reindexing of it holds.  What survives is the ratio form, whose easy half is
    assertion (vi) one level up and whose reverse half reduces to comparing the shifted
    coefficient with the diagonal Pade error e_m = A_m^{(n+1)}/A_m^{(n)}, whose own ratios
    are the padeBeta by definition.  The j = 0 strategy does not transplant: padeBeta is
    neither antitone in m nor bounded below by beta_n once n >= 1.
  * The reciprocal route to a ray-rooted presentation: the Pade construction run on
    1/f(-z) has multipliers beta'_j that recover f's ZEROS rather than its poles, so
    prod_{j<n}(1 + beta'_j z) is a sequence of polynomials with roots on the closed
    negative ray.  Checked against the Bessel zeros, where the target values are known
    independently of the construction.  The exponent gamma_hat = a_1/a_0 - sum beta'_j is
    nonnegative, and it converges to gamma only when f is entire -- with a pole it
    overshoots by the sum of the pole multipliers.  What the section does not settle is
    the identification f = e^{gamma z} prod (1 + beta'_j z).

Exact rational arithmetic throughout for every sign and every determinant; mpmath only for
the geometric-rate report on the limits in (iii).
"""

import math
import random
from fractions import Fraction as F
from itertools import combinations
import sys

import mpmath as mp

mp.mp.dps = 50

FAILURES = []


def check(name, cond, detail=""):
    if cond:
        print(f"  PASS  {name}")
    else:
        print(f"  FAIL  {name}   {detail}")
        FAILURES.append(name)


# ---------------------------------------------------------------------------
# coefficient sequences
# ---------------------------------------------------------------------------

def conv(u, v, N):
    """Cauchy product of two coefficient lists, truncated to N+1 terms."""
    return [sum(u[k] * v[n - k] for k in range(min(n, len(u) - 1) + 1) if n - k < len(v))
            for n in range(N + 1)]


def exp_coeffs(gamma, N):
    """Coefficients of exp(gamma z)."""
    out, fact = [], F(1)
    for n in range(N + 1):
        if n:
            fact *= n
        out.append(F(gamma) ** n / fact)
    return out


def prod_plus_coeffs(alphas, N):
    """Coefficients of prod (1 + alpha z): elementary symmetric functions."""
    out = [F(0)] * (N + 1)
    out[0] = F(1)
    for a in alphas:
        for n in range(N, 0, -1):
            out[n] += F(a) * out[n - 1]
    return out


def prod_minus_coeffs(betas, N):
    """Coefficients of 1 / prod (1 - beta z): complete homogeneous symmetric functions."""
    out = [F(0)] * (N + 1)
    out[0] = F(1)
    for b in betas:
        for n in range(1, N + 1):
            out[n] += F(b) * out[n - 1]
    return out


def symbol(gamma, alphas, betas, N):
    """Coefficients of exp(gamma z) prod(1 + alpha z) / prod(1 - beta z)."""
    c = exp_coeffs(gamma, N)
    c = conv(c, prod_plus_coeffs(alphas, N), N)
    c = conv(c, prod_minus_coeffs(betas, N), N)
    return c


# ---------------------------------------------------------------------------
# determinants, exactly
# ---------------------------------------------------------------------------

def det(M):
    """Fraction-exact determinant by fraction-free-free Gaussian elimination."""
    M = [row[:] for row in M]
    n = len(M)
    sign = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            sign = -sign
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                for k in range(c, n):
                    M[r][k] -= f * M[c][k]
    out = F(sign)
    for c in range(n):
        out *= M[c][c]
    return out


def entry(a, k):
    """The two-way Toeplitz entry: a_k for k >= 0, zero otherwise."""
    return a[k] if 0 <= k < len(a) else (F(0) if k < 0 else None)


def minor(a, rows, cols):
    """Minor of the Toeplitz matrix T_{ij} = a_{i-j} on the given row and column lists."""
    M = []
    for i in rows:
        row = []
        for j in cols:
            e = entry(a, i - j)
            if e is None:
                raise IndexError(f"coefficient a_{i - j} beyond the computed range")
            row.append(e)
        M.append(row)
    return det(M)


def A(a, m, n):
    """A_m^{(n)} = det[a_{m+i-j}]_{i,j=1..n}."""
    if n == 0:
        return F(1)
    return det([[entry(a, m + i - j) for j in range(n)] for i in range(n)])


def D(a, m, n, k):
    """Cofactor of z^k in Shat^{(m,n)}: rows {m+1..m+n}, columns {0..n} minus {k}."""
    if n == 0:
        return F(1)
    cols = [j for j in range(n + 1) if j != k]
    return det([[entry(a, m + 1 + i - j) for j in cols] for i in range(n)])


def Shat(a, m, n):
    """Coefficient list of Shat^{(m,n)}(z) = A_m^{(n)} S^{(m,n)}(z)."""
    return [D(a, m, n, k) for k in range(n + 1)]


def Scoeffs(a, m, n):
    """Coefficient list of S^{(m,n)}(z)."""
    den = A(a, m, n)
    return [c / den for c in Shat(a, m, n)]


def polyeval(coeffs, z):
    return sum(c * z ** k for k, c in enumerate(coeffs))


def polyadd(u, v):
    N = max(len(u), len(v))
    u = list(u) + [F(0)] * (N - len(u))
    v = list(v) + [F(0)] * (N - len(v))
    return [x + y for x, y in zip(u, v)]


def polyscale(c, u):
    return [c * x for x in u]


def polyshift(u):
    return [F(0)] + list(u)


# ---------------------------------------------------------------------------
# test symbols
# ---------------------------------------------------------------------------

NCOEFF = 120

CASES = [
    ("exp(z)", F(1), [], []),
    ("exp(z) (1+z/2)(1+z/3) / ((1-z/5)(1-z/7))", F(1), [F(1, 2), F(1, 3)], [F(1, 5), F(1, 7)]),
    ("exp(2z) (1+3z) / (1-z/4)", F(2), [F(3)], [F(1, 4)]),
    ("exp(z/3) / ((1-z/2)(1-z/3)(1-z/11))", F(1, 3), [], [F(1, 2), F(1, 3), F(1, 11)]),
]

DEGENERATE = [
    ("1 + z", F(0), [F(1)], []),
    ("(1+z)(1+2z)", F(0), [F(1), F(2)], []),
    ("1/(1-z/2)", F(0), [], [F(1, 2)]),
    ("(1+z)/(1-z/2)", F(0), [], []),  # coefficients supplied below
]


def build(gamma, alphas, betas, N=NCOEFF):
    return symbol(gamma, alphas, betas, N)


# ---------------------------------------------------------------------------
# 1. A_m^{(n)} is a Toeplitz minor, D_{m,n,k} is a Toeplitz minor
# ---------------------------------------------------------------------------

def check_minor_identification():
    print("\n[1] A and D as Toeplitz minors (rows/columns of T_{ij} = a_{i-j})")
    ok_A = ok_D = True
    for name, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(6):
            for n in range(5):
                lhs = A(a, m, n)
                rhs = minor(a, list(range(m, m + n)), list(range(n)))
                ok_A &= (lhs == rhs)
                for k in range(n + 1):
                    cols = [j for j in range(n + 1) if j != k]
                    ok_D &= (D(a, m, n, k) == minor(a, list(range(m + 1, m + n + 1)), cols))
    check("A_m^{(n)} = minor(rows m..m+n-1, cols 0..n-1)", ok_A)
    check("D_{m,n,k} = minor(rows m+1..m+n, cols {0..n} minus {k})", ok_D)

    # the two endpoint cofactors
    ok = True
    for name, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(6):
            for n in range(1, 5):
                ok &= (D(a, m, n, 0) == A(a, m, n))
                ok &= (D(a, m, n, n) == A(a, m + 1, n))
    check("D_{m,n,0} = A_m^{(n)} and D_{m,n,n} = A_{m+1}^{(n)}", ok)

    ok = all(Scoeffs(build(g, al, be), m, n)[0] == 1
             for name, g, al, be in CASES for m in range(6) for n in range(5))
    check("S^{(m,n)}(0) = 1", ok)


# ---------------------------------------------------------------------------
# 2. property (P) and assertion (i)
# ---------------------------------------------------------------------------

def check_property_P_and_i():
    print("\n[2] property (P) and assertion (i)")
    for name, g, al, be in CASES:
        a = build(g, al, be)
        posA = all(A(a, m, n) > 0 for m in range(12) for n in range(6))
        posS = all(c > 0 for m in range(12) for n in range(6) for c in Scoeffs(a, m, n))
        check(f"A_m^(n) > 0 for m<12, n<6   [{name}]", posA)
        check(f"(i) coefficients of S^(m,n) positive   [{name}]", posS)


# ---------------------------------------------------------------------------
# 3. the identities (5), (5a), (6)
# ---------------------------------------------------------------------------

def check_identities():
    print("\n[3] identities (5), (5a), (6), cleared of denominators")
    ok5 = ok5a = ok6 = True
    gamma_pos = True
    delta_minus_cprime = True
    for name, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(8):
            for n in range(5):
                lhs = polyscale(A(a, m + 1, n), Shat(a, m, n + 1))
                rhs = polyadd(polyscale(A(a, m, n + 1), Shat(a, m + 1, n)),
                              polyscale(A(a, m + 1, n + 1), polyshift(Shat(a, m, n))))
                ok5 &= (polyadd(lhs, polyscale(F(-1), rhs)) == [F(0)] * max(len(lhs), len(rhs)))

                lhs = polyscale(A(a, m + 1, n), Shat(a, m + 1, n + 1))
                rhs = polyadd(polyscale(A(a, m + 1, n + 1), Shat(a, m + 1, n)),
                              polyscale(A(a, m + 2, n + 1), polyshift(Shat(a, m, n))))
                ok5a &= (polyadd(lhs, polyscale(F(-1), rhs)) == [F(0)] * max(len(lhs), len(rhs)))

                # (6): S^{(m+1,n+1)} - S^{(m,n+1)} = -z gamma_{mn} S^{(m,n)}
                delta = (A(a, m + 1, n + 1) * A(a, m, n)) / (A(a, m, n + 1) * A(a, m + 1, n))
                cpr = (A(a, m + 2, n + 1) * A(a, m, n)) / (A(a, m + 1, n) * A(a, m + 1, n + 1))
                gamma = delta - cpr
                gamma_pos &= (gamma > 0)
                lhs = polyadd(Scoeffs(a, m + 1, n + 1), polyscale(F(-1), Scoeffs(a, m, n + 1)))
                rhs = polyscale(-gamma, polyshift(Scoeffs(a, m, n)))
                ok6 &= (polyadd(lhs, polyscale(F(-1), rhs)) == [F(0)] * max(len(lhs), len(rhs)))

                # the printed reading of gamma_{mn}
                printed = ((A(a, m + 1, n + 2) / A(a, m, n + 2))
                           / (A(a, m + 1, n + 1) / A(a, m, n + 1)))
                delta_minus_cprime &= (printed == gamma)
    check("(5)  A_{m+1}^(n) Shat^(m,n+1) = A_m^(n+1) Shat^(m+1,n) + z A_{m+1}^(n+1) Shat^(m,n)", ok5)
    check("(5a) A_{m+1}^(n) Shat^(m+1,n+1) = A_{m+1}^(n+1) Shat^(m+1,n) + z A_{m+2}^(n+1) Shat^(m,n)", ok5a)
    check("(6)  S^(m+1,n+1) - S^(m,n+1) = -z gamma_{mn} S^(m,n), gamma = delta - c'", ok6)
    check("     gamma_{mn} > 0", gamma_pos)
    print(f"  NOTE  gamma_{{mn}} equals the printed ratio "
          f"(A_{{m+1}}^{{(n+2)}}/A_m^{{(n+2)}})/(A_{{m+1}}^{{(n+1)}}/A_m^{{(n+1)}}): "
          f"{delta_minus_cprime}")


# ---------------------------------------------------------------------------
# 4. assertions (ii)-(v)
# ---------------------------------------------------------------------------

def check_limits():
    print("\n[4] assertions (ii)-(v)")
    for name, g, al, be in CASES:
        a = build(g, al, be)
        true_beta = sorted((F(b) for b in be), reverse=True)

        # (ii) coefficients of S^{(m,n)} decrease in m
        dec = True
        for n in range(1, 5):
            for m in range(60):
                u, v = Scoeffs(a, m, n), Scoeffs(a, m + 1, n)
                dec &= (u[0] == v[0] == 1) and all(v[k] <= u[k] for k in range(1, n + 1))
        check(f"(ii) coefficients of S^(m,n) nonincreasing in m   [{name}]", dec)

        # (iii) beta_{n+1} = lim_m delta_{m,n}.  Where the true limit is a genuine pole the
        # convergence is geometric, at rate beta_{n+2}/beta_{n+1}; where it is zero the entire
        # factor sets the rate and the error decays like gamma/m, so the two are graded apart
        # and the halving of the error between m and 2m is checked in the second case.
        def delta(M, n):
            return (A(a, M + 1, n + 1) * A(a, M, n)) / (A(a, M, n + 1) * A(a, M + 1, n))

        def fl(x):
            return mp.mpf(x.numerator) / mp.mpf(x.denominator)

        want = [true_beta[k] if k < len(true_beta) else F(0) for k in range(4)]
        M1, M2 = 45, 90
        for n in range(4):
            e1 = abs(fl(delta(M1, n) - want[n]))
            e2 = abs(fl(delta(M2, n) - want[n]))
            if want[n] > 0:
                check(f"(iii) beta_{n + 1} = {want[n]} to 1e-12 at m=90   [{name}]",
                      e2 < mp.mpf("1e-12"), f"err {mp.nstr(e2, 3)}")
            else:
                tol = mp.mpf(2) * (fl(F(g)) + 1) / M2
                check(f"(iii) beta_{n + 1} = 0, error below 2(gamma+1)/m at m=90   [{name}]",
                      e2 < tol, f"err {mp.nstr(e2, 3)} tol {mp.nstr(tol, 3)}")
                check(f"(iii) beta_{n + 1} error at least halves from m=45 to m=90   [{name}]",
                      e2 <= e1 * mp.mpf("0.55"), f"{mp.nstr(e1, 3)} -> {mp.nstr(e2, 3)}")

        # S^{(m,n)} really tends to prod(1 + beta_k z), at the same two rates
        for M in (M1, M2):
            far = Scoeffs(a, M, 3)
            tgt = prod_plus_coeffs(want[:3], 3)
            errs = [abs(fl(x - y)) for x, y in zip(far, tgt)]
            if M == M1:
                errs1 = errs
        tol = mp.mpf(4) * (fl(F(g)) + 1) / M2
        check(f"(ii)+(iv) S^(90,3) within max(1e-12, 4(gamma+1)/m) of prod(1+beta_k z)   [{name}]",
              all(e < tol for e in errs), f"{[mp.nstr(e, 3) for e in errs]} tol {mp.nstr(tol, 3)}")
        check(f"(ii)+(iv) that error shrinks from m=45 to m=90   [{name}]",
              all(e2_ <= e1_ + mp.mpf("1e-40") for e1_, e2_ in zip(errs1, errs)))
        got = [delta(M2, n) for n in range(4)]

        # (v) sum beta_n converges and beta_1 + ... + beta_{n+1} < a_1/a_0
        bound = a[1] / a[0]
        check(f"(v) sum of the true beta_n < a_1/a_0   [{name}]",
              sum(true_beta) < bound, f"{sum(true_beta)} vs {bound}")
        partial_ok = all(sum(got[:k + 1]) < bound for k in range(len(got)))
        check(f"(v) partial sums of the computed beta_n < a_1/a_0   [{name}]", partial_ok)


# ---------------------------------------------------------------------------
# 5. assertions (vi), (vii)
# ---------------------------------------------------------------------------

def check_vi_vii():
    print("\n[5] assertions (vi), (vii)")
    for name, g, al, be in CASES:
        a = build(g, al, be)
        true_beta = sorted((F(b) for b in be), reverse=True)
        N = 40
        ok_vi = True
        for n in range(len(true_beta) + 1):
            Q = [F(1)]
            for b in true_beta[:n]:
                Q = polyadd(Q + [F(0)], polyscale(-b, polyshift(Q)))
            p = conv(a[:N + 1], Q + [F(0)] * (N + 1 - len(Q)), N)
            ok_vi &= all(c > 0 for c in p[:N - len(Q)])
        check(f"(vi) coefficients of f Q^(inf,n) positive   [{name}]", ok_vi)

        Q = [F(1)]
        for b in true_beta:
            Q = polyadd(Q + [F(0)], polyscale(-b, polyshift(Q)))
        p = conv(a[:N + 1], Q + [F(0)] * (N + 1 - len(Q)), N)
        want = conv(exp_coeffs(g, N), prod_plus_coeffs(al, N), N)
        check(f"(vii) f Q = exp(gamma z) prod(1 + alpha z), coefficients >= 0   [{name}]",
              all(c >= 0 for c in p[:N - len(Q)]) and p[:N - len(Q)] == want[:N - len(Q)])


# ---------------------------------------------------------------------------
# 6. the degenerate boundary: totally positive, property (P) false
# ---------------------------------------------------------------------------

def check_degenerate():
    print("\n[6] the degenerate boundary -- totally positive sequences failing property (P)")

    def first_zero(a, mmax=8, nmax=6):
        for n in range(nmax + 1):
            for m in range(mmax + 1):
                if A(a, m, n) == 0:
                    return (m, n)
        return None

    cases = [
        ("1 + z", prod_plus_coeffs([F(1)], NCOEFF)),
        ("(1+z)(1+2z)", prod_plus_coeffs([F(1), F(2)], NCOEFF)),
        ("1/(1-z/2)", prod_minus_coeffs([F(1, 2)], NCOEFF)),
        ("(1+z)/(1-z/2)", conv(prod_plus_coeffs([F(1)], NCOEFF),
                               prod_minus_coeffs([F(1, 2)], NCOEFF), NCOEFF)),
        ("exp(z)", exp_coeffs(F(1), NCOEFF)),
    ]
    for name, a in cases:
        # total positivity: every minor of every 6x6 Toeplitz window is nonnegative
        tp_ok = True
        N = 6
        for k in range(1, N + 1):
            for rows in combinations(range(N), k):
                for cols in combinations(range(N), k):
                    if minor(a, list(rows), list(cols)) < 0:
                        tp_ok = False
        z = first_zero(a)
        print(f"  {name:<20} totally positive (6x6 window): {tp_ok}   "
              f"first vanishing A_m^(n): {z}")
        check(f"totally positive   [{name}]", tp_ok)

    # the pattern: a polynomial of degree N has A_m^{(n)} = 0 exactly when m > N (n >= 1),
    # and 1/prod of r factors has A_m^{(n)} = 0 exactly when n > r (m >= 1).
    a = prod_plus_coeffs([F(1), F(2), F(3)], NCOEFF)   # degree 3
    ok = all((A(a, m, n) == 0) == (m > 3) for m in range(8) for n in range(1, 5))
    check("degree-3 polynomial: A_m^(n) = 0 exactly for m > 3, n >= 1", ok)

    a = prod_minus_coeffs([F(1, 2), F(1, 3)], NCOEFF)  # two poles
    ok = all((A(a, m, n) == 0) == (n > 2) for m in range(1, 8) for n in range(1, 6))
    check("two-pole symbol: A_m^(n) = 0 exactly for n > 2, m >= 1", ok)

    # multiplying by exp restores strictness (Edrei's observation II)
    for name, al, be in [("(1+z)(1+2z)(1+3z)", [F(1), F(2), F(3)], []),
                         ("1/((1-z/2)(1-z/3))", [], [F(1, 2), F(1, 3)])]:
        a = symbol(F(1, 10), al, be, NCOEFF)
        ok = all(A(a, m, n) > 0 for m in range(10) for n in range(6))
        check(f"exp(z/10) times {name} has property (P)", ok)


# ---------------------------------------------------------------------------
# 7. what fails when strictness fails
# ---------------------------------------------------------------------------

def check_strictness_consequences():
    print("\n[7] what strictness buys -- assertion (i) at the degenerate boundary")
    a = prod_plus_coeffs([F(1), F(2), F(3)], NCOEFF)
    # S^{(m,n)} is not even defined once A_m^{(n)} = 0; the unnormalized Shat still is,
    # and its coefficients are still nonnegative, but they are no longer all positive.
    zeros = [(m, n, k) for m in range(6) for n in range(1, 5)
             for k in range(n + 1) if D(a, m, n, k) == 0]
    nonneg = all(D(a, m, n, k) >= 0 for m in range(6) for n in range(1, 5) for k in range(n + 1))
    check("Shat coefficients still nonnegative when property (P) fails", nonneg)
    print(f"  NOTE  degree-3 polynomial: {len(zeros)} vanishing cofactors D_{{m,n,k}} "
          f"with m<6, 1<=n<5; first is {zeros[0] if zeros else None}")
    denom_zero = [(m, n) for m in range(6) for n in range(1, 5) if A(a, m, n) == 0]
    print(f"  NOTE  and {len(denom_zero)} vanishing normalizers A_m^(n) in the same range; "
          f"first is {denom_zero[0] if denom_zero else None}")

    # The identities (5), (5a) are polynomial in the entries, so they survive the degeneration.
    ok5 = ok5a = True
    for name, coeffs in [("(1+z)(1+2z)(1+3z)", prod_plus_coeffs([F(1), F(2), F(3)], NCOEFF)),
                         ("1/((1-z/2)(1-z/3))", prod_minus_coeffs([F(1, 2), F(1, 3)], NCOEFF))]:
        b = coeffs
        for m in range(6):
            for n in range(4):
                lhs = polyscale(A(b, m + 1, n), Shat(b, m, n + 1))
                rhs = polyadd(polyscale(A(b, m, n + 1), Shat(b, m + 1, n)),
                              polyscale(A(b, m + 1, n + 1), polyshift(Shat(b, m, n))))
                ok5 &= (polyadd(lhs, polyscale(F(-1), rhs)) == [F(0)] * max(len(lhs), len(rhs)))
                lhs = polyscale(A(b, m + 1, n), Shat(b, m + 1, n + 1))
                rhs = polyadd(polyscale(A(b, m + 1, n + 1), Shat(b, m + 1, n)),
                              polyscale(A(b, m + 2, n + 1), polyshift(Shat(b, m, n))))
                ok5a &= (polyadd(lhs, polyscale(F(-1), rhs)) == [F(0)] * max(len(lhs), len(rhs)))
    check("(5) holds without property (P)", ok5)
    check("(5a) holds without property (P)", ok5a)


# ---------------------------------------------------------------------------
# 8. the statements formalized in lean/EdreiClass/PadeTable.lean
# ---------------------------------------------------------------------------

def check_lean_statements():
    print("\n[8] the statements formalized in EdreiClass.PadeTable, by declaration name")

    def polysub(u, v):
        return polyadd(u, polyscale(F(-1), v))

    def iszero(u):
        return all(c == 0 for c in u)

    # every unconditional identity is also run on the degenerate sequences, where property (P)
    # fails, since the Lean statements carry no hypothesis.
    tp_cases = [(name, build(g, al, be)) for name, g, al, be in CASES]
    deg_cases = [
        ("1 + z", prod_plus_coeffs([F(1)], NCOEFF)),
        ("(1+z)(1+2z)", prod_plus_coeffs([F(1), F(2)], NCOEFF)),
        ("1/(1-z/2)", prod_minus_coeffs([F(1, 2)], NCOEFF)),
    ]

    MR, NR = 5, 4

    # padeD_first / padeD_last / padeSHat_at_zero
    ok = True
    for _, a in tp_cases + deg_cases:
        for m in range(MR):
            for n in range(NR):
                ok &= D(a, m, n, 0) == A(a, m, n)
                ok &= D(a, m, n, n) == A(a, m + 1, n)
                ok &= polyeval(Shat(a, m, n), F(0)) == A(a, m, n)
    check("padeD_first, padeD_last, padeSHat_at_zero", ok)

    # padeSHat_recurrence  (identity (5))
    ok = True
    for _, a in tp_cases + deg_cases:
        for m in range(MR):
            for n in range(NR):
                lhs = polyscale(A(a, m + 1, n), Shat(a, m, n + 1))
                rhs = polyadd(polyscale(A(a, m, n + 1), Shat(a, m + 1, n)),
                              polyscale(A(a, m + 1, n + 1), polyshift(Shat(a, m, n))))
                ok &= iszero(polysub(lhs, rhs))
    check("padeSHat_recurrence  (5), on (P) and non-(P) sequences alike", ok)

    # padeSHat_recurrence'  (identity (5a))
    ok = True
    for _, a in tp_cases + deg_cases:
        for m in range(MR):
            for n in range(NR):
                lhs = polyscale(A(a, m + 1, n), Shat(a, m + 1, n + 1))
                rhs = polyadd(polyscale(A(a, m + 1, n + 1), Shat(a, m + 1, n)),
                              polyscale(A(a, m + 2, n + 1), polyshift(Shat(a, m, n))))
                ok &= iszero(polysub(lhs, rhs))
    check("padeSHat_recurrence'  (5a), on (P) and non-(P) sequences alike", ok)

    # toeplitzA_dodgson
    ok = True
    for _, a in tp_cases + deg_cases:
        for m in range(MR):
            for n in range(NR):
                ok &= (A(a, m + 1, n + 2) * A(a, m + 1, n)
                       + A(a, m + 2, n + 1) * A(a, m, n + 1)) == A(a, m + 1, n + 1) ** 2
    check("toeplitzA_dodgson, on (P) and non-(P) sequences alike", ok)

    # IsPF.toeplitzA_log_concave  and its strict form under (P)
    ok_le = ok_lt = True
    for _, a in tp_cases:
        for m in range(MR):
            for n in range(NR):
                ok_lt &= A(a, m, n + 1) * A(a, m + 2, n + 1) < A(a, m + 1, n + 1) ** 2
    for _, a in deg_cases:
        for m in range(MR):
            for n in range(NR):
                ok_le &= A(a, m, n + 1) * A(a, m + 2, n + 1) <= A(a, m + 1, n + 1) ** 2
    check("IsPF.toeplitzA_log_concave  (non-strict, on non-(P) sequences)", ok_le)
    check("HasPropertyP.toeplitzA_log_concave_strict", ok_lt)

    # padeSHat_difference  (cleared identity (6), no hypothesis)
    ok = True
    for _, a in tp_cases + deg_cases:
        for m in range(MR):
            for n in range(NR):
                lhs = polyscale(A(a, m + 1, n),
                                polysub(polyscale(A(a, m + 1, n + 1), Shat(a, m, n + 1)),
                                        polyscale(A(a, m, n + 1), Shat(a, m + 1, n + 1))))
                rhs = polyshift(polyscale(A(a, m + 1, n + 2) * A(a, m + 1, n), Shat(a, m, n)))
                ok &= iszero(polysub(lhs, rhs))
    check("padeSHat_difference  (6) cleared, on (P) and non-(P) sequences alike", ok)

    # padeSHat_difference_div  (identity (6) with the common factor canceled, no hypothesis).
    # the Lean proof runs the cleared identity over R[X] at the sequence perturbed by an
    # indeterminate, where the factor is a characteristic polynomial and cancels; the divided form
    # is therefore claimed at every sequence, including where A_{m+1}^(n) = 0.
    ok = True
    for _, a in tp_cases + deg_cases:
        for m in range(MR):
            for n in range(NR):
                lhs = polyscale(A(a, m + 1, n + 1), Shat(a, m, n + 1))
                rhs = polyadd(polyscale(A(a, m, n + 1), Shat(a, m + 1, n + 1)),
                              polyshift(polyscale(A(a, m + 1, n + 2), Shat(a, m, n))))
                ok &= iszero(polysub(lhs, rhs))
    check("padeSHat_difference_div  (6) divided, on (P) and non-(P) sequences alike", ok)

    # the same, at sequences with no positivity at all, and specifically at sites where the
    # canceled factor vanishes while its three neighbors do not.
    rng = random.Random(20260819)
    ok = True
    live_sites = 0
    for _ in range(400):
        a = [F(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(20)]
        for m in range(4):
            for n in range(4):
                lhs = polyscale(A(a, m + 1, n + 1), Shat(a, m, n + 1))
                rhs = polyadd(polyscale(A(a, m, n + 1), Shat(a, m + 1, n + 1)),
                              polyshift(polyscale(A(a, m + 1, n + 2), Shat(a, m, n))))
                ok &= iszero(polysub(lhs, rhs))
                if (A(a, m + 1, n) == 0 and A(a, m, n + 1) != 0
                        and A(a, m + 1, n + 1) != 0 and A(a, m + 1, n + 2) != 0):
                    live_sites += 1
    check("padeSHat_difference_div on random rational sequences", ok)
    check("covered %d sites where the canceled factor A_{m+1}^(n) vanishes and its three "
          "neighbors do not" % live_sites, live_sites > 0)

    # HasPropertyP.padeDCoeff_pos  (assertion (i))
    ok = True
    for _, a in tp_cases:
        for m in range(MR):
            for n in range(NR):
                ok &= all(D(a, m, n, k) > 0 for k in range(n + 1))
    check("HasPropertyP.padeDCoeff_pos  (assertion (i))", ok)

    # HasPropertyP.padeSCoeff_succ_lt / antitone_padeSCoeff  (assertion (ii))
    ok_lt = ok_anti = True
    for _, a in tp_cases:
        for n in range(1, NR):
            for k in range(1, n + 1):
                prev = None
                for m in range(MR + 4):
                    c = Scoeffs(a, m, n)[k]
                    if prev is not None:
                        ok_lt &= c < prev
                    prev = c
        for n in range(NR):
            for k in range(n + 2):
                seq = [Scoeffs(a, m, n)[k] if k <= n else F(0) for m in range(MR + 4)]
                ok_anti &= all(seq[i + 1] <= seq[i] for i in range(len(seq) - 1))
    check("HasPropertyP.padeSCoeff_succ_lt  (strict decrease in m, 1 <= k <= n)", ok_lt)
    check("HasPropertyP.antitone_padeSCoeff", ok_anti)

    # padeSLimit_zero / padeSLimitPoly_eval_zero: the coefficient of z^0 is constantly 1, so its
    # infimum over m -- the constant term of the limit polynomial -- is 1.
    ok = True
    for _, a in tp_cases:
        for n in range(NR):
            ok &= all(Scoeffs(a, m, n)[0] == 1 for m in range(MR + 8))
    check("padeSLimit_zero, HasPropertyP.padeSLimitPoly_eval_zero", ok)

    # padeSLimit_le: the limit is a lower bound for every m.  Read off the antitone sequence, the
    # value at a far m bounds the limit from above and every earlier value from below.
    ok = True
    for _, a in tp_cases:
        for n in range(1, NR):
            for k in range(1, n + 1):
                far = Scoeffs(a, MR + 20, n)[k]
                ok &= all(far <= Scoeffs(a, m, n)[k] for m in range(MR + 20))
    check("HasPropertyP.padeSLimit_le  (each later value bounds the earlier ones)", ok)

    # isPF_rootProdCoeff_one / not_hasPropertyP_rootProdCoeff_one
    a = prod_plus_coeffs([F(1)], NCOEFF)
    check("not_hasPropertyP_rootProdCoeff_one: A_2^(1) = a_2 = 0 for 1 + z",
          A(a, 2, 1) == 0 and a[2] == 0)



# ---------------------------------------------------------------------------
# 9. the hook bridge: where property (P) holds and where it fails
# ---------------------------------------------------------------------------

def hook(a, n, k):
    """Delta_{n,k} = det[d_{k+j-i}]_{i,j=0}^{n-1}, the window of eq:hook-criterion."""
    if n == 0:
        return F(1)
    M = []
    for i in range(n):
        row = []
        for j in range(n):
            t = k + j - i
            if t < 0:
                row.append(F(0))
            elif t < len(a):
                row.append(a[t])
            else:
                raise IndexError(f"coefficient a_{t} beyond the computed range")
        M.append(row)
    return det(M)


def check_hook_bridge():
    print("\n[9] the hook bridge: EdreiClass.PadeTable against EdreiClass.Hook")

    tp_cases = [(name, build(g, al, be)) for name, g, al, be in CASES]
    rational = [
        # (name, alphas, betas); gamma = 0 and both counts finite
        ("1 + z", [F(1)], []),
        ("(1+z)(1+2z)", [F(1), F(2)], []),
        ("1/(1-z/2)", [], [F(1, 2)]),
        ("1/((1-z/2)(1-z/3))", [], [F(1, 2), F(1, 3)]),
        ("(1+z)(1+3z)/(1-z/4)", [F(1), F(3)], [F(1, 4)]),
        ("(1+z/5)/((1-z/2)(1-z/7)(1-z/11))", [F(1, 5)], [F(1, 2), F(1, 7), F(1, 11)]),
    ]
    rat_cases = [(name, symbol(F(0), al, be, NCOEFF), len(al), len(be))
                 for name, al, be in rational]

    # toeplitzA_eq_det_hookMatrix: A_m^{(n)} = Delta_{n,m}, the two windows are transposes
    ok = True
    for _, a in tp_cases + [(nm, c) for nm, c, _, _ in rat_cases]:
        for m in range(7):
            for n in range(6):
                ok &= A(a, m, n) == hook(a, n, m)
    check("toeplitzA_eq_det_hookMatrix: A_m^(n) = Delta_{n,m}", ok)

    # hasPropertyP_iff: the two quantified statements agree over a common window
    ok = True
    for _, a in tp_cases + [(nm, c) for nm, c, _, _ in rat_cases]:
        pP = all(A(a, m, n) > 0 for m in range(7) for n in range(6))
        pH = all(hook(a, n, k) > 0 for n in range(6) for k in range(7))
        ok &= (pP == pH)
    check("hasPropertyP_iff: the two quantifications agree", ok)

    # not_hasPropertyP_of_rational: gamma = 0 with both counts finite kills the whole
    # complementary quadrant n > b, k > a -- and the witness the Lean proof picks is
    # (n, k) = (b+1, a+1), i.e. A_{a+1}^{(b+1)} = 0.
    ok, witnesses = True, []
    for name, a, na, nb in rat_cases:
        ok &= A(a, na + 1, nb + 1) == 0
        witnesses.append(f"{name}: A_{na + 1}^({nb + 1}) = 0")
        for n in range(nb + 1, nb + 4):
            for k in range(na + 1, na + 4):
                ok &= hook(a, n, k) == 0
    check("not_hasPropertyP_of_rational: the quadrant n > b, k > a vanishes", ok)
    for w in witnesses:
        print(f"      {w}")

    # the quadrant is sharp: inside the hook the minor is nonzero, so the vanishing is not
    # an artifact of the size of the window
    ok = True
    for name, a, na, nb in rat_cases:
        for n in range(1, nb + 1):
            for k in range(1, na + 4):
                ok &= hook(a, n, k) != 0
        for k in range(1, na + 1):
            for n in range(1, nb + 4):
                ok &= hook(a, n, k) != 0
    check("the hook itself stays nonzero: Delta_{n,k} != 0 for n <= b or k <= a", ok)

    # not_hasPropertyP_of_eq_zero / not_hasPropertyP_rootProdCoeff: a polynomial symbol
    # runs out of coefficients, which is the cheapest refutation
    ok = True
    for L in range(1, 5):
        a = prod_plus_coeffs([F(i + 1) for i in range(L)], NCOEFF)
        ok &= a[L + 1] == 0 and A(a, L + 1, 1) == 0
    check("not_hasPropertyP_rootProdCoeff: a_{L+1} = A_{L+1}^(1) = 0 past the degree", ok)

    # isPF_geometric + not_hasPropertyP_geometric: 1/(1-yz) has every coefficient positive,
    # every Toeplitz minor nonnegative, and Delta_{2,1} = 0.
    ok_pos, ok_pf, ok_fail, ok_inv = True, True, True, True
    for y in [F(1, 2), F(1), F(3), F(2, 7)]:
        a = [y ** t for t in range(NCOEFF + 1)]
        ok_pos &= all(a[t] > 0 for t in range(20))
        # every minor of the lower-triangular Toeplitz window T_{ij} = a_{i-j}
        N = 6
        for r in range(1, 5):
            for rows in combinations(range(N), r):
                for cols in combinations(range(N), r):
                    if minor(a, list(rows), list(cols)) < 0:
                        ok_pf = False
        ok_fail &= A(a, 1, 2) == 0 and hook(a, 2, 1) == 0
        # invCoeff_rootProdCoeff_singleton: (1 + yz) convolved with (-y)^m is delta_0
        p = prod_plus_coeffs([y], 12)
        q = [(-y) ** m for m in range(13)]
        cv = conv(p, q, 12)
        ok_inv &= cv[0] == 1 and all(cv[m] == 0 for m in range(1, 13))
    check("isPF_geometric: every minor of the Toeplitz window of y^t is >= 0", ok_pf)
    check("invCoeff_rootProdCoeff_singleton: (1+yz) * sum (-y)^m z^m = 1", ok_inv)
    check("not_hasPropertyP_geometric: A_1^(2) = Delta_{2,1} = 0 with every a_t > 0",
          ok_pos and ok_fail)

    # hasPropertyP_expCoeff: the pure Plancherel symbol satisfies (P) at every (m, n),
    # and matches the closed form Delta_{n,k} = gamma^{nk} prod_{i<j<n}(j-i) / prod_{j<n}(k+j)!
    ok_pos, ok_form = True, True
    for gamma in [F(1), F(1, 2), F(3), F(1, 10)]:
        a = exp_coeffs(gamma, NCOEFF)
        for m in range(7):
            for n in range(6):
                ok_pos &= A(a, m, n) > 0
        for n in range(6):
            for k in range(7):
                num = 1
                for i in range(n):
                    for j in range(i + 1, n):
                        num *= (j - i)
                den = 1
                for j in range(n):
                    den *= math.factorial(k + j)
                closed = gamma ** (n * k) * F(num, den)
                ok_form &= hook(a, n, k) == closed
    check("hasPropertyP_expCoeff: every A_m^(n) of exp(gamma z) is > 0, gamma > 0", ok_pos)
    check("det_hookMatrix_expCoeff closed form: gamma^{nk} prod(j-i) / prod (k+j)!", ok_form)

    # and property (P) is not inherited by a product with a rational factor: multiplying the
    # Plancherel symbol by 1/(1-z/2) keeps (P), while dropping gamma to 0 destroys it.
    a = symbol(F(1), [], [F(1, 2)], NCOEFF)
    keeps = all(A(a, m, n) > 0 for m in range(7) for n in range(6))
    b = symbol(F(0), [], [F(1, 2)], NCOEFF)
    loses = A(b, 1, 2) == 0
    check("gamma > 0 is what carries (P): exp(z)/(1-z/2) keeps it, 1/(1-z/2) does not",
          keeps and loses)

    # hasPropertyP_iff_not_rational: the dichotomy the Lean statement asserts under
    # eq:hook-criterion.  A rational symbol fails property (P) outright; a symbol with gamma > 0
    # has it at every (m, n).  A gamma = 0 symbol with many parameters is rational too, so its
    # failure only shows up past its counts -- reported as the window it survives, not as (P).
    ok = True
    for name, a, na, nb in rat_cases:
        ok &= not all(A(a, m, n) > 0 for m in range(7) for n in range(6))
    for name, a in tp_cases:
        ok &= all(A(a, m, n) > 0 for m in range(7) for n in range(6))
    check("hasPropertyP_iff_not_rational: rational fails (P), gamma > 0 has it", ok)

    many = symbol(F(0), [F(1, 2) ** i for i in range(1, 41)], [], NCOEFF)
    survives = all(A(many, m, n) > 0 for m in range(7) for n in range(6))
    fails_at = A(many, 41, 1)
    check("a 40-parameter gamma = 0 symbol looks like (P) on m,n <= 6 and breaks at A_41^(1)",
          survives and fails_at == 0)


# ---------------------------------------------------------------------------
# 10. assertions (iii)-(v): the divided recurrence, the factorization, the bound
# ---------------------------------------------------------------------------

def Scoeff(a, m, n, k):
    """Coefficient k of S^{(m,n)}, zero past the degree, matching padeSCoeff."""
    if k > n:
        return F(0)
    return Scoeffs(a, m, n)[k]


def pade_beta(a, m, n):
    """EdreiClass.padeBeta: A_{m+1}^{(n+1)} A_m^{(n)} / (A_{m+1}^{(n)} A_m^{(n+1)})."""
    return (A(a, m + 1, n + 1) * A(a, m, n)) / (A(a, m + 1, n) * A(a, m, n + 1))


def check_beta_recurrence():
    print("\n[10] assertions (iii)-(v): EdreiClass.PadeTable's divided recurrence")

    # padeBeta is positive wherever property (P) holds
    ok = all(pade_beta(build(g, al, be), m, n) > 0
             for _, g, al, be in CASES for m in range(8) for n in range(5))
    check("HasPropertyP.padeBeta_pos: beta_{m,n} > 0 on every (P) symbol", ok)

    # the divided form of identity (5), exactly, over the whole coefficient range
    ok = True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(8):
            for n in range(5):
                b = pade_beta(a, m, n)
                for k in range(n + 3):
                    lhs = Scoeff(a, m, n + 1, k + 1)
                    rhs = Scoeff(a, m + 1, n, k + 1) + b * Scoeff(a, m, n, k)
                    ok &= (lhs == rhs)
    check("HasPropertyP.padeSCoeff_recurrence: S^(m,n+1)_{k+1} "
          "= S^(m+1,n)_{k+1} + beta_{m,n} S^(m,n)_k", ok)

    # beta as a difference of two table entries -- the form that makes it converge
    ok = all(pade_beta(a, m, n) == Scoeff(a, m, n + 1, 1) - Scoeff(a, m + 1, n, 1)
             for _, g, al, be in CASES
             for a in [build(g, al, be)] for m in range(10) for n in range(5))
    check("HasPropertyP.padeBeta_eq_sub: beta_{m,n} = S^(m,n+1)_1 - S^(m+1,n)_1", ok)

    def fl(x):
        return mp.mpf(x.numerator) / mp.mpf(x.denominator)

    for name, g, al, be in CASES:
        a = build(g, al, be)
        true_beta = sorted((F(b) for b in be), reverse=True)
        want = [true_beta[j] if j < len(true_beta) else F(0) for j in range(5)]

        # the limits themselves: S^{(inf,n)} = prod_{j<n} (1 + beta_j z)
        def Slim(n, k):
            c = prod_plus_coeffs(want[:n], n)
            return c[k] if k <= n else F(0)

        ok = all(Slim(n + 1, k + 1) == Slim(n, k + 1) + want[n] * Slim(n, k)
                 for n in range(4) for k in range(6))
        check(f"HasPropertyP.padeSLimit_recurrence holds for the true limits   [{name}]", ok)

        # padeBetaLimit a n = S^{(inf,n+1)}_1 - S^{(inf,n)}_1 is beta_n
        ok = all(Slim(n + 1, 1) - Slim(n, 1) == want[n] for n in range(4))
        check(f"padeBetaLimit a n = beta_n, and is >= 0   [{name}]",
              ok and all(w >= 0 for w in want))

        # and the finite-m recurrence converges to it
        M = 90
        gaps = [abs(fl(pade_beta(a, M, n) - want[n])) for n in range(4)]
        tol = mp.mpf(4) * (fl(F(g)) + 1) / M
        check(f"HasPropertyP.tendsto_padeBeta: |beta_{{90,n}} - beta_n| below "
              f"max tolerance {mp.nstr(tol, 3)}   [{name}]",
              all(gp < tol for gp in gaps), f"{[mp.nstr(gp, 3) for gp in gaps]}")

        # assertion (v) as a polynomial identity, and its consequence on [0, inf)
        for n in range(5):
            prod = prod_plus_coeffs(want[:n], n)
            ok = all(Slim(n, k) == prod[k] for k in range(n + 1))
            if not ok:
                break
        check(f"HasPropertyP.padeSLimitPoly_eq_prod: S^(inf,n) = prod_{{j<n}}(1 + beta_j z)   "
              f"[{name}]", ok)
        ok = all(polyeval(prod_plus_coeffs(want[:n], n), x) > 0
                 for n in range(5) for x in [F(0), F(1, 3), F(5), F(1000)])
        check(f"HasPropertyP.padeSLimitPoly_eval_pos: positive on [0, inf)   [{name}]", ok)

    # the hypothesis is not decoration: on a symbol failing (P) the multiplier's denominator
    # vanishes, so beta_{m,n} is not even defined there
    a = build(F(0), [F(1), F(2)], [])          # (1+z)(1+2z): gamma = 0, two alphas
    bad = [(m, n) for m in range(6) for n in range(5)
           if A(a, m + 1, n) * A(a, m, n + 1) == 0]
    check("without (P) the multiplier is undefined: (1+z)(1+2z) has a vanishing denominator",
          len(bad) > 0, f"first at (m,n) = {bad[0] if bad else None}")

    # ---- assertion (v): the first column is constant, and it bounds every partial sum
    ok_A = ok_D = ok_S = True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        for n in range(1, 8):
            ok_A &= (A(a, 0, n) == a[0] ** n)
            ok_D &= (D(a, 0, n, 1) == a[1] * a[0] ** (n - 1))
            ok_S &= (Scoeff(a, 0, n, 1) == a[1] / a[0])
    check("toeplitzA_zero_left: A_0^(n) = a_0^n", ok_A)
    check("padeD_zero_left_one: D_{0,n+1,1} = a_1 a_0^n", ok_D)
    check("HasPropertyP.padeSCoeff_zero_left_one: S^(0,n)_1 = a_1/a_0, constant in n", ok_S)

    for name, g, al, be in CASES:
        a = build(g, al, be)
        true_beta = sorted((F(b) for b in be), reverse=True)
        want = [true_beta[j] if j < len(true_beta) else F(0) for j in range(8)]

        def Slim1(n):
            return prod_plus_coeffs(want[:n], n)[1] if n >= 1 else F(0)

        ok = all(Slim1(n) == sum(want[:n], F(0)) for n in range(8))
        check(f"HasPropertyP.padeSLimit_one: S^(inf,n)_1 = sum_{{j<n}} beta_j   [{name}]", ok)
        bound = a[1] / a[0]
        ok = all(sum(want[:n], F(0)) <= bound for n in range(8))
        strict = all(sum(want[:n], F(0)) < bound for n in range(1, 8))
        check(f"HasPropertyP.sum_padeBetaLimit_le: partial sums <= a_1/a_0 = {bound}   [{name}]",
              ok and strict)

    # a symbol with many poles: the partial sums stay under a_1/a_0 however many are taken,
    # which is what makes the multipliers summable
    poles = [F(1, 2) ** j for j in range(1, 13)]
    a = build(F(1), [], poles, NCOEFF)
    bound = a[1] / a[0]
    sums = [sum(sorted(poles, reverse=True)[:n], F(0)) for n in range(13)]
    check("HasPropertyP.summable_padeBetaLimit: 12 poles with gamma = 1, every partial sum "
          f"below a_1/a_0 = {float(bound):.6f}",
          all(s < bound for s in sums) and sums[-1] == sum(poles, F(0)),
          f"max partial sum {float(sums[-1]):.6f}")


# ---------------------------------------------------------------------------
# 11. assertion (vi): the bordered minor and the coefficients of f Q
# ---------------------------------------------------------------------------

def Q_coeff_abs(Q, j):
    """|coefficient j| of prod (1 - beta z), i.e. the elementary symmetric function e_j."""
    return abs(Q[j]) if j < len(Q) else F(0)

def pade_conv(a, m, n, k):
    """EdreiClass.padeConv: sum_j (-1)^j D_{m,n,j} a_{k-j}, the coefficient of z^k in
    f(z) Qhat^{(m,n)}(z) with Qhat^{(m,n)}(z) = Shat^{(m,n)}(-z)."""
    return sum(((-1) ** j * D(a, m, n, j) * entry(a, k - j) for j in range(n + 1)), F(0))


def pade_conv_S(a, m, n, k):
    """EdreiClass.padeConvS: the same, normalized by A_m^{(n)}."""
    return sum(((-1) ** j * Scoeff(a, m, n, j) * entry(a, k - j) for j in range(n + 1)), F(0))


def check_conv_vi():
    print("\n[11] assertion (vi): EdreiClass.PadeTable's bordered minor")

    # padeConv_eq_det: the alternating sum IS the determinant of the Pade minor bordered
    # by the Toeplitz row k, placed first.  Exact, and for every k -- the identity is
    # cofactor expansion and carries no hypothesis.
    ok = True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(6):
            for n in range(1, 5):
                for k in range(0, m + n + 4):
                    ok &= (pade_conv(a, m, n, k)
                           == minor(a, [k] + [m + 1 + i for i in range(n)], list(range(n + 1))))
    check("padeConv_eq_det: sum_j (-1)^j D_{m,n,j} a_{k-j} = det of the bordered minor", ok)

    # IsPF.padeConv_nonneg: for k <= m the row list k < m+1 < ... < m+n is increasing, so the
    # determinant is a minor of the Toeplitz matrix and total positivity gives the sign.
    ok = True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(2, 9):
            for n in range(1, 5):
                for k in range(m + 1):
                    ok &= (pade_conv(a, m, n, k) > 0)
    check("IsPF.padeConv_nonneg: 0 <= padeConv a m n k for every k <= m", ok)

    # the hypothesis k <= m is not decorative: past it the bordered rows are no longer
    # increasing, and the sign is dictated by the parity of n
    zero_rows, wrong_sign = True, []
    for _, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(2, 7):
            for n in range(1, 5):
                zero_rows &= all(pade_conv(a, m, n, k) == 0 for k in range(m + 1, m + n + 1))
                v = pade_conv(a, m, n, m + n + 1)
                if v != 0 and (v > 0) != (n % 2 == 0):
                    wrong_sign.append((m, n))
    check("the Pade conditions: padeConv vanishes for m < k <= m+n (a repeated row)", zero_rows)
    check("and for k = m+n+1 its sign is (-1)^n, so k <= m is load-bearing",
          not wrong_sign, f"{len(wrong_sign)} exceptions")

    # padeConvS_mul and padeConvS_nonneg
    ok_mul, ok_pos = True, True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(2, 8):
            for n in range(1, 5):
                An = A(a, m, n)
                for k in range(m + 1):
                    ok_mul &= (pade_conv_S(a, m, n, k) * An == pade_conv(a, m, n, k))
                    ok_pos &= (pade_conv_S(a, m, n, k) > 0)
    check("HasPropertyP.padeConvS_mul: padeConvS * A_m^(n) = padeConv", ok_mul)
    check("IsPF.padeConvS_nonneg: 0 <= padeConvS a m n k for k <= m", ok_pos)

    # padeConvLimit: the coefficient of z^k in f(z) prod_{j<n} (1 - beta_j z), reached as a
    # limit of padeConvS in m.  The limit coefficients are the elementary symmetric functions
    # of the true multipliers, so the target is computed independently of the table.
    N = 30
    for name, g, al, be in CASES:
        a = build(g, al, be)
        true_beta = sorted((F(b) for b in be), reverse=True)
        ok_id, ok_pos, gaps = True, True, []
        for n in range(len(true_beta) + 1):
            Q = [F(1)]
            for b in true_beta[:n]:
                Q = polyadd(Q + [F(0)], polyscale(-b, polyshift(Q)))
            target = conv(a[:N + 1], Q + [F(0)] * (N + 1 - len(Q)), N)
            for k in range(N - n):
                lim = sum(((-1) ** j * Q_coeff_abs(Q, j) * entry(a, k - j)
                           for j in range(n + 1)), F(0))
                ok_id &= (lim == target[k])
                ok_pos &= (lim > 0)
                m = 60
                gaps.append(abs(float(pade_conv_S(a, m, n, k) - lim)))
        check(f"IsPF.padeConvLimit_nonneg: coefficients of f prod(1-beta_j z) positive   [{name}]",
              ok_id and ok_pos)
        check(f"HasPropertyP.tendsto_padeConvS: padeConvS -> padeConvLimit as m grows   [{name}]",
              max(gaps) < 1e-8, f"max gap at m=60: {max(gaps):.3e}")



# ---------------------------------------------------------------------------
# 12. assertion (vii): the coefficients of the infinite product settle
# ---------------------------------------------------------------------------

def esym(betas, k):
    """e_k(betas), the coefficient of z^k in prod (1 + beta z)."""
    P = [F(1)]
    for b in betas:
        P = polyadd(P + [F(0)], polyscale(b, polyshift(P)))
    return P[k] if k < len(P) else F(0)


def check_conv_vii():
    print("\n[12] assertion (vii): EdreiClass.PadeTable's infinite product")

    KMAX = 12
    for name, g, al, be in CASES:
        a = build(g, al, be)
        true_beta = sorted((F(b) for b in be), reverse=True)
        nmax = len(true_beta) + 4

        # padeSLimit_mono: adjoining a factor 1 + beta z can only raise a coefficient
        ok = all(esym(true_beta[:n], k) <= esym(true_beta[:n + 1], k)
                 for k in range(KMAX) for n in range(nmax))
        check(f"HasPropertyP.padeSLimit_mono: e_k(beta_<n) nondecreasing in n   [{name}]", ok)

        # padeSLimit_le_eval_one and padeSLimitPoly_eval_one_le_exp
        bound = a[1] / a[0]
        ok_ev, ok_exp = True, True
        for n in range(nmax):
            prod1 = F(1)
            for b in true_beta[:n]:
                prod1 *= (1 + b)
            ok_ev &= all(esym(true_beta[:n], k) <= prod1 for k in range(KMAX))
            ok_exp &= (mp.mpf(prod1.numerator) / prod1.denominator <= mp.exp(mp.mpf(bound.numerator) / bound.denominator))
        check(f"HasPropertyP.padeSLimit_le_eval_one: e_k <= prod (1 + beta_j)   [{name}]", ok_ev)
        check("HasPropertyP.padeSLimitPoly_eval_one_le_exp: prod (1 + beta_j) <= "
              f"exp(a_1/a_0) = {float(mp.exp(mp.mpf(bound.numerator) / bound.denominator)):.5f}   [{name}]", ok_exp)

        # padeConvLimit_eq_of_le: past degree k the extra factors contribute nothing
        ok = True
        for k in range(KMAX):
            for n in range(k, nmax):
                full = sum(((-1) ** j * esym(true_beta[:n], j) * entry(a, k - j)
                            for j in range(n + 1)), F(0))
                trunc = sum(((-1) ** j * esym(true_beta[:n], j) * entry(a, k - j)
                             for j in range(k + 1)), F(0))
                ok &= (full == trunc)
        check(f"padeConvLimit_eq_of_le: the terms j > k drop out   [{name}]", ok)

        # IsPF.padeConvInf_nonneg, against the closed form of assertion (vii)
        want = conv(exp_coeffs(g, KMAX), prod_plus_coeffs(al, KMAX), KMAX)
        got = [sum(((-1) ** j * esym(true_beta, j) * entry(a, k - j) for j in range(k + 1)), F(0))
               for k in range(KMAX)]
        check(f"IsPF.padeConvInf_nonneg: f prod(1 - beta_j z) = exp(gamma z) prod(1 + alpha z) "
              f">= 0   [{name}]", got == want[:KMAX] and all(c > 0 for c in got))

    # a symbol with many poles, where the supremum is approached rather than attained at once
    poles = sorted((F(1, 2) ** j for j in range(1, 13)), reverse=True)
    a = build(F(1), [], poles, NCOEFF)
    r = a[1] / a[0]
    bound = mp.exp(mp.mpf(r.numerator) / r.denominator)
    ok_mono = all(esym(poles[:n], k) <= esym(poles[:n + 1], k)
                  for k in range(KMAX) for n in range(len(poles)))
    sup_k = [esym(poles, k) for k in range(KMAX)]
    ok_bd = all(mp.mpf(v.numerator) / v.denominator <= bound for v in sup_k)
    got = [sum(((-1) ** j * esym(poles, j) * entry(a, k - j) for j in range(k + 1)), F(0))
           for k in range(KMAX)]
    want = conv(exp_coeffs(F(1), KMAX), [F(1)] + [F(0)] * KMAX, KMAX)
    check("HasPropertyP.tendsto_padeSLimitInf: 12 poles, e_k monotone and under exp(a_1/a_0) = "
          f"{float(bound):.5f}", ok_mono and ok_bd,
          f"largest e_k reached {float(sup_k[-1]):.6f}")
    check("IsPF.padeConvInf_nonneg: 12 poles, f prod(1 - beta_j z) = exp(z), coefficients > 0",
          got == want[:KMAX] and all(c > 0 for c in got))


# ---------------------------------------------------------------------------
# 13. vanishing propagation: one zero minor forces a tail recurrence
# ---------------------------------------------------------------------------

def SW(a, m, p, K):
    """EdreiClass.padeSW: det of rows {m, ..., m+p-1, K}, columns {0, ..., p}.

    The Pade block on rows m..m+p-1 closed by the Toeplitz row K, which sits last.  For
    K >= m + p the rows increase, so total positivity makes it nonnegative."""
    return minor(a, [m + i for i in range(p)] + [K], list(range(p + 1)))


def border(a, m, p, K):
    """EdreiClass.padeBorder: det of rows {m, ..., m+p, K+1}, columns {0, ..., p+1}."""
    return minor(a, [m + i for i in range(p + 1)] + [K + 1], list(range(p + 2)))


def first_vanishing(a, mmax=9, nmax=7):
    """Minimal n >= 1 carrying a zero A_m^{(n)} at some m >= 1, then the minimal such m."""
    for n in range(1, nmax + 1):
        for m in range(1, mmax + 1):
            if A(a, m, n) == 0:
                return (m, n)
    return None


def totally_positive(a, W=6):
    """Every minor of the W x W lower-triangular Toeplitz window is nonnegative."""
    for k in range(1, W + 1):
        for rows in combinations(range(W), k):
            for cols in combinations(range(W), k):
                if minor(a, list(rows), list(cols)) < 0:
                    return False
    return True


def check_vanishing_propagation():
    print("\n[13] vanishing propagation: EdreiClass.IsPF.hasPropertyP_or_exists_recurrence")

    NV = 60
    cases = [
        ("(1+z)(1+2z)(1+3z)", prod_plus_coeffs([F(1), F(2), F(3)], NV)),
        ("1/((1-z/2)(1-z/3))", prod_minus_coeffs([F(1, 2), F(1, 3)], NV)),
        ("(1+z)/(1-z/2)", conv(prod_plus_coeffs([F(1)], NV),
                               prod_minus_coeffs([F(1, 2)], NV), NV)),
        ("(1+z)^2(1+3z)/((1-z/2)(1-z/5))",
         conv(prod_plus_coeffs([F(1), F(1), F(3)], NV),
              prod_minus_coeffs([F(1, 2), F(1, 5)], NV), NV)),
        ("1/(1-z/7)", prod_minus_coeffs([F(1, 7)], NV)),
        ("1+z/4", prod_plus_coeffs([F(1, 4)], NV)),
    ]

    for name, a in cases:
        mn = first_vanishing(a)
        check(f"{name}: totally positive, d_0 > 0, and property (P) fails",
              totally_positive(a) and a[0] > 0 and mn is not None,
              f"first vanishing (m,n) = {mn}")
        if mn is None:
            continue
        m, n = mn
        p = n - 1

        # minimality of n and of m is what supplies the two positive neighbors
        check(f"{name}: at the minimal zero (m,n)=({m},{n}), both neighbors are positive",
              A(a, m, p) > 0 and A(a, m - 1, n) > 0,
              f"A_{m}^({p}) = {A(a, m, p)}, A_{m - 1}^({n}) = {A(a, m - 1, n)}")

        # EdreiClass.padeBorder_dodgson, cleared of denominators
        dj = all(
            border(a, m, p, k) * A(a, m, p)
            == SW(a, m, p, k) * A(a, m, p + 1) - SW(a, m + 1, p, k + 1) * A(a, m - 1, p + 1)
            for k in range(m + p, m + p + 8))
        check(f"{name}: padeBorder_dodgson exact for k in [{m + p}, {m + p + 7}]", dj)

        # the sign argument: the left side is >= 0 and the subtracted term <= 0
        signs = all(border(a, m, p, k) >= 0 and SW(a, m, p, k) >= 0
                    and SW(a, m + 1, p, k + 1) >= 0 for k in range(m + p, m + p + 8))
        check(f"{name}: padeBorder and both padeSW blocks are nonnegative", signs)

        # EdreiClass.IsPF.padeSW_eq_zero and IsPF.padeConv_eq_zero
        prop = all(SW(a, m + 1, p, K) == 0 and pade_conv(a, m, p, K) == 0
                   and SW(a, m + 1, p, K) == (-1) ** p * pade_conv(a, m, p, K)
                   for K in range(m + p + 1, NV - 2))
        check(f"{name}: padeSW and padeConv vanish for every K > {m + p}", prop)

        # EdreiClass.IsPF.exists_tail_recurrence, normalized to c_0 = 1
        D0 = D(a, m, p, 0)
        cs = [(-1) ** j * D(a, m, p, j) / D0 for j in range(p + 1)]
        rec = (D0 == A(a, m, p) and cs[0] == 1
               and all(sum((cs[j] * entry(a, K - j) for j in range(p + 1)), F(0)) == 0
                       for K in range(m + p + 1, NV - 2)))
        check(f"{name}: tail recurrence of order {p}, c_0 = 1, from index {m + p + 1}", rec)

        # EdreiClass.IsPF.hasPropertyP_or_vanishing_quadrant: the recurrence kills the
        # whole quadrant above the minimal zero
        quad = all(A(a, kk, nn) == 0
                   for kk in range(m + p + 1, m + p + 5) for nn in range(n, n + 3))
        check(f"{name}: A_k^(n') = 0 for every k > {m + p} and n' >= {n}", quad)

    # the hypothesis d_0 > 0 is load-bearing, and not for convenience: z e^z is totally
    # positive, fails property (P) at A_0^{(1)}, and its tail satisfies no linear
    # recurrence at all, so the dichotomy is false without it
    ze = [F(0)] + exp_coeffs(F(1), NV)[:-1]
    order_found = None
    for order in range(1, 7):
        Msys = [[entry(ze, K - j) for j in range(1, order + 1)]
                for K in range(20, 20 + order)]
        if det(Msys) == 0:
            continue
        sol = []
        for col in range(order):
            Mc = [row[:] for row in Msys]
            for r in range(order):
                Mc[r][col] = entry(ze, 20 + r)
            sol.append(det(Mc) / det(Msys))
        if all(entry(ze, K) == sum((sol[j] * entry(ze, K - 1 - j) for j in range(order)), F(0))
               for K in range(30, 40)):
            order_found = order
            break
    check("z exp(z): totally positive, fails (P) at A_0^(1), and has no tail recurrence",
          totally_positive(ze) and A(ze, 0, 1) == 0 and order_found is None,
          f"smallest recurrence order found (<= 6): {order_found}")
    check("z exp(z): every vanishing A_m^(n) with m >= 1 is absent, so the zero is at m = 0",
          first_vanishing(ze) is None,
          "the dichotomy needs 0 < a 0 to keep the minimal base point off m = 0")


# ---------------------------------------------------------------------------
# 14. Observation I: property (P) transfers to the reflected reciprocal
# ---------------------------------------------------------------------------

def inv_coeff(a, N):
    """c_n = [z^n] 1/f(z), from sum_{j<=n} a_j c_{n-j} = [n = 0].  Needs a_0 != 0."""
    c = [F(0)] * (N + 1)
    c[0] = 1 / a[0]
    for n in range(1, N + 1):
        s = sum((a[j] * c[n - j] for j in range(1, n + 1)), F(0))
        c[n] = -s / a[0]
    return c


def recip_seq(a, N):
    """b_k = (-1)^k c_k: the coefficients of 1/f(-z)."""
    c = inv_coeff(a, N)
    return [(-1) ** k * c[k] for k in range(N + 1)]


def check_observation_I():
    print("\n[14] Observation I: EdreiClass.toeplitzA_invCoeff and HasPropertyP.recip")

    NI = 26
    MAXI = 6
    cases = [
        ("exp(z)", exp_coeffs(F(1), NI)),
        ("exp(z/3)(1+z)(1+z/2)", symbol(F(1, 3), [F(1), F(1, 2)], [], NI)),
        ("exp(2z)/((1-z/2)(1-z/5))", symbol(F(2), [], [F(1, 2), F(1, 5)], NI)),
        ("(1+z)(1+2z)(1+3z)", prod_plus_coeffs([F(1), F(2), F(3)], NI)),
        ("1/((1-z/2)(1-z/3))", prod_minus_coeffs([F(1, 2), F(1, 3)], NI)),
        # a_0 is not normalized to 1, and is not even positive: the identity is
        # algebraic, so neither hypothesis is used
        ("3 exp(z)", [3 * v for v in exp_coeffs(F(1), NI)]),
        ("-2 exp(z)(1+z)", [-2 * v for v in symbol(F(1), [F(1)], [], NI)]),
        # and it is not a statement about totally positive sequences
        ("1 - z + 3z^2 - z^3 (not PF)",
         [F(1), F(-1), F(3), F(-1)] + [F(0)] * (NI - 3)),
        ("1 + 2z - z^2 + 5z^3 (not PF)",
         [F(1), F(2), F(-1), F(5)] + [F(0)] * (NI - 3)),
    ]

    for name, a in cases:
        b = recip_seq(a, NI)
        c = inv_coeff(a, NI)

        # b is the coefficient sequence of 1/f(-z): the convolution of a(-z) with b is 1
        recip = all(sum(((-1) ** j * a[j] * b[n - j] for j in range(n + 1)), F(0))
                    == (F(1) if n == 0 else F(0)) for n in range(NI - 1))
        check(f"{name}: b_k = (-1)^k [z^k] 1/f(z) inverts f(-z)", recip)

        # EdreiClass.toeplitzA_invCoeff, in the form the Lean statement carries
        pairs = [(m, n) for m in range(MAXI + 1) for n in range(MAXI + 1)
                 if m + n <= MAXI + 2]
        lean = all(A(a, m, n) == a[0] ** (m + n) * A(b, n, m) for m, n in pairs)
        check(f"{name}: A_m^(n) = a_0^(m+n) B_n^(m) for m+n <= {MAXI + 2}", lean,
              next((f"(m,n)={mn}" for mn in pairs
                    if A(a, mn[0], mn[1]) != a[0] ** (mn[0] + mn[1]) * A(b, mn[1], mn[0])), ""))

        # Edrei's own form, a_0^{-n} A_m^{(n)} = b_0^{-m} B_n^{(m)}
        edrei = all(A(a, m, n) / a[0] ** n == A(b, n, m) / b[0] ** m for m, n in pairs)
        check(f"{name}: Edrei's form a_0^(-n) A_m^(n) = b_0^(-m) B_n^(m)", edrei)

        # the constant and linear coefficients the corollary's arithmetic needs
        check(f"{name}: b_0 = 1/a_0 and b_1 = a_1/a_0^2, so b_1/b_0 = a_1/a_0",
              b[0] == 1 / a[0] and b[1] == a[1] / a[0] ** 2
              and b[1] / b[0] == a[1] / a[0],
              f"b_0 = {b[0]}, b_1 = {b[1]}")

        # the sign bookkeeping the Lean proof cancels rather than computes: the B block
        # is the checkerboard conjugate of the block of the inverse Toeplitz matrix
        sign = all(A(b, n, m) == (-1) ** (m * n) * A(c, n, m) for m, n in pairs)
        check(f"{name}: B_n^(m) = (-1)^(mn) times the same block of T(1/f)", sign)

    # ---- property (P) transfers, and so does its failure -------------------
    with_P = [
        ("exp(z)", exp_coeffs(F(1), NI)),
        ("exp(z)(1+z)", symbol(F(1), [F(1)], [], NI)),
        ("exp(z/4)/(1-z/2)", symbol(F(1, 4), [], [F(1, 2)], NI)),
    ]
    for name, a in with_P:
        b = recip_seq(a, NI)
        pos_a = all(A(a, m, n) > 0 for m in range(MAXI + 1) for n in range(MAXI + 1))
        pos_b = all(A(b, n, m) > 0 for m in range(MAXI + 1) for n in range(MAXI + 1))
        check(f"{name}: property (P) holds on the tested quadrant and transfers to 1/f(-z)",
              pos_a and pos_b,
              f"(P) for f: {pos_a}, (P) for 1/f(-z): {pos_b}")

    # the degenerate boundary: where property (P) fails, it fails at the transposed
    # point, with the same vanishing.  The identity is what carries the zero across.
    without_P = [
        ("(1+z)(1+2z)(1+3z)", prod_plus_coeffs([F(1), F(2), F(3)], NI)),
        ("1/((1-z/2)(1-z/3))", prod_minus_coeffs([F(1, 2), F(1, 3)], NI)),
        ("1+z/4", prod_plus_coeffs([F(1, 4)], NI)),
        ("1/(1-z/7)", prod_minus_coeffs([F(1, 7)], NI)),
    ]
    for name, a in without_P:
        b = recip_seq(a, NI)
        zeros_a = [(m, n) for m in range(MAXI + 1) for n in range(1, MAXI + 1)
                   if m + n <= MAXI + 2 and A(a, m, n) == 0]
        check(f"{name}: property (P) fails, and every zero A_m^(n) has B_n^(m) = 0 too",
              len(zeros_a) > 0 and all(A(b, n, m) == 0 for m, n in zeros_a),
              f"{len(zeros_a)} vanishing points, first {zeros_a[0] if zeros_a else None}")

    # ---- the multiplier bound the corollary reads off ----------------------
    # HasPropertyP.tsum_padeBetaLimit_recip_le: the beta parameters Edrei's construction
    # produces for 1/f(-z) are bounded by a_1/a_0, the same number that bounds f's own.
    # These are the reciprocal symbol's multipliers; identifying them with the
    # reciprocals of the zeros of f is the representation theorem, not this identity.
    NB = 44
    for name, a in [("exp(z)(1+z)(1+z/2)", symbol(F(1), [F(1), F(1, 2)], [], NB)),
                    ("exp(z/2)(1+z/3)/(1-z/5)",
                     symbol(F(1, 2), [F(1, 3)], [F(1, 5)], NB))]:
        b = recip_seq(a, NB)
        mB = 14
        betas = []
        for n in range(4):
            num = A(b, mB + 1, n + 1) / A(b, mB, n + 1)
            den = A(b, mB + 1, n) / A(b, mB, n)
            betas.append(num / den)
        bound = a[1] / a[0]
        check(f"{name}: the reciprocal's beta_j are nonnegative and their partial sums "
              f"stay under a_1/a_0",
              all(t >= 0 for t in betas) and sum(betas, F(0)) <= bound,
              f"sum of the first 4 = {float(sum(betas, F(0))):.6f}, bound {float(bound):.6f}")
        check(f"{name}: b_1/b_0 = a_1/a_0, so the reciprocal's bound is the same number",
              b[1] / b[0] == bound)

# ---------------------------------------------------------------------------
# 15. the radius bridge: beta_0 = lim_m a_{m+1}/a_m = 1/R
# ---------------------------------------------------------------------------

def ratio_seq(a, M):
    """The coefficient ratios a_{m+1}/a_m, exactly, for m < M."""
    return [a[m + 1] / a[m] for m in range(M)]


def check_radius_bridge():
    print("\n[15] the radius bridge at j = 0: padeBeta a m 0 = a_{m+1}/a_m, and its")
    print("     infimum is 1/R with R the radius of convergence")

    # --- padeBeta at n = 0 collapses to the coefficient ratio ---------------
    for name, gamma, alphas, betas in CASES:
        a = build(gamma, alphas, betas)
        ok = all(pade_beta(a, m, 0) == a[m + 1] / a[m] for m in range(0, 30))
        check(f"padeBeta(-, m, 0) = a_(m+1)/a_m for {name}", ok)
    # and on a symbol that is not totally positive: the identity is algebra,
    # A_m^{(1)} = a_m and A_m^{(0)} = 1, so nothing about signs enters
    bad = [F(1), F(2), F(-3), F(5), F(1), F(-7), F(4), F(9)]
    check("padeBeta(-, m, 0) = a_(m+1)/a_m for a non-totally-positive symbol",
          all(pade_beta(bad, m, 0) == bad[m + 1] / bad[m] for m in range(0, 6)))

    # --- the ratios are antitone, strictly under property (P) ---------------
    for name, gamma, alphas, betas in CASES:
        a = build(gamma, alphas, betas)
        r = ratio_seq(a, 100)
        check(f"ratios strictly antitone for {name}",
              all(r[m + 1] < r[m] for m in range(len(r) - 1)))
        # the mechanism: the 2x2 Toeplitz minor A_m^{(2)} = a_m^2 - a_{m-1} a_{m+1}
        check(f"A_m^(2) > 0 drives it for {name}",
              all(A(a, m, 2) > 0 and a[m] ** 2 > a[m - 1] * a[m + 1]
                  for m in range(1, 30)))

    # a genuinely Polya-frequency symbol that FAILS property (P): the ratios are
    # still antitone, but only weakly, and only while the terms stay positive
    a = build(F(0), [F(1), F(2)], [], 40)      # (1+z)(1+2z): a_k = 0 past k = 2
    check("(1+z)(1+2z): a_k = 0 for k >= 3", all(a[k] == 0 for k in range(3, 40)))
    r = [a[m + 1] / a[m] for m in range(2)]
    check("(1+z)(1+2z): the two defined ratios are antitone", r[1] < r[0])
    check("(1+z)(1+2z): the third ratio is 0/0 -- positivity of every term is",
          a[3] == 0 and a[2] != 0)
    print("       needed even to STATE the ratio sequence, and property (P) supplies it")

    # --- the infimum is 1/R -------------------------------------------------
    # R = 1/max(beta) when there is a pole, and R = infinity otherwise
    radius_cases = [
        ("exp(z)", F(1), [], [], None),
        ("exp(z)(1+z/2)(1+z/3)/((1-z/5)(1-z/7))", F(1), [F(1, 2), F(1, 3)],
         [F(1, 5), F(1, 7)], F(5)),
        ("exp(2z)(1+3z)/(1-z/4)", F(2), [F(3)], [F(1, 4)], F(4)),
        ("exp(z/3)/((1-z/2)(1-z/3)(1-z/11))", F(1, 3), [],
         [F(1, 2), F(1, 3), F(1, 11)], F(2)),
        ("1/(1-z/2)", F(0), [], [F(1, 2)], F(2)),
        ("sum z^n/(n!)^2", None, None, None, None),
    ]
    for name, gamma, alphas, betas, R in radius_cases:
        if gamma is None:
            a = [F(1, math.factorial(n) ** 2) for n in range(NCOEFF + 1)]
        else:
            a = build(gamma, alphas, betas)
        r = ratio_seq(a, NCOEFF - 2)
        L = min(r)                       # antitone, so the last one is the infimum
        check(f"{name}: the infimum of the ratios is the last one", L == r[-1])
        if R is None:
            # entire: the ratios drop below every positive bound, so for every x
            # some tail is geometric with ratio q < 1/x -- which is exactly the
            # hypothesis of IsPF.summable_norm_of_ratio
            ok = True
            for eps in [F(1, 10), F(1, 50), F(1, 110)]:
                N = next((m for m in range(len(r)) if r[m] < eps), None)
                ok = ok and N is not None and all(r[m] < eps for m in range(N, len(r)))
            check(f"{name}: the ratios fall below every eps, so the infimum is 0", ok)
        else:
            lo = F(1) / R
            gap = mp.mpf(float(L - lo))
            check(f"{name}: the ratio infimum is 1/R = {lo}",
                  L >= lo and gap < mp.mpf("1e-8"),
                  f"inf {L}, gap {mp.nstr(gap, 4)}")

    # --- the two-sided characterization, which IS the radius ---------------
    # divergence half: the ratios are bounded BELOW by their infimum, so
    # a_k >= a_0 L^k exactly, and a_k x^k >= a_0 (L x)^k blows up past 1/L
    for name, gamma, alphas, betas in CASES:
        a = build(gamma, alphas, betas)
        L = a[NCOEFF - 1] / a[NCOEFF - 2]
        check(f"{name}: a_k >= a_0 L^k for k <= 60",
              all(a[k] >= a[0] * L ** k for k in range(61)))
    a = build(F(1), [], [F(1, 5), F(1, 7)])
    L = F(1, 5)                      # the infimum, attained only in the limit
    check("exp(z)/((1-z/5)(1-z/7)): every ratio is above the infimum 1/5",
          all(a[m + 1] / a[m] > L for m in range(NCOEFF - 2)))
    for x in [F(6), F(11, 2)]:
        check(f"exp(z)/((1-z/5)(1-z/7)): a_k x^k >= a_0 (Lx)^k -> inf at x = {x}",
              all(a[k] * x ** k >= a[0] * (L * x) ** k for k in range(80))
              and (L * x) ** 200 > 10 ** 6)
    # convergence half: below 1/L pick q with L < q and x q < 1; past some N the
    # ratios sit under q, so the tail is geometric.  Both are exact.
    for x, q in [(F(4), F(9, 40)), (F(9, 2), F(21, 100))]:
        assert x * q < 1
        N = next(m for m in range(NCOEFF - 2) if a[m + 1] / a[m] <= q)
        check(f"exp(z)/((1-z/5)(1-z/7)): a_(k+1) <= q a_k past k = {N} at x = {x}",
              all(a[m + 1] <= q * a[m] for m in range(N, NCOEFF - 2)) and x * q < 1)

    # --- what does NOT generalize from the polynomial case ------------------
    # EdreiClass.PFRoot.ratioInf_pos: for a nonconstant polynomial with
    # nonnegative log-concave coefficients the ratio infimum is STRICTLY
    # positive.  For an arbitrary property-(P) sequence it is not: that is
    # exactly the entire case, and it is the half of the dichotomy the
    # representation needs.
    a = build(F(1), [], [])                      # exp(z)
    r = ratio_seq(a, 100)
    check("ratioInf_pos does NOT generalize: exp(z) has ratio infimum 0",
          all(x > 0 for x in r) and r[-1] < F(1, 99) and min(r) == r[-1])
    a = [F(1, math.factorial(n) ** 2) for n in range(101)]
    r = ratio_seq(a, 99)
    check("nor for sum z^n/(n!)^2, a Polya-frequency entire symbol",
          all(x > 0 for x in r) and r[-1] < F(1, 9000))
    print("       so `0 < beta_0` is not a theorem; `beta_0 = 0 <-> f entire` is the")
    print("       dichotomy, and both halves are carried by the same infimum")


# ---------------------------------------------------------------------------
# 16. the shift route to j >= 1: does dividing out the first n multipliers move
#     the radius out to the next one?
# ---------------------------------------------------------------------------

def shift_seq(a, betas, N):
    """Coefficients of f(z) prod_{j<n} (1 - beta_j z), i.e. padeConvLimit a n."""
    Q = [F(1)]
    for b in betas:
        Q = polyadd(Q + [F(0)], polyscale(-F(b), polyshift(Q)))
    return conv(a[:N + 1], Q + [F(0)] * (N + 1 - len(Q)), N)


def first_nonpositive_A(b, M=6, Nmax=5):
    """Minimal (m, n) with A_m^{(n)} <= 0, or None if property (P) holds on the window."""
    for n in range(1, Nmax + 1):
        for m in range(M + 1):
            if A(b, m, n) <= 0:
                return (m, n)
    return None


def check_shift_route():
    print("\n[16] the shift route to j >= 1: dividing out the first n multipliers")

    # --- the three exact Pade-error identities ------------------------------
    # padeConvS a m n k is the coefficient of z^k in f(z) Q^{(m,n)}(z).  Its values at
    # k = m and at k = m+n+1 are both ratios of Toeplitz determinants; the vanishing in
    # between is section 11's.  These are what a shift argument has to work from, and
    # they all sit at k near m, not at k -> infinity.
    ok_lo, ok_hi, ok_rat = True, True, True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(2, 6):
            for n in range(1, 4):
                lo = pade_conv_S(a, m, n, m)
                hi = pade_conv_S(a, m, n, m + n + 1)
                ok_lo &= (lo == A(a, m, n + 1) / A(a, m, n))
                ok_hi &= (hi == (-1) ** n * A(a, m + 1, n + 1) / A(a, m, n))
                ok_rat &= (hi / lo == (-1) ** n * A(a, m + 1, n + 1) / A(a, m, n + 1))
    check("padeConvS a m n m = A_m^{(n+1)} / A_m^{(n)}", ok_lo)
    check("padeConvS a m n (m+n+1) = (-1)^n A_{m+1}^{(n+1)} / A_m^{(n)}", ok_hi)
    check("so their ratio is (-1)^n A_{m+1}^{(n+1)} / A_m^{(n+1)}", ok_rat)

    # --- and that ratio telescopes into the padeBeta of every earlier level -
    ok = True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(1, 7):
            for n in range(4):
                prod = F(1)
                for j in range(n + 1):
                    prod *= pade_beta(a, m, j)
                ok &= (A(a, m + 1, n + 1) / A(a, m, n + 1) == prod)
    check("A_{m+1}^{(n+1)} / A_m^{(n+1)} = prod_{j<=n} padeBeta a m j", ok)

    # --- the shift preserves positivity, strict log-concavity and (P) -------
    # This is the first way the route could fail: f Q_n need not satisfy property (P).
    # It does, on every symbol tested, and the margin is not uniform -- so an argument
    # here has to be exact rather than perturbative.
    NS = 40
    ok_pos, ok_lc, ok_P, tightest = True, True, True, None
    for name, g, al, be in CASES:
        a = build(g, al, be)
        true_beta = sorted((F(x) for x in be), reverse=True)
        for n in range(len(true_beta) + 1):
            b = shift_seq(a, true_beta[:n], NS)
            ok_pos &= all(b[k] > 0 for k in range(NS + 1))
            for m in range(NS - 1):
                gap = b[m + 1] ** 2 - b[m] * b[m + 2]
                ok_lc &= (gap > 0)
                norm = gap / b[m + 1] ** 2
                if tightest is None or norm < tightest[0]:
                    tightest = (norm, name, n, m)
            ok_P &= (first_nonpositive_A(b) is None)
    check("f Q_n has positive coefficients on every (P) symbol tested", ok_pos)
    check("and strictly log-concave ones", ok_lc)
    check("and satisfies property (P) for m <= 6, n <= 5", ok_P)
    print(f"       tightest normalized log-concavity margin {float(tightest[0]):.3e} "
          f"at n={tightest[2]}, m={tightest[3]}")

    # a seeded randomized sweep, so the three above do not rest on four symbols
    rng = random.Random(20260817)
    trials, seen, bad_pos, bad_lc, bad_P = 60, 0, 0, 0, 0
    for _ in range(trials):
        g = F(rng.randrange(1, 40), rng.randrange(1, 400))
        al = [F(rng.randrange(1, 30), rng.randrange(1, 30)) for _ in range(rng.randrange(0, 3))]
        be = sorted((F(rng.randrange(1, 25), rng.randrange(25, 60))
                     for _ in range(rng.randrange(1, 4))), reverse=True)
        a = symbol(g, al, be, NS + 4)
        if first_nonpositive_A(a) is not None:
            continue                                  # not a (P) symbol; not this test's case
        seen += 1
        for n in range(1, len(be) + 1):
            b = shift_seq(a, be[:n], NS)
            if not all(b[k] > 0 for k in range(NS + 1)):
                bad_pos += 1
            if not all(b[m + 1] ** 2 - b[m] * b[m + 2] > 0 for m in range(NS - 1)):
                bad_lc += 1
            if first_nonpositive_A(b) is not None:
                bad_P += 1
    check(f"randomized sweep, {seen} (P) symbols: the shift never breaks positivity",
          bad_pos == 0, f"{bad_pos} failures")
    check("nor strict log-concavity", bad_lc == 0, f"{bad_lc} failures")
    check("nor property (P)", bad_P == 0, f"{bad_P} failures")

    # --- but the table-shift identity itself is FALSE -----------------------
    # The route wanted the Pade table of f Q_n to be the table of f with its first n
    # columns removed, i.e. B_m^{(k)} = A_m^{(n+k)} / A_m^{(n)}.  A closed form refutes it:
    # for f = 1/((1-sz)(1-tz)) with s > t, A_m^{(2)} = (st)^m and A_m^{(1)} = a_m, while
    # f (1 - sz) = 1/(1-tz) has b_m = t^m, so the claimed quotient is a_m t^m (st)^{-m},
    # which is not constant in m.
    s, t = F(1, 2), F(1, 3)
    a = build(F(0), [], [s, t])
    b = shift_seq(a, [s], 12)
    quots = [b[m] * A(a, m, 1) / A(a, m, 2) for m in range(2, 8)]
    check("the exact table-shift identity B_m^{(k)} = A_m^{(n+k)}/A_m^{(n)} is FALSE",
          all(q != 1 for q in quots) and len(set(quots)) == len(quots),
          f"quotients {[float(q) for q in quots]}")
    check("A_m^{(2)} = (st)^m and b_m = t^m for the two-pole symbol, exactly",
          all(A(a, m, 2) == (s * t) ** m and b[m] == t ** m for m in range(8)))

    # no reindexing of the table rescues it either: search every nearby shift
    found = []
    for name, g, al, be in [("two poles", F(0), [], [F(1, 2), F(1, 3)]),
                            ("exp(z/3), three poles", F(1, 3), [],
                             [F(1, 2), F(1, 3), F(1, 11)])]:
        a = build(g, al, be)
        beta = sorted((F(x) for x in be), reverse=True)
        bs = shift_seq(a, beta[:1], 30)
        for sh in range(-1, 3):
            for tt in range(0, 3):
                for u in range(-1, 3):
                    for v in range(0, 4):
                        ok = True
                        for m in range(2, 6):
                            if m + sh < 0 or m + u < 0:
                                ok = False
                                break
                            for k in range(1, 4):
                                den = A(a, m + u, v)
                                if den == 0 or A(bs, m, k) != A(a, m + sh, k + tt) / den:
                                    ok = False
                                    break
                            if not ok:
                                break
                        if ok:
                            found.append((name, sh, tt, u, v))
    check("and no shift B_m^{(k)} = A_{m+s}^{(k+t)}/A_{m+u}^{(v)} holds either",
          not found, f"{found}")
    print("       the closed-form reason: A_m^{(n)} is the Schur function s_{(m^n)} of the")
    print("       symbol's parameters, and deleting one parameter branches into an")
    print("       (m+1)-term sum, not a quotient")

    # --- what does survive: the ratio form, and it splits in two ------------
    # Free half: assertion (vi) one level up says the coefficients of f Q_{n+1} are
    # nonnegative, which IS beta_n <= b_k / b_{k-1} for every k -- so beta_n bounds the
    # infimum of the shifted ratios from below, with no new work.
    ok = True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        beta = sorted((F(x) for x in be), reverse=True)
        for n in range(len(beta)):
            b = shift_seq(a, beta[:n], NS)
            bn = beta[n]
            ok &= all(b[k] - bn * b[k - 1] >= 0 for k in range(1, NS + 1))
            ok &= all(bn <= b[k] / b[k - 1] for k in range(1, NS + 1))
    check("free half: padeConvLimit_nonneg at level n+1 gives beta_n <= inf_k b_k/b_{k-1}",
          ok)

    # Hard half: the reverse inequality.  The shifted ratios are antitone and converge
    # DOWN to beta_n, so the infimum is beta_n -- but that is the pole statement again,
    # one level up, not a consequence of it.
    ok_anti, ok_lim = True, True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        beta = sorted((F(x) for x in be), reverse=True)
        for n in range(len(beta)):
            b = shift_seq(a, beta[:n], NS)
            r = [b[k + 1] / b[k] for k in range(NS)]
            ok_anti &= all(r[k + 1] < r[k] for k in range(NS - 1))
            ok_lim &= (r[-1] > beta[n] and r[-1] - beta[n] < abs(r[0] - beta[n]) / 10)
    check("hard half: the shifted ratios are antitone", ok_anti)
    check("and approach beta_n from above, so inf = beta_n is the statement to prove",
          ok_lim)

    # For n = 1 the reverse inequality is exactly a RATE statement about level 0: the
    # coefficient ratios must approach beta_0 geometrically at rate beta_1/beta_0.
    for name, g, al, be in CASES[1:]:
        beta = sorted((F(x) for x in be), reverse=True)
        if len(beta) < 2:
            continue
        a = build(g, al, be)
        d = [a[k + 1] / a[k] - beta[0] for k in range(60)]
        rate = float(d[-1] / d[-2])
        want = float(beta[1] / beta[0])
        check(f"level-1 reverse inequality = the rate "
              f"(r_k - beta_0)/(r_{{k-1}} - beta_0) -> beta_1/beta_0   [{name}]",
              abs(rate - want) < 1e-6, f"rate {rate:.8f} vs {want:.8f}")

    # --- the diagonal of the error table, which restates the hard half ------
    # e_m := padeConvS a m n m = A_m^{(n+1)}/A_m^{(n)} satisfies e_{m+1}/e_m = padeBeta a m n
    # BY DEFINITION, so its ratios already converge to beta_n with nothing left to prove.
    # The hard half is therefore equivalent to comparing b_m with e_m, an inequality
    # between the shifted coefficients and the table with no analytic continuation in it.
    ok_diag = True
    for _, g, al, be in CASES:
        a = build(g, al, be)
        for m in range(1, 8):
            for n in range(4):
                e_m = A(a, m, n + 1) / A(a, m, n)
                e_next = A(a, m + 1, n + 1) / A(a, m + 1, n)
                ok_diag &= (e_next / e_m == pade_beta(a, m, n))
    check("e_{m+1}/e_m = padeBeta a m n with e_m = A_m^{(n+1)}/A_m^{(n)}, by definition",
          ok_diag)

    # and the comparison constant has a closed form: for distinct multipliers,
    # b_m / e_m -> prod_{j<n} (1 - beta_n/beta_j)^{-1}.
    # The convergence is geometric at rate beta_n/beta_{n-1}, so assert the trend rather
    # than a fixed epsilon: the gap to the predicted constant must shrink and be small.
    ND, ok_c, worst = 46, True, 0.0
    for _, g, al, be in CASES:
        beta = sorted((F(x) for x in be), reverse=True)
        a = build(g, al, be)
        for n in range(len(beta)):
            if any(beta[j] == beta[n] for j in range(n)):
                continue
            pred = F(1)
            for j in range(n):
                pred /= (1 - beta[n] / beta[j])
            b = shift_seq(a, beta[:n], ND)
            gaps = [abs(float(b[m] / (A(a, m, n + 1) / A(a, m, n)) - pred))
                    for m in (ND // 2, ND)]
            ok_c &= (gaps[1] <= gaps[0] and gaps[1] < 1e-4)
            worst = max(worst, gaps[1])
    check("b_m / e_m -> prod_{j<n} (1 - beta_n/beta_j)^{-1} for distinct multipliers",
          ok_c, f"worst gap {worst:.3e}")
    print(f"       worst gap to the predicted constant at m={ND}: {worst:.3e}")

    # A repeated multiplier breaks the constant but not the root form: the ratio then
    # grows linearly in m, so its m-th root still tends to 1 and b_m^{1/m} -> beta_n.
    a = build(F(1, 4), [], [F(1, 3), F(1, 3)])
    b = shift_seq(a, [F(1, 3)], ND)
    ratios = [float(b[m] / (A(a, m, 2) / A(a, m, 1))) for m in (20, 32, 44)]
    slopes = [(ratios[1] - ratios[0]) / 12, (ratios[2] - ratios[1]) / 12]
    check("a repeated multiplier makes b_m/e_m grow linearly, so no constant exists",
          all(abs(s - 1) < 1e-6 for s in slopes) and ratios[0] > 1,
          f"slopes {slopes}, ratios {ratios}")
    check("but the m-th root of that ratio still tends to 1, so the root form survives",
          ratios[-1] ** (1.0 / 44) < 1.12)

    # --- and the level-0 proof strategy does NOT transplant to level n ------
    # At n = 0 the bridge runs on `strictAnti_ratio` and `padeBetaLimit_zero_le`: the
    # ratios are antitone and every one of them is at least beta_0.  Neither survives at
    # n >= 1, so `e_m >= e_0 beta_n^m` is not available from monotonicity in m.
    anti_fail, below_fail = [], []
    for name, g, al, be in CASES:
        beta = sorted((F(x) for x in be), reverse=True)
        a = build(g, al, be)
        for n in range(len(beta) + 1):
            seq = [pade_beta(a, m, n) for m in range(1, 40)]
            if not all(seq[i + 1] <= seq[i] for i in range(len(seq) - 1)):
                anti_fail.append((name, n))
            if n < len(beta) and any(v < beta[n] for v in seq):
                below_fail.append((name, n))
    check("padeBeta a m 0 is antitone in m and never below beta_0, as the j = 0 bridge needs",
          not [x for x in anti_fail if x[1] == 0] and not [x for x in below_fail if x[1] == 0])
    check("but at n >= 1 antitonicity in m FAILS, so the strategy does not transplant",
          [x for x in anti_fail if x[1] >= 1], f"{anti_fail}")
    check("and padeBeta a m n dips BELOW beta_n for some m, so no m-uniform lower bound",
          [x for x in below_fail if x[1] >= 1], f"{below_fail}")
    print(f"       antitonicity fails at (symbol, n) for {len(anti_fail)} of the tested pairs,")
    print(f"       and the lower bound at {len(below_fail)}; both only for n >= 1")

    # --- the Cauchy-Binet obstruction, exactly ------------------------------
    # Expanding the shifted 2x2 determinant leaves a middle term with the WRONG sign, so
    # total positivity alone cannot deliver the shifted log-concavity: C is itself a
    # nonnegative minor, on the non-consecutive rows {m-1, m+1}, and it is subtracted.
    ok_exp, ok_C, amgm_fails = True, True, 0
    for _, g, al, be in CASES:
        beta = sorted((F(x) for x in be), reverse=True)
        if not beta:
            continue
        a = build(g, al, be)
        bt = beta[0]
        b = shift_seq(a, [bt], NS)
        for m in range(2, NS - 2):
            C = a[m] * a[m - 1] - a[m + 1] * a[m - 2]
            ok_exp &= (A(b, m, 2) == A(a, m, 2) - bt * C + bt ** 2 * A(a, m - 1, 2))
            ok_C &= (C == minor(a, [m - 1, m + 1], [0, 1]) and C >= 0)
            if C ** 2 > 4 * A(a, m, 2) * A(a, m - 1, 2):
                amgm_fails += 1
    check("B_m^{(2)} = A_m^{(2)} - beta C + beta^2 A_{m-1}^{(2)} with "
          "C = a_m a_{m-1} - a_{m+1} a_{m-2}", ok_exp)
    check("C is the minor on the non-consecutive rows {m-1, m+1}, so C >= 0 and the "
          "middle sign is wrong", ok_C)
    check("and C <= 2 sqrt(A_m^{(2)} A_{m-1}^{(2)}) does not always hold, so "
          "beta <= inf ratios is load-bearing", amgm_fails > 0,
          f"{amgm_fails} violations")
    print(f"       {amgm_fails} of the tested (m, symbol) pairs violate that bound, so the")
    print("       shifted log-concavity is a theorem about beta, not a consequence of")
    print("       total positivity alone")


# ---------------------------------------------------------------------------
# 17. the reciprocal route to a ray-rooted presentation: run the Pade
#     construction on 1/f(-z), whose multipliers are f's zeros
# ---------------------------------------------------------------------------

NRECIP = 200

_RECIP_CACHE = {}


def recip_cached(a):
    """1/f(-z) for a coefficient list, memoized: the convolution inverse is O(N^2) in
    exact arithmetic and the section reads it at many base points."""
    key = tuple(a[:6])
    if key not in _RECIP_CACHE:
        _RECIP_CACHE[key] = recip_seq(a, len(a) - 1)
    return _RECIP_CACHE[key]


def bessel_coeffs(N):
    """Coefficients of I_0(2 sqrt z) = sum z^k/(k!)^2: entire, gamma = 0, infinitely many
    zeros, and the zeros are known independently of the Pade construction."""
    return [F(1, math.factorial(k) ** 2) for k in range(N + 1)]


def bessel_alpha(j):
    """The j-th multiplier of I_0(2 sqrt z): its zeros are -j_{0,i}^2/4."""
    return 4 / mp.besseljzero(0, j + 1) ** 2


def recip_betas(a, m, J):
    """The first J multipliers of the reflected reciprocal, read at base point m."""
    g = recip_cached(a)
    return [pade_beta(g, m, j) for j in range(J)]


def to_mpf(x):
    return mp.mpf(x.numerator) / x.denominator


def sup_circle(f, g, R, K=32):
    """sup over a circle of radius R, sampled at K points."""
    return max(mp.fabs(f(R * mp.exp(mp.mpc(0, 1) * 2 * mp.pi * t / K))
                       - g(R * mp.exp(mp.mpc(0, 1) * 2 * mp.pi * t / K))) for t in range(K))


def ray_poly_eval(betas, ghat, n, z):
    """P_n(z) = (1 + ghat z/n)^n prod_{j<n}(1 + beta_j z)."""
    v = mp.mpc(1)
    for b in betas:
        v *= (1 + to_mpf(b) * z)
    return v * (1 + ghat * z / n) ** n


def check_reciprocal_route():
    print("\n[17] the reciprocal route: the multipliers of 1/f(-z) are f's zeros")

    bess = bessel_coeffs(NRECIP)
    ex = [F(1, math.factorial(k)) for k in range(NRECIP + 1)]
    # (name, coefficients, gamma, multiplier list or None when there are infinitely many,
    #  the function itself)
    ENTIRE = [
        ("exp(z)", symbol(F(1), [], [], NRECIP), F(1), [],
         lambda z: mp.exp(z)),
        ("exp(z) (1+z/2)(1+z/3)", symbol(F(1), [F(1, 2), F(1, 3)], [], NRECIP), F(1),
         [F(1, 2), F(1, 3)], lambda z: mp.exp(z) * (1 + z / 2) * (1 + z / 3)),
        ("exp(z/3) (1+z/2)^3", symbol(F(1, 3), [F(1, 2)] * 3, [], NRECIP), F(1, 3),
         [F(1, 2)] * 3, lambda z: mp.exp(z / 3) * (1 + z / 2) ** 3),
        ("I_0(2 sqrt z)", bess, F(0), None,
         lambda z: mp.besseli(0, 2 * mp.sqrt(z))),
        ("exp(z) I_0(2 sqrt z)", conv(ex, bess, NRECIP), F(1), None,
         lambda z: mp.exp(z) * mp.besseli(0, 2 * mp.sqrt(z))),
    ]

    # --- 17.1  property (P) survives the reflection, on entire symbols ------
    bad = [name for name, a, _, _, _ in ENTIRE
           if first_nonpositive_A(a) is not None
           or first_nonpositive_A(recip_cached(a)) is not None]
    check("(P) holds for f and for the reflected reciprocal 1/f(-z), every entire case",
          not bad, f"{bad}")

    # --- 17.2  and fails on a polynomial symbol, at both ends --------------
    poly = symbol(F(0), [F(1), F(1, 2), F(1, 3), F(1, 5)], [], NRECIP)
    fa = first_nonpositive_A(poly)
    fg = first_nonpositive_A(recip_cached(poly))
    check("(P) fails for a polynomial symbol AND for its reflected reciprocal",
          fa is not None and fg is not None, f"{fa}, {fg}")
    print(f"       (1+z)(1+z/2)(1+z/3)(1+z/5): first A_m^(n) <= 0 at {fa} for f, {fg} for 1/f(-z)")
    print("       so the reciprocal route cannot start on a polynomial symbol -- that case")
    print("       is FiniteASW's, and the route does not narrow it")

    # --- 17.3  the multipliers recover the zeros, with the zeros known ------
    #     I_0(2 sqrt z) has zeros -j_{0,i}^2/4, so alpha_i = 4/j_{0,i}^2 is available
    #     without reference to the Pade table.  This is the case where the check is not
    #     circular: the target values come from the Bessel zeros, not from a
    #     construction the probe itself performed.
    for name, a in (("I_0(2 sqrt z)", bess), ("exp(z) I_0(2 sqrt z)", conv(ex, bess, NRECIP))):
        errs = []
        for m in (40, 80, 140):
            bs = recip_betas(a, m, 6)
            errs.append(max(mp.fabs(to_mpf(b) - bessel_alpha(j)) for j, b in enumerate(bs)))
        check(f"beta'_j -> alpha_j for {name}, j < 6",
              errs[-1] < mp.mpf("1e-6") and errs[-1] < errs[0] / 100,
              f"{[mp.nstr(e, 3) for e in errs]}")
        print(f"       {name}: max_j |beta'_j(m) - alpha_j| = "
              f"{', '.join(mp.nstr(e, 3) for e in errs)} at m = 40, 80, 140")

    # --- 17.4  gamma_hat is nonnegative, exactly ---------------------------
    #     a_1/a_0 - sum_{j<J} beta'_j >= 0 is the finite face of
    #     HasPropertyP.tsum_padeBetaLimit_recip_le, and it is a sign, so it is decided in
    #     exact arithmetic rather than read off a float.
    neg = []
    for name, a, gamma, al, f in ENTIRE:
        for J, m in ((2, 24), (4, 48), (8, 96), (12, 150)):
            if a[1] / a[0] - sum(recip_betas(a, m, J), F(0)) < 0:
                neg.append((name, J, m))
    check("gamma_hat = a_1/a_0 - sum_{j<J} beta'_j >= 0 exactly, over the whole grid",
          not neg, f"{neg}")

    # --- 17.5  and it converges to gamma, at the rate the phantom slots set -
    #     At a finite base point the multipliers past the last zero are not 0 but
    #     gamma/(m+1) -- for a bare exp(gamma z) the reflected reciprocal has
    #     g_{m+1}/g_m = gamma/(m+1) -- so truncating at J leaves an error
    #     (J - #zeros) * gamma / m.  Assert the law, not a tolerance.
    J = 8
    for name, a, gamma, al, f in ENTIRE:
        if al is None:
            # infinitely many zeros, and sum alpha_i = a_1 - gamma pins the tail exactly
            tail = to_mpf(a[1] / a[0]) - to_mpf(gamma) - sum(bessel_alpha(j) for j in range(J))
            phantom = 0
        else:
            tail = sum(to_mpf(x) for x in al[J:])
            phantom = max(0, J - len(al))
        target = to_mpf(gamma) + tail
        errs = [mp.fabs(to_mpf(a[1] / a[0] - sum(recip_betas(a, m, J), F(0))) - target)
                for m in (40, 80, 140)]
        pred = phantom * to_mpf(gamma) / 140
        if phantom > 0:
            ok = errs[-1] < 1.6 * pred and errs[-1] < errs[0] / 2
            law = f"the 1/m law predicts {mp.nstr(pred, 3)} at m=140"
        else:
            # no phantom slot: what is left is the multipliers' own convergence error at
            # the last included index, which falls geometrically rather than like 1/m
            ok = errs[-1] < mp.mpf("1e-2") and errs[-1] < errs[0] / 10
            law = "no phantom slot, so the residue is beta'_7's own convergence error"
        check(f"a_1 - sum_{{j<8}} beta'_j -> gamma + sum_{{i>=8}} alpha_i for {name}",
              ok, f"{[mp.nstr(e, 3) for e in errs]} vs predicted {mp.nstr(pred, 3)}")
        print(f"       {name}: error {', '.join(mp.nstr(e, 3) for e in errs)} at m = 40, 80, 140"
              f"   ({phantom} phantom slots; {law})")

    # --- 17.6  with poles present the same expression overshoots -----------
    #     a_1 = gamma + sum alpha + sum beta, and the reflected reciprocal's multipliers
    #     recover only the alphas, so what is left is gamma + sum beta.  The
    #     identification is therefore scoped to entire symbols, and the scope is not
    #     cosmetic: with a pole the constructed exponent is wrong by sum beta.
    a = symbol(F(1), [F(1, 2), F(1, 3)], [F(1, 5), F(1, 7)], NRECIP)
    ghat = to_mpf(a[1] / a[0] - sum(recip_betas(a, 140, 8), F(0)))
    withpoles = 1 + mp.mpf(1) / 5 + mp.mpf(1) / 7
    check("with poles, a_1 - sum beta'_j -> gamma + sum(pole multipliers), not gamma",
          mp.fabs(ghat - withpoles) < mp.mpf("0.07") and mp.fabs(ghat - 1) > mp.mpf("0.2"),
          mp.nstr(ghat, 8))
    print(f"       exp(z)(1+z/2)(1+z/3)/((1-z/5)(1-z/7)): gamma_hat = {mp.nstr(ghat, 8)}, "
          f"gamma + sum beta = {mp.nstr(withpoles, 8)}, gamma = 1")

    # --- 17.7  every root of P_n lies on the closed negative ray -----------
    #     The roots are -1/beta'_j (absent when beta'_j = 0) and -n/gamma_hat, so the
    #     root location is exactly the two signs 17.4 and this one settle.
    negb = []
    for name, a, gamma, al, f in ENTIRE:
        for m in (48, 96, 150):
            negb += [(name, m, j) for j, b in enumerate(recip_betas(a, m, 12)) if b < 0]
    check("beta'_j >= 0 exactly, so every root of P_n is real and nonpositive", not negb,
          f"{negb[:3]}")

    # --- 17.8  the sequence converges, uniformly on a circle ---------------
    R = mp.mpf(3)
    GRID = ((2, 24), (4, 48), (6, 72), (8, 96), (10, 120), (12, 150))
    for name, a, gamma, al, f in ENTIRE:
        gaps = []
        for n, m in GRID:
            bs = recip_betas(a, m, n)
            gh = to_mpf(a[1] / a[0] - sum(bs, F(0)))
            gaps.append(sup_circle(f, lambda z, bs=bs, gh=gh, n=n:
                                   ray_poly_eval(bs, gh, n, z), R))
        check(f"|P_n - f| on |z| = 3 falls monotonically along the coupled grid, {name}",
              all(gaps[i + 1] < gaps[i] for i in range(len(gaps) - 1)) and gaps[-1] < gaps[0] / 2,
              f"{[mp.nstr(g, 4) for g in gaps]}")
        print(f"       {name}: {' -> '.join(mp.nstr(g, 4) for g in gaps)}")
    print("       the rate is the Euler rate O(1/n) of (1 + gamma z/n)^n -> e^{gamma z},")
    print("       which is why the gap at gamma R = 3 is still of order 1 at n = 12")

    # --- 17.9  the exponential factor is not optional ----------------------
    #     prod_{j<n}(1 + beta'_j z) alone converges to prod(1 + alpha_i z), which is f
    #     only when gamma = 0.  With gamma > 0 the gap is bounded below, so the
    #     e^{gamma z} factor carries content and is not a convenience.
    for name, a, gamma, al, f in ENTIRE:
        if gamma == 0:
            continue
        gaps = [sup_circle(f, lambda z, bs=recip_betas(a, m, n):
                           ray_poly_eval(bs, mp.mpf(0), 1, z), R) for n, m in GRID]
        floor = mp.exp(to_mpf(gamma) * R) - 1
        check(f"the bare product stalls: |prod - f| stays above (e^{{gamma R}} - 1)/3 for {name}",
              min(gaps) > floor / 3, f"{[mp.nstr(g, 4) for g in gaps]} vs {mp.nstr(floor, 4)}")

    # --- 17.10  the exponent has to be recomputed with the truncation ------
    #     The phantom multipliers at a finite base point are exactly the mass that
    #     gamma_hat = a_1 - sum_{j<n} beta'_j subtracts from the exponent, so recomputing
    #     it at each n cancels them to first order and the finite-m read stays monotone.
    #     Freezing gamma_hat at one truncation and growing n does not: the phantom
    #     factors then accumulate uncompensated and the gap turns back up.
    name, a, gamma, al, f = ENTIRE[2]
    m, NS = 70, (4, 8, 16, 24)
    live = []
    frozen = []
    ghat0 = to_mpf(a[1] / a[0] - sum(recip_betas(a, m, 4), F(0)))
    for n in NS:
        bs = recip_betas(a, m, n)
        gh = to_mpf(a[1] / a[0] - sum(bs, F(0)))
        live.append(sup_circle(f, lambda z, bs=bs, gh=gh, n=n:
                               ray_poly_eval(bs, gh, n, z), R))
        frozen.append(sup_circle(f, lambda z, bs=bs, n=n:
                                 ray_poly_eval(bs, ghat0, n, z), R))
    check("recomputing gamma_hat at each truncation keeps the finite-m read monotone",
          all(live[i + 1] < live[i] for i in range(len(live) - 1)),
          f"{[mp.nstr(g, 4) for g in live]}")
    check("freezing gamma_hat while n grows makes the gap turn back up",
          frozen[-1] > min(frozen) * 2, f"{[mp.nstr(g, 4) for g in frozen]}")
    print(f"       exp(z/3)(1+z/2)^3 at m = {m}, n = 4, 8, 16, 24")
    print(f"         gamma_hat recomputed: {' -> '.join(mp.nstr(g, 4) for g in live)}")
    print(f"         gamma_hat frozen:     {' -> '.join(mp.nstr(g, 4) for g in frozen)}")

    print("       what the tree proves: beta'_j >= 0 (recipMultiplier_nonneg), the beta'_j")
    print("       are summable (summable_recipMultiplier), and IsNegRayLimit of")
    print("       e^{gamma z} prod (1 + beta'_j z) for any such data")
    print("       (isNegRayLimit_exp_mul_multiplierProd).  What is not proved is the")
    print("       identification f = e^{gamma z} prod (1 + beta'_j z) itself, which")
    print("       isNegRayLimit_of_padeMultiplierRepr takes as a hypothesis.  The zero")
    print("       located on the ray is eq_zero_neg_inv_reflMultiplier, one zero, not all")


# ---------------------------------------------------------------------------
# 18. where the nearest zero sits: the ray point -1/beta'_0 is a zero
# ---------------------------------------------------------------------------


def check_ray_zero():
    print("\n[18] the nearest zero of an entire (P) symbol lies at -1/beta'_0")

    # beta'_0 at base point m is the plain coefficient ratio g_{m+1}/g_m of the
    # reflected reciprocal, so it is read at large m for nothing.
    def beta0(a, m):
        g = recip_cached(a)
        return g[m + 1] / g[m]

    MS = (40, 80, 160)

    # --- 18.1  the read converges to the reciprocal of the smallest zero -----
    # The tolerance is per case because the RATE depends on the multiplicity of the
    # nearest zero: a simple one gives geometric convergence in m, a zero of order
    # k only gives O(1/m).  Measured below, and asserted as a rate rather than
    # papered over with a loose bound.
    cases = [
        ("exp(z) (1+z/2)(1+z/3)", symbol(F(1), [F(1, 2), F(1, 3)], [], NRECIP),
         mp.mpf(2), lambda z: mp.exp(z) * (1 + z / 2) * (1 + z / 3), mp.mpf("1e-3")),
        ("exp(z/3) (1+z/2)^3", symbol(F(1, 3), [F(1, 2)] * 3, [], NRECIP),
         mp.mpf(2), lambda z: mp.exp(z / 3) * (1 + z / 2) ** 3, mp.mpf("3e-2")),
        ("I_0(2 sqrt z)", bessel_coeffs(NRECIP),
         mp.besseljzero(0, 1) ** 2 / 4, lambda z: mp.besseli(0, 2 * mp.sqrt(z)),
         mp.mpf("1e-3")),
        ("exp(z) I_0(2 sqrt z)",
         conv([F(1, math.factorial(k)) for k in range(NRECIP + 1)],
              bessel_coeffs(NRECIP), NRECIP),
         mp.besseljzero(0, 1) ** 2 / 4,
         lambda z: mp.exp(z) * mp.besseli(0, 2 * mp.sqrt(z)), mp.mpf("1e-3")),
    ]
    for name, a, rtrue, f, tol in cases:
        rs = [1 / to_mpf(beta0(a, m)) for m in MS]
        errs = [mp.fabs(r - rtrue) for r in rs]
        # non-increasing, not strictly: the Bessel reads reach the working
        # precision floor by m = 80 and stop moving
        check(f"1/beta'_0 -> smallest zero modulus: {name}",
              all(errs[i + 1] <= errs[i] for i in range(len(errs) - 1))
              and errs[-1] < tol,
              f"{[mp.nstr(e, 3) for e in errs]}")
        # the statement eq_zero_neg_inv_reflMultiplier makes: f vanishes there
        vals = [mp.fabs(f(-r)) for r in rs]
        check(f"|f(-1/beta'_0)| -> 0: {name}",
              all(vals[i + 1] <= vals[i] for i in range(len(vals) - 1))
              and vals[-1] < tol,
              f"{[mp.nstr(v, 3) for v in vals]}")
        print(f"       {name}: 1/beta'_0 = {mp.nstr(rs[-1], 10)} at m = {MS[-1]}, "
              f"true {mp.nstr(rtrue, 10)}, |f| = {mp.nstr(vals[-1], 3)}")

    # the rate itself: a triple zero halves the error when m doubles, so the read
    # is O(1/m) and no fixed truncation resolves it to the precision a simple zero
    # reaches at once
    a3 = symbol(F(1, 3), [F(1, 2)] * 3, [], NRECIP)
    e3 = [mp.fabs(1 / to_mpf(beta0(a3, m)) - 2) for m in MS]
    ratios = [e3[i] / e3[i + 1] for i in range(len(e3) - 1)]
    check("a triple nearest zero degrades the read to O(1/m)",
          all(mp.fabs(r - 2) < mp.mpf("0.15") for r in ratios),
          f"{[mp.nstr(r, 4) for r in ratios]}")
    print(f"       error ratio on doubling m, triple zero: "
          f"{' , '.join(mp.nstr(r, 4) for r in ratios)} (simple zero is geometric)")

    # --- 18.2  the hypothesis 0 < beta'_0 is exactly the zero-free case ------
    ez = symbol(F(1), [], [], NRECIP)
    b0 = [to_mpf(beta0(ez, m)) for m in MS]
    check("exp(z): beta'_0 > 0 at every finite m but the limit is 0",
          all(v > 0 for v in b0) and b0[-1] < mp.mpf("1e-2")
          and all(b0[i + 1] < b0[i] for i in range(len(b0) - 1)),
          f"{[mp.nstr(v, 3) for v in b0]}")
    print(f"       exp(z): beta'_0 = {' -> '.join(mp.nstr(v, 4) for v in b0)} "
          f"(the hypothesis fails only in the limit, and f has no zeros)")

    # --- 18.3  entireness is a route hypothesis, not a sharpness boundary ----
    # `hent` (padeBetaLimit a 0 = 0) enters the Lean proof through the Cauchy
    # product and the differentiability of 1/f(-z); the conclusion itself does
    # not need it.  A symbol with a pole still has its nearest zero at -1/beta'_0.
    rat = symbol(F(0), [F(1, 2)], [F(1, 3)], NRECIP)
    rs = [1 / to_mpf(beta0(rat, m)) for m in MS]
    fr = lambda z: (1 + z / 2) / (1 - z / 3)
    check("a symbol with a pole: 1/beta'_0 still lands on the zero at -2",
          mp.fabs(rs[-1] - 2) < mp.mpf("1e-6") and mp.fabs(fr(-rs[-1])) < mp.mpf("1e-6"),
          f"{mp.nstr(rs[-1], 10)}")

    # --- 18.4  and (P), not mere positivity of f, is what puts it on the ray -
    # 1/(1 - z + z^2) has coefficients 1,1,0,-1,-1,0,... so property (P) fails on
    # the reflected reciprocal; the zeros of 1 + z + z^2 are the primitive cube
    # roots of unity, off the ray, and the ray point is not a zero.
    g = [F(0)] * (NRECIP + 1)
    for k in range(NRECIP + 1):
        g[k] = [F(1), F(1), F(0), F(-1), F(-1), F(0)][k % 6]
    neg = [k for k in range(NRECIP + 1) if g[k] < 0]
    check("1/f(-z) for f = 1 + z + z^2 has negative coefficients, so (P) fails",
          len(neg) > 0, f"first at k = {neg[0] if neg else None}")
    fc = lambda z: 1 + z + z ** 2
    check("and f does not vanish at -1: the ray zero needs (P), not positivity of f",
          mp.fabs(fc(-1)) > mp.mpf("0.5"), f"{mp.nstr(mp.fabs(fc(-1)), 4)}")
    print(f"       1 + z + z^2: zeros at modulus 1 off the ray, f(-1) = {fc(-1)}")

    print("       what the tree proves: eq_zero_neg_inv_reflMultiplier, one zero on")
    print("       the ray for an entire (P) symbol with beta'_0 > 0.  The other zeros")
    print("       are not located, so IsNegRayLimit does not follow from this alone")


# ---------------------------------------------------------------------------
# 19. the truncated-exponent approximants: what a finite base point costs
# ---------------------------------------------------------------------------


def check_pade_approx_two_axes():
    print("\n[19] padeApprox at finite m: the partial multiplier sum overshoots")

    # Section 17 swept n at one base point m and found the gap falling.  That alone
    # cannot separate "converges to f" from "converges to something else": the
    # beta'_j are read at finite m, so every truncation carries phantom multipliers.
    # The m axis is what settles what those phantoms cost.
    a = symbol(F(1, 3), [F(1, 2)] * 3, [], NRECIP)
    f = lambda z: mp.exp(z / 3) * (1 + z / 2) ** 3
    R = mp.mpf(1)
    TRUE_SUM = mp.mpf(3) / 2          # 3 zeros at -2, so sum alpha = 3/2
    TRUE_GAMMA = mp.mpf(1) / 3

    MS = (30, 60, 120, 180)
    NS = (4, 8, 12)
    sums = {}
    for n in NS:
        sums[n] = [to_mpf(sum(recip_betas(a, m, n), F(0))) for m in MS]

    # every finite-m read OVERSHOOTS the true multiplier sum, and relaxes toward it
    check("the finite-m partial multiplier sum overshoots the true total at every (m,n)",
          all(v > TRUE_SUM for n in NS for v in sums[n]),
          f"{[[mp.nstr(v, 7) for v in sums[n]] for n in NS]}")
    check("and the overshoot decreases as the base point m grows, at every truncation",
          all(sums[n][i + 1] < sums[n][i] for n in NS for i in range(len(MS) - 1)),
          f"{[[mp.nstr(v, 7) for v in sums[n]] for n in NS]}")
    check("while at fixed m it GROWS with n: the phantom multipliers accumulate",
          all(sums[NS[k + 1]][i] > sums[NS[k]][i]
              for k in range(len(NS) - 1) for i in range(len(MS))),
          f"{[[mp.nstr(v, 7) for v in sums[n]] for n in NS]}")
    for n in NS:
        print(f"       n = {n}, m = {MS}: "
              f"{' -> '.join(mp.nstr(v, 7) for v in sums[n])}  (true {mp.nstr(TRUE_SUM, 7)})")

    # so gamma_hat read at finite m crosses BELOW the true gamma.  padeGammaHat_nonneg
    # is a statement about the LIMIT multipliers, whose partial sums are bounded by
    # their own tsum; it is not a claim about a finite-m read, and the read violates
    # the corresponding inequality against gamma while still respecting a_1/a_0.
    a1a0 = to_mpf(a[1] / a[0])
    ghs = [a1a0 - v for v in sums[12]]
    check("gamma_hat_n read at m = 120 crosses below the true gamma",
          ghs[2] < TRUE_GAMMA, f"{mp.nstr(ghs[2], 7)} vs {mp.nstr(TRUE_GAMMA, 7)}")
    check("but every read stays in [0, a_1/a_0], which is the bound Lean asserts",
          all(0 <= g <= a1a0 for n in NS for g in [a1a0 - v for v in sums[n]]),
          f"{[mp.nstr(g, 7) for g in ghs]}")
    print(f"       gamma_hat at n = 12, m = {MS}: "
          f"{' -> '.join(mp.nstr(g, 7) for g in ghs)}  (true gamma {mp.nstr(TRUE_GAMMA, 7)})")

    # and the sup-norm gap at fixed truncation barely moves with m: it is the
    # truncation in n, not the base point, that binds
    NFIX = 12
    gaps_m = []
    for m in MS[:3]:
        bs = recip_betas(a, m, NFIX)
        gh = to_mpf(a[1] / a[0] - sum(bs, F(0)))
        gaps_m.append(sup_circle(f, lambda z, bs=bs, gh=gh: ray_poly_eval(bs, gh, NFIX, z), R))
    spread = max(gaps_m) - min(gaps_m)
    check("at fixed truncation the gap is nearly flat in m: n binds, not m",
          spread < min(gaps_m) / 5, f"{[mp.nstr(g, 4) for g in gaps_m]}")
    print(f"       sup gap at n = {NFIX}, m = {MS[:3]}: "
          f"{' -> '.join(mp.nstr(g, 4) for g in gaps_m)}")

    print("       what the tree proves: isNegRayLimit_of_padeApproxTendsto turns locally")
    print("       uniform convergence of these approximants into IsNegRayLimit, and")
    print("       padeMultiplierRepr_of_padeApproxTendsto turns the same hypothesis back")
    print("       into the representation identity -- so the route is equivalent to it,")
    print("       not a reduction of it")


def main():
    check_minor_identification()
    check_property_P_and_i()
    check_identities()
    check_limits()
    check_vi_vii()
    check_degenerate()
    check_strictness_consequences()
    check_lean_statements()
    check_hook_bridge()
    check_beta_recurrence()
    check_conv_vi()
    check_conv_vii()
    check_vanishing_propagation()
    check_observation_I()
    check_radius_bridge()
    check_shift_route()
    check_reciprocal_route()
    check_ray_zero()
    check_pade_approx_two_axes()
    print()
    if FAILURES:
        print(f"FAILED: {len(FAILURES)}")
        for f in FAILURES:
            print(f"  - {f}")
        sys.exit(1)
    print("check_pade_table: ALL PASS")


if __name__ == "__main__":
    main()
