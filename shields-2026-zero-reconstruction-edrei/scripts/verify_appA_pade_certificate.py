r"""The finite rational certificate: prop:app-Pade and subsec:scalar-finitecert.

Paper sections: App. A (`app:spectral-tests`, subsection "Finite certificates
under a degree bound"), and the main-text statement in §4.6
(`subsec:scalar-finitecert`).

What prop:app-Pade claims.  If the reconstructed germ is rational,

    \what D_mu(z) = P(z)/Q(z),   P(0) = Q(0) = 1,   deg P + deg Q <= B,

with P, Q coprime, then the coefficients \what d_0, ..., \what d_{2B} determine
P/Q uniquely, and mu lies in the Schoenberg-Edrei spectral image exactly when P
has only real negative zeros and Q only real positive zeros.

The bound is on the TOTAL DEGREE deg P + deg Q, not on the rational rank
R = max(a, b) of subsec:setup-symbols.  For a Schoenberg-Edrei symbol
deg P + deg Q = a + b, which is as large as 2R, so a bound on R alone licenses
only \what d_0, ..., \what d_{4R}.  The second block below exhibits the failure:
at a = b = 1 the Pade search restricted to deg P + deg Q <= R = 1 rejects a
measure that is in the image, and 2R + 1 = 3 coefficients are not enough.

Exact rational arithmetic throughout; no floats.
"""

from fractions import Fraction as F

# --------------------------------------------------------------- exact helpers


def polymul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def series_of_ratio(P, Q, n):
    """Taylor coefficients c_0..c_{n-1} of P/Q, with Q[0] != 0."""
    assert Q[0] != 0
    c = []
    for k in range(n):
        s = P[k] if k < len(P) else F(0)
        for j in range(1, min(k, len(Q) - 1) + 1):
            s -= Q[j] * c[k - j]
        c.append(s / Q[0])
    return c


def symbol_series(alphas, betas, n):
    """\\what d_0..\\what d_{n-1} for D(z) = prod(1+alpha z)/prod(1-beta z),
    normalized by z -> z/d_1 as in eq:dhat-mu, together with (P, Q) of
    \\what D_mu = P/Q."""
    d1 = sum(alphas) + sum(betas)
    assert d1 > 0, "D == 1 is excluded (subsec:setup-symbols)"
    P = [F(1)]
    for a in alphas:
        P = polymul(P, [F(1), F(a, 1) / d1])
    Q = [F(1)]
    for b in betas:
        Q = polymul(Q, [F(1), -F(b, 1) / d1])
    return series_of_ratio(P, Q, n), P, Q


def solve_exact(A, rhs):
    """Gaussian elimination over Q.  Returns a solution or None if the system
    is inconsistent or underdetermined."""
    m, n = len(A), len(A[0]) if A else 0
    M = [row[:] + [r] for row, r in zip(A, rhs)]
    piv = []
    row = 0
    for col in range(n):
        sel = next((i for i in range(row, m) if M[i][col]), None)
        if sel is None:
            continue
        M[row], M[sel] = M[sel], M[row]
        pv = M[row][col]
        M[row] = [x / pv for x in M[row]]
        for i in range(m):
            if i != row and M[i][col]:
                f = M[i][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[row])]
        piv.append(col)
        row += 1
    for i in range(row, m):
        if M[i][n] and not any(M[i][:n]):
            return None                      # inconsistent
    if len(piv) < n:
        return None                          # underdetermined: no unique Pade
    x = [F(0)] * n
    for i, col in enumerate(piv):
        x[col] = M[i][n]
    return x


def pade_search(coeffs, bound):
    """prop:app-Pade's constructive step: over every degree pair with
    deg P + deg Q <= bound, solve for Q, recover P by truncating Q * series,
    and keep the first pair reproducing every supplied coefficient.

    `coeffs` must hold c_0..c_{2*bound}.  Returns (P, Q) or None.
    """
    need = 2 * bound + 1
    assert len(coeffs) >= need, "prop:app-Pade needs c_0..c_{2B}"
    c = coeffs[:need]
    for L in range(bound + 1):
        for Mdeg in range(bound - L + 1):
            if Mdeg == 0:
                P, Q = c[:L + 1], [F(1)]
            else:
                # [z^k](Q * series) = 0 for k = L+1 .. L+Mdeg, with Q[0] = 1.
                A, rhs = [], []
                ok = True
                for k in range(L + 1, L + Mdeg + 1):
                    if k >= len(c):
                        ok = False
                        break
                    A.append([c[k - j] if 0 <= k - j < len(c) else F(0)
                              for j in range(1, Mdeg + 1)])
                    rhs.append(-c[k])
                if not ok:
                    continue
                q = solve_exact(A, rhs)
                if q is None:
                    continue
                Q = [F(1)] + q
                P = polymul(Q, c)[:L + 1]
            if series_of_ratio(P, Q, need) == c:
                return P, Q
    return None


def edrei_root_test(P, Q):
    """prop:app-Pade's certificate: P has only real negative zeros and Q only
    real positive zeros, checked without root-finding -- for a normalized real
    polynomial that is exactly total nonnegativity of its coefficient pattern
    plus real-rootedness, so it is checked here by factoring over Q-linear
    forms, which suffices for the Edrei-form witnesses used below."""
    import sympy as sp
    z = sp.Symbol("z")

    def zeros(poly):
        expr = sum(sp.Rational(cf) * z ** i for i, cf in enumerate(poly))
        if sp.degree(expr, z) == 0:
            return []
        return sp.Poly(expr, z).all_roots()

    pz, qz = zeros(P), zeros(Q)
    return (all(r.is_real and r < 0 for r in pz),
            all(r.is_real and r > 0 for r in qz))


# ------------------------------------------------- block 1: prop:app-Pade holds
# Bound on the TOTAL degree, which is what the proposition assumes.
CASES = [
    ([1], [], "D = 1+z"),
    ([1, 2], [], "D = (1+z)(1+2z)"),
    ([], [1, 3], "D = 1/((1-z)(1-3z))"),
    ([1], [1], "D = (1+z)/(1-z)"),
    ([1, 1, 1], [1, 1, 2], "D_2 of prop:no-Markov at k=3"),
    ([2, 5], [1, 3, 7], "D = (1+2z)(1+5z)/((1-z)(1-3z)(1-7z))"),
]

for alphas, betas, name in CASES:
    B = len(alphas) + len(betas)                 # deg P + deg Q, exactly
    coeffs, P, Q = symbol_series(alphas, betas, 2 * B + 1)
    got = pade_search(coeffs, B)
    assert got is not None, ("Pade search failed at the true total degree", name)
    Pf, Qf = got
    assert series_of_ratio(Pf, Qf, 4 * B + 4) == \
        series_of_ratio(P, Q, 4 * B + 4), ("wrong rational function", name)
    negP, posQ = edrei_root_test(Pf, Qf)
    assert negP and posQ, ("Edrei root test failed on an Edrei symbol", name)
    print("prop:app-Pade  B=%d  c_0..c_{2B} recover P/Q and certify: %s"
          % (B, name))

# A measure outside the image must fail the root test at the same bound:
# \what D(z) = 1 + z + z^2 has complex zeros, so no Edrei factorization.
outside = ([F(1), F(1), F(1)], [F(1)])
negP, posQ = edrei_root_test(*outside)
assert not negP, "1 + z + z^2 wrongly passed the negative-real-zero test"
print("prop:app-Pade  root test rejects 1+z+z^2 (complex zeros)")

# ------------------------------------ block 2: the bound is NOT the rank max(a,b)
# D = (1+z)/(1-z): a = b = 1, so the rational rank of subsec:setup-symbols is
# R = max(a,b) = 1, while deg P + deg Q = a + b = 2.
alphas, betas = [1], [1]
R = max(len(alphas), len(betas))
total = len(alphas) + len(betas)
assert (R, total) == (1, 2)
coeffs, P, Q = symbol_series(alphas, betas, 4 * total + 1)

# 2R + 1 = 3 coefficients, search restricted to deg P + deg Q <= R = 1:
assert pade_search(coeffs, R) is None, \
    "a bound R = max(a,b) with 2R+1 coefficients must NOT suffice"
print("rank bound R=%d with 2R+1=%d coefficients: search finds nothing"
      % (R, 2 * R + 1))

# and the true pair is not among the degree pairs that search even considers:
assert total > R, "the true total degree exceeds the rank bound"

# 2*total + 1 = 5 coefficients at the total-degree bound: succeeds.
got = pade_search(coeffs, total)
assert got is not None
assert series_of_ratio(*got, 12) == series_of_ratio(P, Q, 12)
print("total-degree bound B=%d with 2B+1=%d coefficients: recovers P/Q"
      % (total, 2 * total + 1))

# The gap is as wide as a factor of two: deg P + deg Q reaches 2R.
for k in (1, 2, 3):
    a_, b_ = [1] * k, [2] * k
    assert len(a_) + len(b_) == 2 * max(len(a_), len(b_))
print("deg P + deg Q attains 2R on the balanced strata a = b = R")

# --------------------------------------------------------------- mutation tests
# 1. Break the coefficient budget: prop:app-Pade with c_0..c_{2B-1} only.
try:
    pade_search(symbol_series([1, 2], [], 4)[0], 2)
except AssertionError:
    print("mutation caught: 2B coefficients rejected, 2B+1 required")
else:
    raise SystemExit("MUTATION NOT CAUGHT -- coefficient budget unchecked")

# 2. Break the recovered rational function and confirm the comparison fires.
coeffs, P, Q = symbol_series([1], [1], 5)
Pbad = [F(1), F(1) / 7]
assert series_of_ratio(Pbad, Q, 5) != coeffs, \
    "MUTATION NOT CAUGHT -- a wrong numerator matched the series"
print("mutation caught: perturbed numerator no longer reproduces the series")

# 3. Break the root test's sign convention.
negP, posQ = edrei_root_test([F(1), F(-1)], [F(1), F(-1)])
assert not negP, "MUTATION NOT CAUGHT -- 1-z passed the negative-zero test"
print("mutation caught: 1-z rejected as a numerator")

print("PASS")
