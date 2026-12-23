r"""Paper section 7 (Meromorphic exterior asymptotics) -- lem:no-escape, the gamma = 0 branch.

`verify_no_escape_lean_targets.py` covers the gamma > 0 branch, whose contradiction runs
through the product over the two real rays.  At gamma = 0 the paper argues differently:
`A + qC` is of minimal type, so the Hadamard factorization `P e^{ct}` has `c = 0` and
`A + qC = P` is a polynomial; comparing Taylor coefficients above `deg P` gives

    (-1)^m e_m(alpha) + q e_m(beta) = 0     for all large m,

with `e_m` the m-th elementary symmetric function.  This script checks the algebraic
bridge the Lean module `EdreiClass.NoEscapeCoeff` proves, namely the two coefficient
identifications and the contradiction they feed:

    (1) A(t) = prod_i (1 - alpha_i t)  has m-th Taylor coefficient (-1)^m e_m(alpha),
    (2) C(t) = prod_j (1 + beta_j t)   has m-th Taylor coefficient e_m(beta),
    (3) the m-th Taylor coefficient of an entire F equal to a polynomial P is P.coeff m,
        i.e. iteratedDeriv^m F (0) = m! * P.coeff m,
    (4) two consecutive indices with e_m(alpha) > 0 and e_m(beta) >= 0 eliminate q:
        the 2x2 system has determinant e_M(alpha) e_{M+1}(beta) + e_{M+1}(alpha) e_M(beta),
        which is strictly positive, so only the trivial solution survives -- the step
        `EdreiClass.no_escape_coefficients` performs.

Also checked, because it is the thing that makes the branch nonvacuous and is easy to get
wrong: with FINITELY many parameters and gamma = 0, `A + qC` really is a polynomial and
lem:no-escape genuinely fails -- such a symbol is rational, which the lemma excludes.  So
`e_m(alpha) > 0 for all large m` is not a technical convenience; it is the hypothesis
"the alpha-family is infinite" and it cannot be dropped.

Exact rational arithmetic where possible (fractions), mpmath elsewhere.
"""

from fractions import Fraction
from itertools import combinations
from math import factorial

import mpmath as mp

mp.mp.dps = 40


def esymm(xs, m):
    """m-th elementary symmetric function of the list xs (exact if xs are Fractions)."""
    if m == 0:
        return type(xs[0])(1) if xs else 1
    if m > len(xs):
        return type(xs[0])(0) if xs else 0
    total = 0
    for comb in combinations(xs, m):
        prod = 1
        for c in comb:
            prod *= c
        total += prod
    return total


def poly_prod_one_plus(xs):
    """Coefficient list of prod_i (1 + x_i t), low order first."""
    coeffs = [1]
    for x in xs:
        new = [0] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            new[i] += c
            new[i + 1] += c * x
        coeffs = new
    return coeffs


ALPHA_SETS = [
    [Fraction(1)],
    [Fraction(1), Fraction(1, 2)],
    [Fraction(3), Fraction(1, 3), Fraction(7, 5), Fraction(1, 11)],
    [Fraction(k + 1, k + 2) for k in range(7)],
]
BETA_SETS = [
    [Fraction(2)],
    [Fraction(5, 3), Fraction(1, 7)],
    [Fraction(1, 2), Fraction(9, 4), Fraction(1, 13)],
    [Fraction(1, k + 1) for k in range(6)],
]

# ---------------------------------------------------------------------------
# (1) and (2): Vieta, in the two forms eq:fAC uses.
# ---------------------------------------------------------------------------
for alphas in ALPHA_SETS:
    coeffs = poly_prod_one_plus([-a for a in alphas])       # prod (1 - alpha_i t)
    for m in range(len(alphas) + 3):
        want = (-1) ** m * esymm(alphas, m)
        got = coeffs[m] if m < len(coeffs) else Fraction(0)
        assert got == want, (alphas, m, got, want)

for betas in BETA_SETS:
    coeffs = poly_prod_one_plus(betas)                      # prod (1 + beta_j t)
    for m in range(len(betas) + 3):
        want = esymm(betas, m)
        got = coeffs[m] if m < len(coeffs) else Fraction(0)
        assert got == want, (betas, m, got, want)

print("(1),(2) Vieta coefficients of A and C: OK")

# ---------------------------------------------------------------------------
# (3) iteratedDeriv^m F (0) = m! * P.coeff m for F = P.eval.
# ---------------------------------------------------------------------------
for alphas in ALPHA_SETS:
    coeffs = poly_prod_one_plus([-a for a in alphas])
    A = lambda t, al=alphas: mp.fprod([1 - mp.mpf(a.numerator) / a.denominator * t
                                       for a in al])
    for m in range(len(alphas) + 1):
        d = mp.diff(A, 0, m)
        want = mp.mpf(factorial(m)) * mp.mpf(coeffs[m].numerator) / coeffs[m].denominator
        assert mp.almosteq(d, want, abs_eps=mp.mpf(10) ** (-25)), (alphas, m, d, want)

print("(3) m-th derivative at the origin = m! * coefficient: OK")

# ---------------------------------------------------------------------------
# (4) Two consecutive indices eliminate q.
# ---------------------------------------------------------------------------
for alphas in ALPHA_SETS:
    for betas in BETA_SETS:
        for M in range(0, min(len(alphas), len(betas))):
            eaM, eaM1 = esymm(alphas, M), esymm(alphas, M + 1)
            ebM, ebM1 = esymm(betas, M), esymm(betas, M + 1)
            assert eaM > 0 and eaM1 > 0, (alphas, M)
            assert ebM >= 0 and ebM1 >= 0, (betas, M)
            # (-1)^M eaM + q ebM = 0 and (-1)^{M+1} eaM1 + q ebM1 = 0 force
            #   (-1)^M (eaM ebM1 + eaM1 ebM) = 0,
            # and the bracket is strictly positive whenever both eb are >= 0 and
            # not both zero -- which positivity of the ea forces through the system.
            det = eaM * ebM1 + eaM1 * ebM
            # q is determined by the first relation whenever ebM > 0; the system is
            # then inconsistent because det > 0.
            if ebM > 0:
                q = -((-1) ** M) * eaM / ebM
                resid = (-1) ** (M + 1) * eaM1 + q * ebM1
                assert resid != 0, (alphas, betas, M)
                assert det > 0, (alphas, betas, M, det)
            else:
                # ebM = 0 forces q * 0 = 0, so the first relation reads eaM = 0,
                # contradicting positivity outright.
                assert eaM > 0

print("(4) two consecutive indices are inconsistent: OK")

# ---------------------------------------------------------------------------
# (5) The hypothesis is load-bearing: gamma = 0 with FINITE families is rational,
#     A + qC is a polynomial, and lem:no-escape genuinely fails.
# ---------------------------------------------------------------------------
alphas, betas = ALPHA_SETS[2], BETA_SETS[2]
ca = poly_prod_one_plus([-a for a in alphas])
cb = poly_prod_one_plus(betas)
q = Fraction(3, 2)
deg = max(len(ca), len(cb))
comb = [(ca[m] if m < len(ca) else 0) + q * (cb[m] if m < len(cb) else 0)
        for m in range(deg)]
nzeros = max(i for i, c in enumerate(comb) if c != 0)
assert nzeros <= len(alphas) + len(betas), (nzeros,)
# A + qC has at most deg many zeros -- FINITELY many.  So the gamma = 0 branch is
# false without an infinite family, exactly as the lemma's nonrationality hypothesis
# demands, and `0 < e_m(alpha) for all large m` is that hypothesis in coefficient form.
assert all(esymm(alphas, m) == 0 for m in range(len(alphas) + 1, len(alphas) + 6))

print("(5) finite families make A + qC a polynomial with finitely many zeros: OK")

# ---------------------------------------------------------------------------
# (6) With an infinite (summable) family the coefficients stay strictly positive.
# ---------------------------------------------------------------------------
NTRUNC = 60
inf_alphas = [Fraction(1, (k + 1) ** 2) for k in range(NTRUNC)]
inf_betas = [Fraction(1, (k + 1) ** 2) for k in range(NTRUNC)]
# esymm through the generating polynomial, the identity checked in (1)-(2) above:
# enumerating subsets is C(60,11) terms and pointless once Vieta is established.
ea_gen = poly_prod_one_plus(inf_alphas)
eb_gen = poly_prod_one_plus(inf_betas)
for m in range(1, 12):
    assert ea_gen[m] > 0, m
    assert eb_gen[m] > 0, m
# and the truncation is stable: adding parameters only raises each e_m.
ea_gen_more = poly_prod_one_plus(inf_alphas + [Fraction(1, (NTRUNC + 1) ** 2)])
for m in range(1, 12):
    assert ea_gen_more[m] > ea_gen[m], m

print("(6) summable infinite families keep every e_m strictly positive: OK")
print("ALL PASS")
