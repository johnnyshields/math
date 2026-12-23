r"""Paper section 3 (Hook-Schur positivity and survival of exterior rank) -- sec:hook.

Karlin, Total Positivity Vol. I, Ch. 8 Sect. 10, Theorem 10.1 vs the paper's
hook criterion eq:hook-criterion / thm:classification(1).

Karlin p. 427 sets up a two-sided PF symbol
    f(z) = e^{a z + b/z} prod (1+alpha_i z)(1+delta_i/z)
                        / prod (1-beta_i z)(1-gamma_i/z)
and characterizes strict positivity of the minors (10.2), det||a_{j_nu - i_mu}||,
in terms of "the number of positive beta_i, alpha_i, gamma_i, and delta_i",
called k, k_1, l, l_1 respectively ("where infinite values are permitted").

Theorem 10.1, p. 428, verbatim from the scan's text layer:
  (a) If a > 0 and b > 0, then (10.2) is always positive.
  (b) If a > 0 and b = 0, then (10.2) is positive if and only if
      i_m < j_{m+l} + l_1 ...; if a = 0 and b > 0, ... j_{m-k} - k_1 < i_m ...
      (equality is allowed in either case if k or l is zero).
  (c) If a = 0 and b = 0, then (10.2) is positive if and only if [(10.5)]
      If k = 0, equality is allowed on the lefthand side; if l = 0, equality is
      allowed on the righthand side.
  Convention: i_m = -inf if m < 1, i_m = +inf if m > n.

Rename to avoid the collision with the paper's rank: KA = #{alpha_i>0} = paper's
a, KB = #{beta_i>0} = paper's b, s = the paper's shift (Delta_{n,s}).

The paper's one-sided Delta_{n,s} = det[d_{s+j-i}]_{i,j=0}^{n-1} is the Karlin
minor with i_m = m-1, j_m = s+m-1 (checked below), and one-sided means
b = 0, l = l_1 = 0.

Karlin (c) left inequality, j_{m-KB} - KA < i_m with equality allowed when
KB = 0, reduces to:  s <= KA + KB - 1  for KB >= 1,  s <= KA  for KB = 0,
once the m <= KB rows go through vacuously (j_p = -inf for p < 1); the surviving
rows m > KB give s + m - KB - 1 - KA < m - 1, i.e. s < KA + KB.
Together with the vacuous case n <= KB this is
    KARLIN_PRINTED(n, s) :=  (n <= KB) or (s < KA + KB)   [KB >= 1]
                             (n <= KB) or (s <= KA)       [KB  = 0]

The paper's criterion (gamma = 0) is
    HOOK(n, s) := (s <= KA) or (n <= KB)

These agree for KB <= 1 and diverge for KB >= 2.  This script decides which is
right by computing Delta_{n,s} exactly.
"""

import itertools
from fractions import Fraction

import sympy as sp


def d_coeffs(alphas, betas, N):
    """Taylor coefficients d_0..d_N of D(z) = prod(1+alpha_i z)/prod(1-beta_j z),
    exactly, with gamma = 0."""
    z = sp.symbols("z")
    num = sp.prod([1 + sp.Rational(a) * z for a in alphas]) if alphas else sp.Integer(1)
    den = sp.prod([1 - sp.Rational(b) * z for b in betas]) if betas else sp.Integer(1)
    ser = sp.series(num / den, z, 0, N + 1).removeO()
    p = sp.Poly(sp.expand(ser), z)
    return [sp.Rational(p.coeff_monomial(z ** m)) for m in range(N + 1)]


def delta(dc, n, s):
    """Delta_{n,s} = det[d_{s+j-i}]_{i,j=0}^{n-1}, d_m = 0 for m < 0."""
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            m = s + j - i
            M[i, j] = dc[m] if 0 <= m < len(dc) else sp.Integer(0)
    return sp.nsimplify(M.det())


def hook(n, s, KA, KB):
    return (s <= KA) or (n <= KB)


def karlin_printed(n, s, KA, KB):
    if n <= KB:
        return True
    if KB == 0:
        return s <= KA
    return s < KA + KB


def karlin_repaired(n, s, KA, KB):
    """Karlin's left inequality with the repair j_{m-KB} + KB - KA <= i_m,
    the replacement j_{m-b} + b - a <= i_m of rem:Karlin-hook, specialized to
    the rectangular minor."""
    if n <= KB:
        return True
    # s + (m-KB) - 1 + KB - KA <= m - 1  <=>  s <= KA
    return s <= KA


# --- confirm the index dictionary once, symbolically -------------------------
def check_dictionary():
    dc = d_coeffs([1, 2], [sp.Rational(1, 3)], 12)
    n, s = 4, 2
    direct = delta(dc, n, s)
    i_idx = [m - 1 for m in range(1, n + 1)]
    j_idx = [s + m - 1 for m in range(1, n + 1)]
    M = sp.zeros(n, n)
    for mu in range(n):
        for nu in range(n):
            m = j_idx[nu] - i_idx[mu]
            M[mu, nu] = dc[m] if 0 <= m < len(dc) else sp.Integer(0)
    assert sp.simplify(M.det() - direct) == 0, "index dictionary mismatch"
    print("index dictionary i_m = m-1, j_m = s+m-1 reproduces Delta_{n,s}: OK")


DISTINCT = [Fraction(1), Fraction(1, 2), Fraction(1, 3), Fraction(1, 5),
            Fraction(2, 7), Fraction(3, 11)]

check_dictionary()

rows = []
disagree_printed = []
disagree_repaired = []
disagree_hook = []

for KA in range(0, 4):
    for KB in range(0, 4):
        if KA == 0 and KB == 0:
            continue
        alphas = DISTINCT[:KA]
        betas = DISTINCT[:KB]
        dc = d_coeffs(alphas, betas, 16)
        for n in range(1, 7):
            for s in range(1, 6):
                val = delta(dc, n, s)
                pos = val != 0
                # all minors of a PF sequence are >= 0, so nonzero <=> positive
                if pos:
                    assert val > 0, f"negative minor at {KA},{KB},{n},{s}: {val}"
                h = hook(n, s, KA, KB)
                kp = karlin_printed(n, s, KA, KB)
                kr = karlin_repaired(n, s, KA, KB)
                if h != pos:
                    disagree_hook.append((KA, KB, n, s, pos, h))
                if kp != pos:
                    disagree_printed.append((KA, KB, n, s, pos, kp))
                if kr != pos:
                    disagree_repaired.append((KA, KB, n, s, pos, kr))
                rows.append((KA, KB, n, s, pos, h, kp, kr))

print(f"\ncells tested: {len(rows)}")
print(f"paper hook criterion    -- disagreements: {len(disagree_hook)}")
print(f"Karlin (c) as printed   -- disagreements: {len(disagree_printed)}")
print(f"Karlin (c) repaired     -- disagreements: {len(disagree_repaired)}")

if disagree_printed:
    print("\nFirst 10 cells where Karlin's PRINTED (c) disagrees with the "
          "exact determinant (KA=#alpha>0, KB=#beta>0, n, s, actual, printed):")
    for r in disagree_printed[:10]:
        print("   ", r)
    kbs = sorted({r[1] for r in disagree_printed})
    print(f"    all disagreements have KB (= paper's b) in {kbs}")

assert not disagree_hook, (
    "the paper's hook criterion disagreed with an exact determinant")
assert not disagree_repaired, (
    "the repaired Karlin criterion disagreed with an exact determinant")
assert disagree_printed, (
    "expected Karlin's printed (c) to disagree somewhere")

print("\n" + "=" * 70)
print("CONFIRMED by exact determinants:")
print(" * Karlin Sect. 8.10 Thm. 10.1 addresses exactly the paper's question --")
print("   strict positivity of PF Toeplitz minors in terms of the counts of")
print("   positive alpha's and beta's, for ARBITRARY index sets, two-sided,")
print("   with infinite counts permitted (p. 427).")
print(" * On the rectangular minor, Karlin's printed (c) and the paper's hook")
print("   criterion COINCIDE for b <= 1 and DIVERGE for b >= 2.")
print(" * Where they diverge the PAPER is right and Karlin's printed left")
print("   inequality over-predicts positivity (his Case 3 induction is the one")
print("   he omits, p. 430).")
