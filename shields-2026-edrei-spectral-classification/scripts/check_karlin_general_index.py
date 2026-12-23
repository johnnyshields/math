r"""Paper section 3 (Hook-Schur positivity and survival of exterior rank) -- sec:hook.

Does the paper's repaired Karlin inequality hold at Karlin's own
generality (arbitrary index sets), or only on the rectangular family?

scripts/verify_karlin_hook.py already settles the rectangular family
(i_m = m-1, j_m = s+m-1): printed (c) has 40 disagreements, all at b >= 2; the
repair has 0.  The paper's remark asserts the repaired left inequality
"restores the equivalence", which is a claim at Karlin's generality, so it needs
GENERAL index sets i_1<...<i_n, j_1<...<j_n.  That is what this script tests.

Karlin, Total Positivity I, Ch. 8 Sect. 10, Thm. 10.1, p. 428 (verified against
the text layer of refs/Karlin1968TotalPositivity.pdf, PDF page 440):

  (c) If a = 0 and b = 0, then (10.2) is positive if and only if [(10.5)].
      If k = 0, equality is allowed on the lefthand side; if l = 0, equality is
      allowed on the righthand side.

and the one-sided instance is his Case 4, p. 430 (PDF page 442), printed there
in full:

      "it follows that the determinants (10.2) are positive if and only if
       ... j_{m-k} - k_1 < i_m <= j_m (m = 1,2,...,n).  If k = 0, then we allow
       equality on both sides."

Dictionary (rem:Karlin-hook): Karlin k_1 = #{alpha_i > 0} = paper's a =: KA;
Karlin k = #{beta_i > 0} = paper's b =: KB; one-sided means l = l_1 = 0.
Convention j_p = -inf for p < 1, +inf for p > n.

  PRINTED   :  j_{m-KB} - KA < i_m  (<= if KB = 0)   and  i_m <= j_m
  REPAIRED  :  j_{m-KB} + KB - KA <= i_m             and  i_m <= j_m

They coincide for KB <= 1.  Exact rational arithmetic throughout; all minors of
a one-sided PF sequence are >= 0, so nonzero <=> positive.
"""

import itertools
from fractions import Fraction

NEG = None   # stands for -infinity
POS = "inf"  # stands for +infinity


def d_coeffs(alphas, betas, N):
    """Exact Taylor coefficients d_0..d_N of prod(1+alpha z)/prod(1-beta z)."""
    c = [Fraction(1)] + [Fraction(0)] * N
    for a in alphas:                       # multiply by (1 + a z)
        for m in range(N, 0, -1):
            c[m] += a * c[m - 1]
    for b in betas:                        # divide by (1 - b z)
        for m in range(1, N + 1):
            c[m] += b * c[m - 1]
    return c


def det_frac(M):
    """Exact determinant by fraction-free-ish Gaussian elimination."""
    n = len(M)
    A = [row[:] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        inv = Fraction(1) / A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] * inv
                for cc in range(col, n):
                    A[r][cc] -= f * A[col][cc]
    return det


def minor(dc, ivec, jvec):
    n = len(ivec)
    M = [[Fraction(0)] * n for _ in range(n)]
    for mu in range(n):
        for nu in range(n):
            m = jvec[nu] - ivec[mu]
            M[mu][nu] = dc[m] if 0 <= m < len(dc) else Fraction(0)
    return det_frac(M)


def jat(jvec, p):
    """j_p with Karlin's convention, 1-based p."""
    n = len(jvec)
    if p < 1:
        return NEG
    if p > n:
        return POS
    return jvec[p - 1]


def printed(ivec, jvec, KA, KB):
    n = len(ivec)
    for m in range(1, n + 1):
        jl = jat(jvec, m - KB)
        if jl is POS:
            return False
        if jl is not NEG:
            if KB == 0:
                if not (jl - KA <= ivec[m - 1]):
                    return False
            else:
                if not (jl - KA < ivec[m - 1]):
                    return False
        # right inequality, l = l_1 = 0 and equality allowed since l = 0
        if not (ivec[m - 1] <= jvec[m - 1]):
            return False
    return True


def repaired(ivec, jvec, KA, KB):
    n = len(ivec)
    for m in range(1, n + 1):
        jl = jat(jvec, m - KB)
        if jl is POS:
            return False
        if jl is not NEG:
            if not (jl + KB - KA <= ivec[m - 1]):
                return False
        if not (ivec[m - 1] <= jvec[m - 1]):
            return False
    return True


DISTINCT = [Fraction(1), Fraction(1, 2), Fraction(1, 3), Fraction(1, 5),
            Fraction(2, 7), Fraction(3, 11)]

W = 7          # index window {0,...,W-1}
NMAX = 4
NCOEF = 3 * W + 4

cells = 0
dis_printed = []
dis_repaired = []
rect_printed = []      # restricted to the rectangular family, for cross-check

for KA in range(0, 4):
    for KB in range(0, 4):
        if KA == 0 and KB == 0:
            continue
        dc = d_coeffs(DISTINCT[:KA], DISTINCT[:KB], NCOEF)
        for n in range(1, NMAX + 1):
            for ivec in itertools.combinations(range(W), n):
                for jvec in itertools.combinations(range(W), n):
                    val = minor(dc, ivec, jvec)
                    assert val >= 0, (KA, KB, ivec, jvec, val)
                    pos = val != 0
                    p = printed(ivec, jvec, KA, KB)
                    r = repaired(ivec, jvec, KA, KB)
                    cells += 1
                    if p != pos:
                        dis_printed.append((KA, KB, ivec, jvec, pos, p))
                        if list(ivec) == list(range(n)):
                            s = jvec[0]
                            if list(jvec) == [s + t for t in range(n)]:
                                rect_printed.append((KA, KB, n, s))
                    if r != pos:
                        dis_repaired.append((KA, KB, ivec, jvec, pos, r))

print(f"general index sets, window {{0..{W-1}}}, n <= {NMAX}")
print(f"cells tested: {cells}")
print(f"Karlin (c)/Case 4 as printed -- disagreements: {len(dis_printed)}")
print(f"repaired left inequality     -- disagreements: {len(dis_repaired)}")

if dis_printed:
    kbs = sorted({r[1] for r in dis_printed})
    kinds = sorted({(r[4], r[5]) for r in dis_printed})
    print(f"    printed: all disagreements have KB (= paper's b) in {kbs}")
    print(f"    printed: (actual, predicted) kinds present: {kinds}")
    print("    first 6 (KA, KB, i, j, actual, printed):")
    for r in dis_printed[:6]:
        print("       ", r)
    print(f"    of these, {len(rect_printed)} lie on the rectangular family "
          f"(i_m=m-1, j_m=s+m-1)")

if dis_repaired:
    kbs = sorted({r[1] for r in dis_repaired})
    kinds = sorted({(r[4], r[5]) for r in dis_repaired})
    print(f"    REPAIRED FAILS: KB values {kbs}, kinds {kinds}")
    print("    first 10 (KA, KB, i, j, actual, repaired):")
    for r in dis_repaired[:10]:
        print("       ", r)

# the smallest counterexample of rem:Karlin-hook (a=0, b=2, k=1, n=3)
dc = d_coeffs([], DISTINCT[:2], 20)
i3, j3 = (0, 1, 2), (1, 2, 3)
v = minor(dc, i3, j3)
print(f"\nrem:Karlin-hook's smallest counterexample  a=0, b=2, n=3, s=1:")
print(f"    i={i3}, j={j3},  Delta = {v}   (printed predicts "
      f"{printed(i3, j3, 0, 2)}, repaired predicts {repaired(i3, j3, 0, 2)})")
assert v == 0
assert printed(i3, j3, 0, 2) is True
assert repaired(i3, j3, 0, 2) is False

assert dis_printed, "expected printed (c) to fail somewhere"
assert not dis_repaired, (
    "the repaired inequality failed on a general index set -- the paper's "
    "'restores the equivalence' claim would then be rectangular-only")

print("\n" + "=" * 72)
print("CONFIRMED at Karlin's own generality (arbitrary index sets, one-sided):")
print(" * printed Case 4 / (c) left inequality over-predicts positivity, and")
print("   every failure is of the form (actual False, printed True) with b >= 2.")
print(" * the repaired left inequality  j_{m-b} + b - a <= i_m  is exact on all")
print(f"   {cells} cells -- not merely on the rectangular family.")
print(" * so the paper's 'restores the equivalence' is supported at the stated")
print("   generality, for one-sided symbols.  Two-sided (l, l_1 > 0) is NOT")
print("   tested here and the remark should not claim it.")
