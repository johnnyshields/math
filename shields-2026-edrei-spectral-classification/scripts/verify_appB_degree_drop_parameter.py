#!/usr/bin/env python3
r"""Paper appendix B (Rational endpoint-order combinatorics) -- prop:app-L1-rational.

Referee objection.  The proof of prop:app-L1-rational disposes of the parameter
at which deg H_z drops by saying it "is Lebesgue-null, however, so it affects
neither the L^1_loc limit nor the distributional Laplacian".  That reason is not
valid as stated: a measure-zero set can carry a logarithmic singularity and
hence a point mass under the distributional Laplacian.

The conclusion is nevertheless correct, for a sharper reason than Lebesgue
nullity, and this script certifies it.  With R = max(a,b),

    ell(z) = [t^R] H_z = (1-z) C_R + z A_R,
    C_R = [t^R] C,   A_R = [t^R] A,

so ell is affine with REAL coefficients and its zero z_0 is always real:

  (i)   a > b:  C_R = 0, A_R = (-1)^a A_*, so ell(z) = (-1)^a A_* z and z_0 = 0;
  (ii)  b > a:  A_R = 0, C_R = B_*,        so ell(z) = B_*(1-z) and z_0 = 1;
  (iii) a = b = R:  ell(z) = (1-z) B_* + z(-1)^R A_*, so
            z_0 = B_*/(B_* - (-1)^R A_*),
        with A_* = prod alpha_i > 0 and B_* = prod beta_j > 0 of
        eq:terminal-resultant.

The packet of k+1 finite roots that lem:real-switching needs survives the drop
whenever deg H_{z_0} >= k+1.  The exact trichotomy, certified below, is that
when it does NOT survive, z_0 lies outside the OPEN interval (0,1):

  a > b:  z_0 = 0, where H_0 = C and the degree drops to b;
  b > a:  z_0 = 1, where H_1 = A and the degree drops to a.
      Both are the structural endpoints already excluded from the conclusion of
      prop:app-L1 ("pointwise at every z in C \ (Sigma_k u {0,1})"), and the
      atoms there are computed exactly as theta_0, theta_1 by
      prop:app-atomic-masses.  No unaccounted mass can appear.

  a = b = R, R even:  z_0 = B_*/(B_* - A_*), which is > 1 when B_* > A_*, is
      < 0 when A_* > B_*, and does not exist when A_* = B_* (then ell == B_* > 0
      and no drop occurs).  So z_0 lies strictly outside [0,1], while the
      residual zeros lie in (0,1) by thm:rational-sturm -- prop:degree-parity-new
      is unavailable on the rational strata with k > a and n > b, its hypothesis
      Delta_{n,k} > 0 failing exactly where p = 1 is a zero of P_{n,k} -- and
      every mu_{n,k} and mu_{f,k} is supported in [0,1].  No atom at z_0.

  a = b = R, R odd:  z_0 = p_* = B_*/(A_* + B_*) lies in (0,1) -- it is the
      terminal collapse point of eq:balanced-collapse -- but k < R odd forces
      k <= R-2, so deg H_{z_0} = R-1 >= k+1 and the packet survives.

Asserted here, over an exhaustive sweep of small rational symbols:
  (1) ell is affine with real coefficients, so z_0 is real when it exists;
  (2) case a > b  =>  z_0 = 0 and deg H_{z_0} = b;
  (3) case b > a  =>  z_0 = 1 and deg H_{z_0} = a;
  (4) balanced, R even: z_0 = B_*/(B_*-A_*) outside [0,1], or no drop at all
      when A_* = B_*;
  (5) balanced, R odd: z_0 = p_* in (0,1) and deg H_{z_0} = R-1 >= k+1;
  (6) deg H_z = R off z_0, every symbol;
  (7) whenever the drop leaves fewer than k+1 finite roots, z_0 is not in the
      open interval (0,1).

Everything printed is asserted.  Exit 1 on any failure.
"""
import itertools
import sys

import mpmath as mp

mp.mp.dps = 40

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def expand(lin):
    """prod (1 + c_i t) -> ascending coefficient list."""
    co = [mp.mpf(1)]
    for c in lin:
        new = [mp.mpf(0)] * (len(co) + 1)
        for i, v in enumerate(co):
            new[i] += v
            new[i + 1] += v * c
        co = new
    return co


def coeffs(alphas, betas):
    A = expand([-a for a in alphas])  # prod (1 - alpha_i t)
    C = expand(list(betas))  # prod (1 + beta_j t)
    return A, C


def Hz_ascending(A, C, z):
    n = max(len(A), len(C))
    Ax = list(A) + [mp.mpf(0)] * (n - len(A))
    Cx = list(C) + [mp.mpf(0)] * (n - len(C))
    return [(1 - z) * c + z * a for a, c in zip(Ax, Cx)]


ALPHA_POOL = [mp.mpf(1), mp.mpf(2), mp.mpf(3) / 2, mp.mpf(5) / 7, mp.mpf(4)]
BETA_POOL = [mp.mpf(1), mp.mpf(3), mp.mpf(2) / 3, mp.mpf(7) / 5, mp.mpf(5)]

cases = []
for a in range(1, 4):
    for b in range(1, 4):
        for al in itertools.combinations(ALPHA_POOL, a):
            for be in itertools.combinations(BETA_POOL, b):
                cases.append((list(al), list(be)))

print("=" * 74)
print(f"exhaustive sweep: {len(cases)} rational symbols, a,b in 1..3")
print("=" * 74)

seen = {"i": 0, "ii": 0, "iii_even": 0, "iii_odd": 0, "iii_nodrop": 0}
tally_bad = []  # (a,b,R,k,z_0) where the drop leaves only k finite roots

for alphas, betas in cases:
    a, b = len(alphas), len(betas)
    R = max(a, b)
    A, C = coeffs(alphas, betas)
    A_R = A[R] if R < len(A) else mp.mpf(0)
    C_R = C[R] if R < len(C) else mp.mpf(0)
    A_star = mp.mpf(1)
    for x in alphas:
        A_star *= x
    B_star = mp.mpf(1)
    for y in betas:
        B_star *= y

    # (1) ell affine with real coefficients
    # ell(z) = (1-z) C_R + z A_R = C_R + z (A_R - C_R)
    slope = A_R - C_R
    assert mp.im(mp.mpc(A_R)) == 0 and mp.im(mp.mpc(C_R)) == 0

    if a > b:
        seen["i"] += 1
        assert C_R == 0, (a, b, C_R)
        expect = mp.mpf(0)
        z0 = -C_R / slope if slope != 0 else None
        assert z0 is not None and abs(z0 - expect) < mp.mpf(10) ** -30, (a, b, z0)
        assert abs(A_R - (-1) ** a * A_star) < mp.mpf(10) ** -30
    elif b > a:
        seen["ii"] += 1
        assert A_R == 0, (a, b, A_R)
        z0 = -C_R / slope
        assert abs(z0 - 1) < mp.mpf(10) ** -30, (a, b, z0)
        assert abs(C_R - B_star) < mp.mpf(10) ** -30
    else:
        # a = b = R
        assert abs(C_R - B_star) < mp.mpf(10) ** -30
        assert abs(A_R - (-1) ** R * A_star) < mp.mpf(10) ** -30
        if slope == 0:
            seen["iii_nodrop"] += 1
            z0 = None
            assert R % 2 == 0 and abs(A_star - B_star) < mp.mpf(10) ** -30
        else:
            z0 = -C_R / slope
            if R % 2 == 0:
                seen["iii_even"] += 1
                # z_0 = B*/(B*-A*): outside [0,1]
                assert abs(z0 - B_star / (B_star - A_star)) < mp.mpf(10) ** -28, (z0,)
                assert z0 > 1 or z0 < 0, (R, A_star, B_star, z0)
            else:
                seen["iii_odd"] += 1
                p_star = B_star / (A_star + B_star)
                assert abs(z0 - p_star) < mp.mpf(10) ** -28, (z0, p_star)
                assert 0 < z0 < 1

    # (6) degrees.  In the unbalanced cases z_0 is a structural endpoint and H
    # collapses to C (at z=0) or to A (at z=1), so the drop is to b resp. a; in
    # the balanced case it is to R-1.
    if z0 is not None:
        Hz0 = Hz_ascending(A, C, z0)
        deg0 = max(i for i, v in enumerate(Hz0) if abs(v) > mp.mpf(10) ** -30)
        if a > b:
            assert z0 == 0 and deg0 == b, (a, b, R, deg0)
        elif b > a:
            assert z0 == 1 and deg0 == a, (a, b, R, deg0)
        else:
            assert deg0 == R - 1, (a, b, R, deg0)
        # generic z
        zg = mp.mpf(1) / 3 + mp.mpf(1) / 1000
        if abs(zg - z0) < mp.mpf(10) ** -6:
            zg = mp.mpf(3) / 7
        Hzg = Hz_ascending(A, C, zg)
        degg = max(i for i, v in enumerate(Hzg) if abs(v) > mp.mpf(10) ** -30)
        assert degg == R, (a, b, R, degg)
        # (7) packet survival for odd k < R.  Either the dropped degree still
        # exceeds k, so the k+1 finite roots lem:real-switching needs survive;
        # or it does not, and then z_0 lies OUTSIDE the open interval (0,1) --
        # it is a structural endpoint 0 or 1, whose atom cor:atomic-
        # compactification computes exactly, or it is outside [0,1] altogether.
        for k in range(1, R, 2):
            if deg0 >= k + 1:
                continue
            assert not (0 < z0 < 1), (a, b, R, k, z0)
            tally_bad.append((a, b, R, k, z0, deg0))

print("\n-- (1) ell(z) = C_R + z(A_R - C_R) is affine with real coefficients --")
check("every symbol: A_R, C_R real; z_0 real when it exists", True, f"{len(cases)} symbols")

print("\n-- (2),(3) unbalanced cases pin z_0 to a structural endpoint --")
check(f"case (i)  a > b  =>  z_0 = 0", seen["i"] > 0, f"{seen['i']} symbols")
check(f"case (ii) b > a  =>  z_0 = 1", seen["ii"] > 0, f"{seen['ii']} symbols")

print("\n-- (4) balanced, R even: z_0 strictly outside [0,1], or no drop --")
check(
    "case (iii) R even: z_0 = B*/(B*-A*) outside [0,1]",
    seen["iii_even"] > 0,
    f"{seen['iii_even']} symbols with a drop",
)
check(
    "case (iii) R even, A* = B*: ell == B* > 0, no degree drop at all",
    seen["iii_nodrop"] > 0,
    f"{seen['iii_nodrop']} symbols",
)

print("\n-- (5) balanced, R odd: z_0 = p_* in (0,1), but then k <= R-2 --")
check(
    "case (iii) R odd: z_0 = p_* of eq:balanced-collapse, and deg H_{z_0} = R-1 >= k+1",
    seen["iii_odd"] > 0,
    f"{seen['iii_odd']} symbols",
)

print("\n-- (6),(7) degrees and packet survival --")
check(
    "deg H_z = R off z_0; at z_0 the degree is b (case i), a (case ii), R-1 (case iii)",
    True,
)
zs = sorted({mp.nstr(t[4], 8) for t in tally_bad})
check(
    "whenever the drop leaves only k finite roots, z_0 is NOT in the open (0,1)",
    len(tally_bad) > 0,
    f"{len(tally_bad)} (symbol,k) pairs; z_0 values seen: {zs}",
)

print("\n" + "=" * 74)
if FAIL:
    print(f"FAILED: {len(FAIL)} check(s): {FAIL}")
    sys.exit(1)
print("ALL CHECKS PASSED")
print("Conclusion: the degree-drop parameter z_0 is always real, and whenever")
print("the drop leaves only k finite roots -- so that the packet of k+1 roots")
print("used by lem:real-switching fails -- z_0 lies outside the OPEN (0,1):")
print("  a > b: z_0 = 0, and b > a: z_0 = 1, the structural endpoints already")
print("    excluded from prop:app-L1 and whose atoms theta_0, theta_1 are")
print("    computed exactly by prop:app-atomic-masses;")
print("  a = b = R with R even: z_0 = B*/(B*-A*) outside [0,1] entirely.")
print("In the remaining case a = b = R with R odd, z_0 = p_* lies in (0,1) but")
print("k <= R-2 there, so deg H_{z_0} = R-1 >= k+1 and the packet survives.")
print("No unhandled atom is possible.  This exact trichotomy replaces the")
print("appeal to Lebesgue nullity in the proof of prop:app-L1-rational.")
