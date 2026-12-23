#!/usr/bin/env python3
r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

Two degree counts the paper asserts.

A. prop:root-subset -- the residue-at-infinity step.  The Andreief integrand
   eq:andreief is

       Delta(t)^2 * prod_a t_a^{-n-k} C(t_a) / H_p(t_a),

   and the proof enlarges ONE contour.  The claim added to the paper is that the
   outer circle drops out exactly when n >= k + deg C - deg H_p.  Checked here by
   building the integrand as an explicit rational function of t_1 and reading its
   degree at infinity symbolically, over a grid of (k, n, deg A, deg C).

B. prop:app-L1-rational -- the paper had said that when deg H_z drops to R-1 the
   requirement of k+1 finite zeros still holds because "k+1 <= R-1 suffices".
   With k < R and k odd, k = R-1 is admissible whenever R is even, and then
   k+1 = R > R-1.  Checked here by enumerating the admissible (R, k).
"""

import sys

import sympy as sp

t1 = sp.Symbol("t1")


def integrand_degree_at_infinity(k, n, degA, degC, degH):
    """Degree in t_1 of the eq:andreief integrand, computed symbolically.

    The other k-1 variables are frozen at generic numeric values, so only the
    t_1-dependence remains: Delta(t)^2 contributes prod_{b!=1}(t_b-t_1)^2.
    """
    others = [sp.Rational(3 + 2 * j, 7) for j in range(k - 1)]
    vander_sq = sp.prod([(tb - t1) ** 2 for tb in others]) if others else sp.Integer(1)
    A = sum(sp.Rational(1 + j, 5) * t1 ** j for j in range(degA + 1))
    C = sum(sp.Rational(2 + j, 3) * t1 ** j for j in range(degC + 1))
    # H_p = C(1-p) + p A ; force deg H_p = degH by using an explicit polynomial
    H = sum(sp.Rational(1 + j, 11) * t1 ** j for j in range(degH + 1))
    expr = vander_sq * t1 ** (-n - k) * C / H
    num, den = sp.fraction(sp.cancel(sp.together(expr)))
    deg = sp.degree(sp.Poly(num, t1)) - sp.degree(sp.Poly(den, t1))
    return int(deg), A, C, H


def part_a():
    print("A. prop:root-subset -- residue at infinity")
    print("-" * 72)
    print("   predicted degree d = 2(k-1) - (n+k) + deg C - deg H_p")
    print("   outer circle contributes O(rho^{d+1}) -> drops out iff d+1 < 0")
    print("   i.e. iff n >= k + deg C - deg H_p")
    print()
    print(f"   {'k':>2} {'n':>3} {'degC':>5} {'degH':>5} {'d(sym)':>7} {'d(pred)':>8}"
          f" {'d+1<0':>6} {'n>=k+dC-dH':>11}")
    checked = 0
    for k in (1, 2, 3, 4):
        for degC in (0, 1, 3):
            for degH in (0, 1, 3, 5):
                for n in (k, k + 1, k + 3):
                    d_sym, _, _, _ = integrand_degree_at_infinity(
                        k, n, degA=degH, degC=degC, degH=degH)
                    d_pred = 2 * (k - 1) - (n + k) + degC - degH
                    assert d_sym == d_pred, (
                        f"symbolic degree {d_sym} != predicted {d_pred} "
                        f"at k={k},n={n},degC={degC},degH={degH}")
                    vanishes = (d_pred + 1 < 0)
                    criterion = (n >= k + degC - degH)
                    assert vanishes == criterion, (
                        f"d+1<0 is {vanishes} but n>=k+dC-dH is {criterion} "
                        f"at k={k},n={n},degC={degC},degH={degH}")
                    checked += 1
                    if k == 3 and degC in (1, 3):
                        print(f"   {k:>2} {n:>3} {degC:>5} {degH:>5} {d_sym:>7}"
                              f" {d_pred:>8} {str(vanishes):>6} {str(criterion):>11}")
    print(f"\n   {checked} configurations: symbolic degree matches the printed")
    print("   formula, and d+1<0 is equivalent to n >= k + deg C - deg H_p.")

    # The corollary actually asserted in the paper: deg H_p >= deg C makes the
    # hypothesis automatic for every n >= k.
    auto = bad = 0
    for degC in range(0, 6):
        for degH in range(0, 6):
            for k in range(1, 5):
                for n in range(k, k + 6):
                    ok = (n >= k + degC - degH)
                    if degH >= degC:
                        assert ok, "should be automatic when deg H_p >= deg C"
                        auto += 1
                    elif not ok:
                        bad += 1
    print(f"   deg H_p >= deg C: hypothesis automatic in all {auto} cases checked.")
    print(f"   deg H_p <  deg C: {bad} cases where it genuinely fails -- which is")
    print("   why the paper scopes it to 'off at most one value of p'.\n")


def part_b():
    print("B. prop:app-L1-rational -- the 'k+1 <= R-1 suffices' claim")
    print("-" * 72)
    print("   hypotheses: R = max(a,b), k < R, k odd; at the exceptional")
    print("   parameter deg H_z = R-1, and the proof needs k+1 finite zeros.")
    print()
    failures = []
    print(f"   {'R':>3} {'k':>3} {'k+1':>4} {'R-1':>4} {'k+1<=R-1':>9}")
    for R in range(2, 13):
        for k in range(1, R, 2):          # k < R, k odd
            ok = (k + 1 <= R - 1)
            if not ok:
                failures.append((R, k))
            if R <= 8:
                print(f"   {R:>3} {k:>3} {k + 1:>4} {R - 1:>4} {str(ok):>9}")
    print()
    assert failures, "the claim was supposed to fail somewhere"
    # every failure must be exactly k = R-1 with R even
    for R, k in failures:
        assert k == R - 1, f"unexpected failure shape at R={R}, k={k}"
        assert R % 2 == 0, f"failure at odd R={R}, which should be impossible"
    evens = sorted({R for R, _ in failures})
    print(f"   claim FAILS at exactly {len(failures)} admissible pairs, all of the")
    print(f"   form k = R-1 with R even: R in {evens}")
    print("   e.g. R=4, k=3: k+1 = 4 but R-1 = 3, so k+1 <= R-1 is false.")
    # and it never fails for odd R, because then k=R-1 is even, hence excluded
    for R in range(3, 14, 2):
        for k in range(1, R, 2):
            assert k + 1 <= R - 1, f"odd R={R} should never fail (k={k})"
    print("   For odd R it never fails: k=R-1 would be even, hence not admissible.")
    print("   => the degree-drop sentence cannot carry the argument; the")
    print("      Lebesgue-nullity of the single parameter must.\n")


if __name__ == "__main__":
    part_a()
    part_b()
    print("=" * 72)
    print("all assertions passed")
    sys.exit(0)
