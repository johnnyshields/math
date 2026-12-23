#!/usr/bin/env python3
"""Rational endpoint-order combinatorics of Appendix B.

Checks, by exhaustive enumeration and by direct arithmetic:

1. `eq:app-packing-bound`, closed form.  For `1 <= s <= r`,

       sum_{j=1}^{s} ceil((L-j+1)/r) == s*floor(L/r) + min(s, L mod r).

   Both the integer reading of the numerator `L-j+1` and the truncated
   natural-number reading `max(L-j, 0) + 1` are swept, and the parameter
   region where the two disagree is reported.

2. `eq:app-order-delta`, the ceiling shift.  With `r = a-b`,

       ceil((n-b-j+1)/r) == 1 + ceil((n-a-j+1)/r).

   The numerator `n-a-j+1` is genuinely negative on the appendix's own
   range, so this is an integer identity; the truncated reading is
   swept alongside it and its failures are reported.

3. `lem:app-packing` itself.  For small `L`, every subset `E` of
   `{0,...,L-1}` containing `0,...,s-1` and meeting every window of `r`
   consecutive sites in at least `s` points has `|E|` at least the
   closed form, and the periodic set `eq:app-periodic-set` attains it.

Run:  python3 verify_packing_combinatorics.py
"""

from itertools import combinations


def ceil_div_int(x, r):
    """ceil(x/r) for integer x and r > 0, with x allowed to be negative."""
    return -((-x) // r)


def ceil_div_nat(x, r):
    """The truncated natural-number reading: ceil(max(x,0)/r)."""
    return -((-max(x, 0)) // r)


def closed_form(r, s, L):
    return s * (L // r) + min(s, L % r)


def sum_ceil_int(r, s, L):
    return sum(ceil_div_int(L - j + 1, r) for j in range(1, s + 1))


def sum_ceil_nat(r, s, L):
    """Sum with natural subtraction: `L - j` truncates at zero, then `+1`."""
    return sum(ceil_div_nat(max(L - j, 0) + 1, r) for j in range(1, s + 1))


# ---------------------------------------------------------------------------
# 1.  eq:app-packing-bound, closed form
# ---------------------------------------------------------------------------

def check_packing_closed_form(rmax=24, Lmax=120):
    int_fail = []
    nat_fail = []
    nat_fail_with_s_le_L = []
    for r in range(1, rmax + 1):
        for s in range(1, r + 1):
            for L in range(0, Lmax + 1):
                target = closed_form(r, s, L)
                if sum_ceil_int(r, s, L) != target:
                    int_fail.append((r, s, L))
                if sum_ceil_nat(r, s, L) != target:
                    nat_fail.append((r, s, L))
                    if s <= L:
                        nat_fail_with_s_le_L.append((r, s, L))
    return int_fail, nat_fail, nat_fail_with_s_le_L


# ---------------------------------------------------------------------------
# 2.  eq:app-order-delta, the ceiling shift
# ---------------------------------------------------------------------------

def check_shift(nmax=40, amax=12):
    """ceil((n-b-j+1)/r) == 1 + ceil((n-a-j+1)/r) with r = a-b, over the
    appendix's range b < a, b < k <= a, k <= n, 1 <= j <= k-b."""
    int_fail = []
    nat_fail = []
    neg_numerator = []
    for a in range(1, amax + 1):
        for b in range(0, a):
            r = a - b
            for k in range(b + 1, a + 1):
                for n in range(k, nmax + 1):
                    for j in range(1, k - b + 1):
                        lhs = ceil_div_int(n - b - j + 1, r)
                        rhs = 1 + ceil_div_int(n - a - j + 1, r)
                        if lhs != rhs:
                            int_fail.append((n, k, a, b, j))
                        if n - a - j + 1 < 0:
                            neg_numerator.append((n, k, a, b, j, n - a - j + 1))
                        lhs_n = ceil_div_nat(max(n - b - j, 0) + 1, r)
                        rhs_n = 1 + ceil_div_nat(max(n - a - j, 0) + 1, r)
                        if lhs_n != rhs_n:
                            nat_fail.append((n, k, a, b, j))
    return int_fail, nat_fail, neg_numerator


# ---------------------------------------------------------------------------
# 3.  lem:app-packing by exhaustive enumeration
# ---------------------------------------------------------------------------

def admissible(E, r, s, L):
    """E contains 0,...,s-1 and every window of r consecutive sites inside
    {0,...,L-1} holds at least s points of E."""
    if not all(j in E for j in range(min(s, L))):
        return False
    for t in range(0, L - r + 1):
        if sum(1 for x in E if t <= x < t + r) < s:
            return False
    return True


def periodic_set(r, s, L):
    return frozenset(x for x in range(L) if x % r < s)


def check_packing_exhaustive(Lmax=16, rmax=6):
    """Minimum |E| over admissible E equals the closed form, and the periodic
    set is admissible with exactly that cardinality."""
    min_fail = []
    periodic_fail = []
    for r in range(1, rmax + 1):
        for s in range(1, r + 1):
            for L in range(s, Lmax + 1):
                target = closed_form(r, s, L)
                sites = list(range(L))
                best = None
                for c in range(0, L + 1):
                    found = False
                    for E in combinations(sites, c):
                        if admissible(frozenset(E), r, s, L):
                            found = True
                            break
                    if found:
                        best = c
                        break
                if best != target:
                    min_fail.append((r, s, L, best, target))
                P = periodic_set(r, s, L)
                if not admissible(P, r, s, L) or len(P) != target:
                    periodic_fail.append((r, s, L, sorted(P), len(P), target))
    return min_fail, periodic_fail


def main():
    print("=" * 70)
    print("1.  eq:app-packing-bound closed form")
    print("=" * 70)
    int_fail, nat_fail, nat_fail_sL = check_packing_closed_form()
    print(f"  integer reading:  {len(int_fail)} failures")
    print(f"  truncated (Nat) reading:  {len(nat_fail)} failures")
    print(f"  truncated reading restricted to s <= L:  {len(nat_fail_sL)} failures")
    if nat_fail:
        print(f"  first truncated-reading failures (r, s, L): {nat_fail[:8]}")
        print(f"  all truncated failures have L < s:  {all(L < s for _, s, L in nat_fail)}")
    assert not int_fail, f"integer reading FAILS at {int_fail[:5]}"
    assert not nat_fail_sL, f"Nat reading fails with s <= L at {nat_fail_sL[:5]}"

    print()
    print("=" * 70)
    print("2.  eq:app-order-delta ceiling shift, r = a-b")
    print("=" * 70)
    sh_int, sh_nat, negs = check_shift()
    print(f"  integer reading:  {len(sh_int)} failures")
    print(f"  truncated (Nat) reading:  {len(sh_nat)} failures")
    print(f"  parameter points with negative numerator n-a-j+1:  {len(negs)}")
    if negs:
        print(f"  smallest such (n, k, a, b, j, n-a-j+1): {negs[0]}")
    if sh_nat:
        print(f"  first truncated-reading failures (n, k, a, b, j): {sh_nat[:8]}")
    assert not sh_int, f"integer shift FAILS at {sh_int[:5]}"
    assert sh_nat, "expected the truncated reading of the shift to fail somewhere"

    print()
    print("=" * 70)
    print("3.  lem:app-packing, exhaustive over subsets")
    print("=" * 70)
    min_fail, per_fail = check_packing_exhaustive()
    print(f"  minimum |E| vs closed form:  {len(min_fail)} failures")
    print(f"  periodic set admissible and tight:  {len(per_fail)} failures")
    assert not min_fail, f"packing minimum FAILS at {min_fail[:5]}"
    assert not per_fail, f"periodic set FAILS at {per_fail[:5]}"

    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
