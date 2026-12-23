r"""Paper appendix B (Rational endpoint-order combinatorics) -- lem:app-packing,
eq:app-packing-bound, eq:app-periodic-set.

The packing minimum under thm:rational-orders.  With L = n-b and 1 <= s <= r, let
E be a subset of {0,...,L-1} containing {0,...,s-1} in which every interval of r
consecutive sites carries at least s points.  lem:app-packing asserts

    |E| >= sum_{j=1}^{s} ceil( (L-j+1)/r )                    (eq:app-packing-bound)
         = s*floor(L/r) + min(s, L mod r),

with equality attained by the periodic set

    E_* = { l*r + j - 1 : l >= 0, 1 <= j <= s, l*r + j - 1 < L }.   (eq:app-periodic-set)

Three separate things are checked, because the lemma makes three claims:

  (1) the two closed forms in eq:app-packing-bound are equal -- an identity in
      (L, r, s), checked exactly over a wide box;
  (2) E_* is admissible and |E_*| equals that common value, so the bound is
      ATTAINED;
  (3) the bound HOLDS, and is sharp: over every admissible E, by exhaustion,
      min |E| equals the bound exactly.

(3) is the load-bearing half and is done by brute force over all 2^(L-s) subsets
rather than by sampling, so "sharp" here means proved on the box, not observed.
An anti-vacuity guard rejects any (L,r,s) whose admissible family is empty.

Integer arithmetic throughout -- the ceilings and floors are the statement under
test and must not route through float.
"""

from itertools import combinations


def ceil_div(x, r):
    """Exact ceil(x/r) for integers, r > 0."""
    return -((-x) // r)


def bound_sum(L, r, s):
    """sum_{j=1}^{s} ceil((L-j+1)/r) -- the left form of eq:app-packing-bound."""
    return sum(ceil_div(L - j + 1, r) for j in range(1, s + 1))


def bound_closed(L, r, s):
    """s*floor(L/r) + min(s, L mod r) -- the right form of eq:app-packing-bound."""
    return s * (L // r) + min(s, L % r)


def periodic_set(L, r, s):
    """E_* of eq:app-periodic-set."""
    out = []
    l = 0
    while l * r < L:
        for j in range(1, s + 1):
            m = l * r + j - 1
            if m < L:
                out.append(m)
        l += 1
    return frozenset(out)


def admissible(E, L, r, s):
    """Contains {0..s-1}, and every r-window inside {0..L-1} holds >= s points."""
    if not set(range(s)) <= E:
        return False
    for m in range(0, L - r + 1):
        if sum(1 for i in range(m, m + r) if i in E) < s:
            return False
    return True


print("=" * 74)
print("lem:app-packing / eq:app-packing-bound / eq:app-periodic-set")
print("=" * 74)

# ---- (1) the two closed forms agree, over a wide box ----
n_id = 0
for r in range(1, 13):
    for s in range(1, r + 1):
        for L in range(0, 60):
            assert bound_sum(L, r, s) == bound_closed(L, r, s), (L, r, s)
            n_id += 1
assert n_id > 0
print(f"(1) the two forms of eq:app-packing-bound agree at all {n_id} "
      f"(L,r,s) with r<=12, s<=r, L<60: OK")

# ---- (2) E_* is admissible and attains the bound ----
n_star = 0
for r in range(1, 9):
    for s in range(1, r + 1):
        for L in range(s, 26):
            E = periodic_set(L, r, s)
            assert admissible(E, L, r, s), ("E_* inadmissible", L, r, s, sorted(E))
            assert len(E) == bound_sum(L, r, s), (
                "E_* does not attain the bound", L, r, s, len(E), bound_sum(L, r, s))
            n_star += 1
assert n_star > 0
print(f"(2) eq:app-periodic-set is admissible and attains the bound at all "
      f"{n_star} (L,r,s) with r<=8, s<=r, s<=L<26: OK")

# ---- (3) the bound holds and is sharp, by exhaustion ----
print()
print(f"{'L':>3} {'r':>3} {'s':>3} {'bound':>6} {'min|E|':>7} {'families':>9}")
n_ex = 0
for r in range(1, 7):
    for s in range(1, r + 1):
        for L in range(s, 15):
            free = [m for m in range(s, L)]
            best = None
            families = 0
            # E must contain {0..s-1}; choose any subset of the remaining sites
            for k in range(0, len(free) + 1):
                for extra in combinations(free, k):
                    E = frozenset(range(s)) | frozenset(extra)
                    if admissible(E, L, r, s):
                        families += 1
                        if best is None or len(E) < best:
                            best = len(E)
                if best is not None and best <= s + k:
                    # any larger k only adds points; the minimum is already found
                    break
            b = bound_sum(L, r, s)
            # anti-vacuity: the admissible family must be nonempty, or the
            # "minimum" below would be vacuous
            assert families > 0, ("no admissible E", L, r, s)
            assert best is not None
            # the lemma's inequality
            assert best >= b, ("bound violated", L, r, s, best, b)
            # and its sharpness
            assert best == b, ("bound not attained", L, r, s, best, b)
            n_ex += 1
            # show the non-degenerate slice: s < r, where E is a genuine choice
            # rather than the whole of {0,...,L-1}
            if s < r and L in (10, 13, 14):
                print(f"{L:>3} {r:>3} {s:>3} {b:>6} {best:>7} {families:>9}")
assert n_ex > 0
print()
print(f"(3) over every admissible E, by exhaustion, min|E| equals the bound "
      f"at all {n_ex} (L,r,s) with r<=6, s<=r, s<=L<15: OK")

# ---- the bound is not vacuous: it must sometimes exceed the trivial s ----
strict = [(L, r, s) for r in range(1, 7) for s in range(1, r + 1)
          for L in range(s, 15) if bound_sum(L, r, s) > s]
assert strict, "the bound never exceeded the trivial count s"
print(f"    the bound exceeds the trivial count s in {len(strict)} of those "
      f"configurations, so it is not vacuous: OK")

print()
print("ALL CHECKS PASSED")
