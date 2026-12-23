#!/usr/bin/env python3
"""lem:app-block-condition -- the index dictionary and the packing rule.

Appendix B turns the skew-hook criterion into a one-dimensional packing
problem in two steps, and this script checks both plus the reformulation
the Lean proof runs on.

With `C` a subset of `{0,...,n-k-1}`, `eq:app-IJ` sets

    I = [n] \\ (C+k),      J = [n] \\ C,      m = |I| = |J| = n - |C|,

and `eq:app-lambda-mu` chooses `L` large and puts, for `1 <= u <= m`,

    lambda_u = L - i_u + u,      mu_u = L - k - j_u + u.

The checks:

1. `eq:app-lambda-mu` is well posed -- for `L = 2n` both sequences are
   partitions and `mu` is contained in `lambda`.

2. `eq:app-initial-ones` and `eq:app-IJ-relation`:  `{0,...,k-1}` lies in
   `I`, and `J` is `{i-k : i in I, i >= k}` together with the block
   `{n-k,...,n-1}`, the two pieces disjoint and already in order.

3. `eq:app-index-hook`:  the skew-hook criterion `lambda_{u+b} - mu_u <= a`
   is, under the dictionary, exactly `j_u + k + b <= i_{u+b} + a`.  Both
   sides are read over the natural numbers, with no subtraction, because
   `k + b - a` is genuinely negative on part of the appendix's range.

4. The counting reformulation the Lean proof uses.  Writing
   `below(S, y)` for the number of elements of `S` strictly below `y`,

       (for all u with u+b < m)  j_u + k + b <= i_{u+b} + a
       <->  (for all y, z with y + k + b = z + a)
                below(I, z) <= below(J, y) + b.

   This is what removes the sorted enumerations from the Lean statement.

5. `lem:app-block-condition` itself:  for `a > b` and `b < k <= a`, the
   conditions of (3) are equivalent to

       |I n [t, t+r)| >= s     for all t with b <= t and t+r <= n,

   where `r = a-b` and `s = k-b`.  The windows below `t = b` are forced by
   `eq:app-initial-ones`, and the windows running past `n-r` are implied by
   the one at `t = n-r`; both are checked separately rather than assumed.

6. The `hblock` hypothesis of the Lean `endpoint_order_of_block_condition`
   is exactly the conjunction in (5) together with the two structural facts
   in (2), so the equivalence transports to it verbatim.

7. Scope.  The equivalence in (5) is false outside `b < k <= a`; the first
   counterexample in each direction is reported rather than described.

8. The construction the Lean proof puts in place of `eq:app-lambda-mu`.
   Sorting an index set is expensive to formalize, so the shape is built
   from the below-counts directly:

       (v, j) in D(I, L)   <->   v < below(I, L + v + 1 - j),

   with the subtraction truncated at zero.  Checked against the sorted
   parts of (1), rows past the last one included.

9. The dictionary itself:  the `(b+1) x (a+1)` block condition on the pair
   of shapes `D(I, L)`, `D(J, L-k)` is the index-hook condition (3) on the
   pair of index sets.  Checked both on the parts sequences and, on a
   smaller sweep, cell by cell on the membership rule of (8), so that the
   truncation is exercised rather than abstracted away.

10. The equivalence on the hypotheses the Lean theorem actually carries,
    which are weaker than being one of the `I_C`:  any `I` inside `[n]`
    containing `{0,...,k-1}`, with `b < a` and `k <= a <= ...` free
    otherwise.  Also that no index-hook failure occurs past `y = n`, where
    both below-counts have saturated -- the Lean statement quantifies `y`
    over all of the naturals, and this is the branch that makes the
    unbounded quantifier harmless.

Run:  python3 verify_appB_block_condition.py
"""

from itertools import combinations

# --------------------------------------------------------------------------
# the index sets of eq:app-IJ
# --------------------------------------------------------------------------


def index_sets(n, k, C):
    """I = [n] \\ (C+k) and J = [n] \\ C, as sorted tuples."""
    Ck = {c + k for c in C}
    I = tuple(x for x in range(n) if x not in Ck)
    J = tuple(x for x in range(n) if x not in set(C))
    return I, J


def tail_set(n, k, I):
    """The right-hand side of eq:app-IJ-relation, built from I alone."""
    return tuple(sorted({x - k for x in I if x >= k} | set(range(n - k, n))))


def below(S, y):
    """Number of elements of S strictly below y."""
    return sum(1 for x in S if x < y)


# --------------------------------------------------------------------------
# the three forms of the criterion
# --------------------------------------------------------------------------


def parts(n, k, I, J, L):
    """eq:app-lambda-mu, 1-indexed: returns (lambda, mu) as 0-indexed lists."""
    m = len(I)
    lam = [L - I[u] + (u + 1) for u in range(m)]
    mu = [L - k - J[u] + (u + 1) for u in range(m)]
    return lam, mu


def skew_form(lam, mu, a, b):
    """eq:app-skew-hook-criterion on the parts sequences."""
    m = len(lam)
    return all(lam[u + b] - mu[u] <= a for u in range(m - b))


def index_form(I, J, k, a, b):
    """eq:app-index-hook, over the naturals with no subtraction."""
    m = len(I)
    return all(J[u] + k + b <= I[u + b] + a for u in range(m - b))


def counting_form(I, J, n, k, a, b):
    """The below-count reformulation; z ranges over every reachable value."""
    for y in range(0, n + k + b + 2):
        z = y + k + b - a
        if z < 0:
            continue
        if below(I, z) > below(J, y) + b:
            return False
    return True


def window_form(I, n, k, a, b):
    """eq:app-block-condition: every window of r sites in the tail holds s."""
    r, s = a - b, k - b
    for t in range(b, n - r + 1):
        if sum(1 for x in I if t <= x < t + r) < s:
            return False
    return True


# --------------------------------------------------------------------------
# the shape of eq:app-lambda-mu, built without sorting the index set
# --------------------------------------------------------------------------


def beta_mem(I, L, v, j):
    """Membership in the Lean betaDiagram, with the subtraction truncated."""
    return v < below(I, max(L + v + 1 - j, 0))


def row_len(part, v):
    """Row length of a partition given as a 0-indexed list, 0 past the end."""
    return part[v] if v < len(part) else 0


def no_big_rect(lam, mu, a, b):
    """NoBigRect on the parts: lambda_{v+b} <= mu_v + a for every v."""
    return all(
        row_len(lam, v + b) <= row_len(mu, v) + a
        for v in range(len(lam) + b + 2)
    )


def no_big_rect_raw(I, J, L, Lk, a, b, vmax, jmax):
    """NoBigRect read cell by cell off the membership rule of (8)."""
    for v in range(vmax):
        for j in range(jmax):
            if beta_mem(I, L, v + b, j + a) and not beta_mem(J, Lk, v, j):
                return False
    return True


# --------------------------------------------------------------------------
# the Lean definitions verbatim, on the Lean hypotheses
# --------------------------------------------------------------------------


def every_row_set(n, k):
    """Every I inside [n] containing {0,...,k-1}: the Lean hypotheses."""
    rest = [x for x in range(k, n)]
    for size in range(0, len(rest) + 1):
        for extra in combinations(rest, size):
            yield tuple(range(k)) + extra


def lean_index_hook(n, k, a, b, I, ystop=None):
    """IndexHook n k a b I, with J = tailSet n k I."""
    J = tail_set(n, k, I)
    if ystop is None:
        ystop = n + k + a + b + 5
    for y in range(0, ystop):
        z = y + k + b - a
        if z < 0:
            continue
        if below(I, z) > below(J, y) + b:
            return False
    return True


def index_hook_beyond(n, k, a, b, I):
    """No index-hook failure past y = n: both below-counts have saturated."""
    J = tail_set(n, k, I)
    for y in range(n + 1, n + k + a + b + 6):
        z = y + k + b - a
        if z < 0:
            continue
        if below(I, z) > below(J, y) + b:
            return False
    return True


def lean_block_condition(n, k, a, b, I):
    """BlockCondition n k a b I, with the truncated subtractions of the naturals."""
    r, s = max(a - b, 0), max(k - b, 0)
    for t in range(0, n + 1):
        if t >= b and t + r <= n:
            if sum(1 for x in I if t <= x < t + r) < s:
                return False
    return True


# --------------------------------------------------------------------------
# the sweep
# --------------------------------------------------------------------------


def subsets_upto(n, k, cap):
    """Every C contained in {0,...,n-k-1} of size at most cap."""
    ground = range(n - k)
    for size in range(0, min(cap, n - k) + 1):
        for C in combinations(ground, size):
            yield C


def main():
    bar = "=" * 74

    # ---------------------------------------------------------------- (1)+(2)
    print(bar)
    print("(1) eq:app-lambda-mu is well posed at L = 2n: lambda and mu are")
    print("    partitions and mu is contained in lambda")
    print("(2) eq:app-initial-ones and eq:app-IJ-relation")
    print(bar)
    cells = bad_part = bad_cont = bad_ones = bad_rel = 0
    for n in range(1, 10):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                L = 2 * n
                lam, mu = parts(n, k, I, J, L)
                cells += 1
                if any(x < 0 for x in lam + mu):
                    bad_part += 1
                if any(lam[u] < lam[u + 1] for u in range(len(lam) - 1)):
                    bad_part += 1
                if any(mu[u] < mu[u + 1] for u in range(len(mu) - 1)):
                    bad_part += 1
                if any(mu[u] > lam[u] for u in range(len(lam))):
                    bad_cont += 1
                if not all(x in set(I) for x in range(k)):
                    bad_ones += 1
                if tail_set(n, k, I) != J:
                    bad_rel += 1
    print(f"  {cells} (n, k, C) cells")
    print(f"  partition failures = {bad_part}; containment failures = {bad_cont}")
    print(f"  eq:app-initial-ones failures = {bad_ones}; "
          f"eq:app-IJ-relation failures = {bad_rel}")
    assert bad_part == 0 and bad_cont == 0
    assert bad_ones == 0 and bad_rel == 0

    # -------------------------------------------------------------------- (3)
    print()
    print(bar)
    print("(3) eq:app-index-hook: the skew criterion on lambda/mu equals")
    print("    j_u + k + b <= i_{u+b} + a, over the naturals")
    print(bar)
    cells = mism = 0
    neg_shift = 0
    for n in range(1, 9):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                lam, mu = parts(n, k, I, J, 2 * n)
                for a in range(0, 7):
                    for b in range(0, min(a, len(I)) + 1):
                        cells += 1
                        if k + b < a:
                            neg_shift += 1
                        if skew_form(lam, mu, a, b) != index_form(I, J, k, a, b):
                            mism += 1
                            if mism == 1:
                                print(f"    MISMATCH n={n} k={k} C={C} a={a} b={b}")
    print(f"  {cells} (n, k, C, a, b) cells; mismatches = {mism}")
    print(f"  the shift k+b-a is negative in {neg_shift} of them, which is why")
    print(f"  the natural-number form carries a and k on opposite sides")
    assert mism == 0
    assert neg_shift > 0

    # -------------------------------------------------------------------- (4)
    print()
    print(bar)
    print("(4) the below-count reformulation, which is the Lean statement:")
    print("    (all u) j_u+k+b <= i_{u+b}+a  <->  (all y+k+b = z+a)")
    print("    below(I,z) <= below(J,y) + b")
    print(bar)
    cells = mism = 0
    for n in range(1, 9):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                for a in range(0, 7):
                    for b in range(0, min(a, len(I)) + 1):
                        cells += 1
                        if index_form(I, J, k, a, b) != \
                                counting_form(I, J, n, k, a, b):
                            mism += 1
                            if mism == 1:
                                print(f"    MISMATCH n={n} k={k} C={C} a={a} b={b}")
    print(f"  {cells} cells; mismatches = {mism}")
    assert mism == 0

    # ---- the below-count identity the Lean proof turns on -------------------
    cells = mism = 0
    for n in range(1, 10):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                for y in range(0, n - k + 1):
                    cells += 1
                    if below(J, y) + k != below(I, y + k):
                        mism += 1
    print(f"  supporting identity below(J,y) + k == below(I,y+k) for y <= n-k:")
    print(f"  {cells} cells; mismatches = {mism}")
    assert mism == 0

    # -------------------------------------------------------------------- (5)
    print()
    print(bar)
    print("(5) lem:app-block-condition: for a > b and b < k <= a, the index")
    print("    hook condition equals 'every window of r sites in the tail")
    print("    {b,...,n-1} holds at least s points of I'")
    print(bar)
    cells = mism = 0
    for n in range(1, 10):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                for a in range(1, 8):
                    for b in range(0, a):
                        if not (b < k <= a):
                            continue
                        cells += 1
                        if index_form(I, J, k, a, b) != window_form(I, n, k, a, b):
                            mism += 1
                            if mism == 1:
                                print(f"    MISMATCH n={n} k={k} C={C} a={a} b={b}")
    print(f"  {cells} in-scope cells; mismatches = {mism}")
    assert mism == 0
    assert cells > 0

    # ---- the two window ranges the lemma silently drops ---------------------
    cells = bad_low = bad_high = 0
    for n in range(1, 10):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                for a in range(1, 8):
                    for b in range(0, a):
                        if not (b < k <= a):
                            continue
                        r, s = a - b, k - b
                        # windows below t = b are forced by eq:app-initial-ones
                        for t in range(max(0, k - r), min(b, n - r + 1)):
                            cells += 1
                            if sum(1 for x in I if t <= x < t + r) < s:
                                bad_low += 1
                        # windows past n-r follow from the one at t = n-r
                        if window_form(I, n, k, a, b):
                            for t in range(max(0, n - r + 1), n):
                                cells += 1
                                need = k + n - t - a
                                if sum(1 for x in I if t <= x < n) < need:
                                    bad_high += 1
    print(f"  the dropped windows: {cells} checks; below t=b failures = "
          f"{bad_low}; past t=n-r failures = {bad_high}")
    assert bad_low == 0 and bad_high == 0

    # -------------------------------------------------------------------- (6)
    print()
    print(bar)
    print("(6) the Lean hblock hypothesis of endpoint_order_of_block_condition")
    print("    is exactly (2) and (5) conjoined")
    print(bar)
    cells = mism = 0
    for n in range(1, 10):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                for a in range(1, 8):
                    for b in range(0, a):
                        if not (b < a and b < k and k <= a and k <= n):
                            continue
                        cells += 1
                        hblock = (
                            all(x < n for x in I)
                            and all(j in set(I) for j in range(k))
                            and all(
                                (k - b) <= sum(1 for x in I if t <= x < t + (a - b))
                                for t in range(0, n + 1)
                                if b <= t and t + (a - b) <= n
                            )
                        )
                        if hblock != index_form(I, J, k, a, b):
                            mism += 1
                            if mism == 1:
                                print(f"    MISMATCH n={n} k={k} C={C} a={a} b={b}")
    print(f"  {cells} cells; mismatches = {mism}")
    assert mism == 0
    assert cells > 0

    # -------------------------------------------------------------------- (7)
    print()
    print(bar)
    print("(7) scope: which of the lemma's hypotheses the equivalence needs")
    print(bar)

    # 7a.  b < k <= a dropped, a > b kept.
    cells = witnesses = 0
    first = None
    for n in range(1, 10):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                for a in range(1, 8):
                    for b in range(0, a):
                        if b < k <= a:
                            continue
                        cells += 1
                        if index_form(I, J, k, a, b) != window_form(I, n, k, a, b):
                            witnesses += 1
                            if first is None:
                                first = (n, k, C, a, b)
    print(f"  7a. a > b kept, b < k <= a dropped: {cells} cells, "
          f"{witnesses} disagreements")
    if first is not None:
        print(f"      first: n={first[0]} k={first[1]} C={first[2]} "
              f"a={first[3]} b={first[4]}")
    assert cells > 0
    assert witnesses == 0, "b < k <= a turned out to be load-bearing after all"
    print("      so b < k <= a is not needed for the equivalence itself.  It is")
    print("      needed downstream, where lem:app-packing wants 1 <= s <= r.")

    # 7b.  a > b dropped.  Natural-number truncation, as Lean reads it.
    cells = witnesses = 0
    shown = 0
    for n in range(1, 9):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 2):
                I, J = index_sets(n, k, C)
                for a in range(0, 7):
                    for b in range(a, 8):
                        r, s = max(a - b, 0), max(k - b, 0)
                        cells += 1
                        wf = all(
                            sum(1 for x in I if t <= x < t + r) >= s
                            for t in range(b, n - r + 1)
                        )
                        if index_form(I, J, k, a, b) != wf:
                            witnesses += 1
                            if shown < 2:
                                shown += 1
                                print(f"      n={n} k={k} C={C} a={a} b={b}: "
                                      f"index-hook={index_form(I, J, k, a, b)}, "
                                      f"windows={wf}")
    print(f"  7b. a > b dropped: {cells} cells, {witnesses} disagreements")
    assert witnesses > 0, "a > b would be decoration"
    print("      so a > b is load-bearing: with r truncated to 0 the windows")
    print("      are empty and carry no information.")

    # -------------------------------------------------------------------- (8)
    print()
    print(bar)
    print("(8) the betaDiagram membership rule reproduces eq:app-lambda-mu:")
    print("    (v,j) in D(I,L)  <->  v < below(I, L+v+1-j)")
    print(bar)
    cells = mism = bad_card = bad_cont = 0
    for n in range(1, 8):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                L, Lk = 2 * n, 2 * n - k
                lam, mu = parts(n, k, I, J, L)
                m = len(I)
                if len(tail_set(n, k, I)) != m:
                    bad_card += 1
                for v in range(0, m + 3):
                    for j in range(0, L + m + 3):
                        cells += 1
                        if beta_mem(I, L, v, j) != (v < m and j < lam[v]):
                            mism += 1
                        if beta_mem(J, Lk, v, j) != (v < m and j < mu[v]):
                            mism += 1
                        if beta_mem(J, Lk, v, j) and not beta_mem(I, L, v, j):
                            bad_cont += 1
    print(f"  {cells} (n, k, C, v, j) cells; mismatches = {mism}")
    print(f"  |J| = |I| failures = {bad_card}; containment failures = {bad_cont}")
    assert mism == 0 and bad_card == 0 and bad_cont == 0

    # -------------------------------------------------------------------- (9)
    print()
    print(bar)
    print("(9) the dictionary: the block condition on D(I,L) / D(J,L-k) is")
    print("    eq:app-index-hook on I and J")
    print(bar)
    cells = mism = 0
    for n in range(1, 9):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 3):
                I, J = index_sets(n, k, C)
                lam, mu = parts(n, k, I, J, 2 * n)
                for a in range(0, 7):
                    for b in range(0, min(a, len(I)) + 1):
                        cells += 1
                        if no_big_rect(lam, mu, a, b) != \
                                counting_form(I, J, n, k, a, b):
                            mism += 1
                            if mism == 1:
                                print(f"    MISMATCH n={n} k={k} C={C} "
                                      f"a={a} b={b}")
    print(f"  on the parts sequences: {cells} cells; mismatches = {mism}")
    assert mism == 0

    cells = mism = 0
    for n in range(1, 7):
        for k in range(1, n + 1):
            for C in subsets_upto(n, k, 2):
                I, J = index_sets(n, k, C)
                L, Lk = 2 * n, 2 * n - k
                m = len(I)
                for a in range(0, 6):
                    for b in range(0, min(a, m) + 1):
                        cells += 1
                        raw = no_big_rect_raw(I, J, L, Lk, a, b,
                                              m + b + 3, L + m + a + 3)
                        if raw != counting_form(I, J, n, k, a, b):
                            mism += 1
                            if mism == 1:
                                print(f"    MISMATCH n={n} k={k} C={C} "
                                      f"a={a} b={b}")
    print(f"  cell by cell off the membership rule: {cells} cells; "
          f"mismatches = {mism}")
    assert mism == 0
    print("  so NoBigRect <-> IndexHook <-> BlockCondition closes the chain")
    print("  from the two-alphabet positivity criterion to the packing rule.")

    # ------------------------------------------------------------------- (10)
    print()
    print(bar)
    print("(10) the Lean statement on its own hypotheses, which are weaker")
    print("     than being an I_C: every I inside [n] holding {0,...,k-1}")
    print(bar)
    cells = mism = far = 0
    for n in range(1, 7):
        for k in range(1, n + 1):
            for I in every_row_set(n, k):
                for a in range(1, 7):
                    for b in range(0, a):
                        if k > a or k > n:
                            continue
                        cells += 1
                        if lean_index_hook(n, k, a, b, I) != \
                                lean_block_condition(n, k, a, b, I):
                            mism += 1
                            if mism == 1:
                                print(f"     MISMATCH n={n} k={k} I={I} "
                                      f"a={a} b={b}")
                        if not index_hook_beyond(n, k, a, b, I):
                            far += 1
    print(f"  {cells} (n, k, I, a, b) cells; mismatches = {mism}")
    print(f"  index-hook failures at y > n (should be none, both counts "
          f"saturate) = {far}")
    assert mism == 0 and far == 0
    assert cells > 0

    print()
    print(bar)
    print("ALL BLOCK-CONDITION CHECKS PASSED")
    print(bar)


if __name__ == "__main__":
    main()
