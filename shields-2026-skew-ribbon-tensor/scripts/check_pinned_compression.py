r"""Paper section `sec:pinned` (The pinned multiplication tensor).

Test `prop:diagonal` without assuming agreement on pairs of off-grid parts.
Compare `thm:pinned-test` with full inventories.  Check the signed exterior
in `lem:births` and the witness in `thm:certificate`, and test the local
selection of `thm:local` separately under its paired hypothesis.
Check the formal row selection and the length bound in `cor:basis`.
Grid monomials are sorted tuples of indices, and coefficients are exact integers.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import factorial, gcd, prod

from check_pinned_test import candidates, choices, contrast, inventory, profile, stencil


def quotient(m, P, Q):
    """Divide the two signed prefix series in `eq:quotient` by convolution."""
    def prefix(cuts, k):
        if k not in cuts:
            return {}
        local = [x for x in cuts if x < k]
        return {a: (-1)**len(a)*v for a, v in inventory(k, local).items()}

    denominator = {j: prefix(P, j) for j in P}
    R = [{(): 1}]
    for k in range(1, m):
        row = Counter(prefix(Q, k))
        for j, coefficients in denominator.items():
            if j <= k:
                for a, x in coefficients.items():
                    for b, y in R[k-j].items():
                        row[tuple(sorted(a+b))] -= x*y
        R.append({a: v for a, v in row.items() if v})
    return R


def connected(t, lengths):
    pending = [0]
    seen = {0}
    while pending:
        j = pending.pop()
        for step in lengths:
            for k in (j-step, j+step):
                if 0 <= k <= t and k not in seen:
                    pending.append(k)
                    seen.add(k)
    return t in seen


def births(m, P, Q):
    """Interval births and their exterior multisets, from the sampled bits only."""
    result = {}
    for t in range(1, m):
        if connected(t, result):
            continue
        if t in P ^ Q:
            result[t] = ((t,), int(t in P)-int(t in Q))
            continue
        for s, (exterior, sign) in result.items():
            if (t-s in P) != (t in P):
                result[t] = (tuple(sorted((*exterior, t-s))), sign*(1 if t in P else -1))
                break
    return result


def local_stencil(col):
    """Minimum and maximum signed changes; one start when they coincide."""
    for t in range(1, len(col)-1):
        changes = [b-a for a, b in zip(col, col[t:])]
        for value in {min(changes), max(changes)}:
            yield t, changes.index(value)


def independent_rows(d, m, gamma, selected, steps):
    """Eliminate over the rationals using integer row operations, in step order.

    Use one formal word per chosen orbit.  The complementary word is its
    reverse.  The middle residue, when present, is palindromic.
    """
    variables = {}
    for _, _, r in selected:
        row = [(r, min(j, m-1-j) if 2*r == d else j) for j in range(m)]
        variables[r], variables[d-r] = row, row[::-1]
    basis = {}
    for t in steps:
        for triple in selected:
            u, _, r = triple
            for j in range(m-t):
                row = Counter()
                for i, start, scale in [(r, j, 1+abs(gamma[u])), (u, 0, -1)]:
                    if i in variables:
                        row[variables[i][start+t]] += scale
                        row[variables[i][start]] -= scale
                while any(row.values()):
                    pivot = min(k for k in row if row[k])
                    if pivot not in basis:
                        basis[pivot] = row
                        yield t, triple, j
                        break
                    other = basis[pivot]
                    a, b = row[pivot], other[pivot]
                    row = Counter({k: b*row[k]-a*other[k] for k in row.keys() | other.keys()})


def check(n, F, G):
    G, _, gamma, cols, varying = profile(n, F, G)
    d = len(gamma)
    m = n // d
    P, Q = ({j for j in range(1, m) if d*j in C} for C in (F, G))
    assert inventory(m, P) == inventory(m, Q)
    R = quotient(m, P, Q)
    steps = births(m, P, Q)
    for t, (exterior, sign) in steps.items():
        sums = {sum(c) for k in range(len(exterior)+1) for c in combinations(exterior, k)}
        assert len(sums) == 2**len(exterior) and max(sums) == t
        assert R[t][exterior] == (-1)**(len(exterior)-1)*sign
    for t in range(1, m):
        if R[t]:
            assert connected(t, [k for k in steps if k <= t])

    def changes(t):
        return any(col[t:] != col[:-t] for col in cols.values())

    first = next((k for k in steps if changes(k)), None)
    assert first == next((k for k in range(1, m) if R[k] and changes(k)), None)
    left, right = inventory(n, F), inventory(n, G)
    by_off = defaultdict(dict)
    for lam in left.keys() | right.keys():
        if left[lam] != right[lam]:
            off = tuple(x for x in lam if x % d)
            grid = tuple(x//d for x in lam if not x % d)
            by_off[off][grid] = left[lam] - right[lam]
    assert bool(first) == (left != right)
    paired = not any(len(off) == 2 for off in by_off)

    def gaps(t, triple, j):
        u, v, r = triple
        return tuple(sorted((u, v+d*j, n-r-d*(j+t))))

    count = 0
    witnesses = []
    for selected in product(*choices(gamma, varying)):
        count += 1
        probes = list(stencil(cols, gamma, selected, m))
        assert len(probes) <= m-2
        assert any(gaps(*probe) in by_off for probe in probes) == (left != right)
        pivots = list(independent_rows(d, m, gamma, selected, (t for t in steps if t <= m-2)))
        assert len(pivots) <= len(selected)*(m-gcd(m, *steps))
        assert all(2**len(steps[t][0]) <= m-1 for t, _, _ in pivots)
        detected = [t for t, triple, j in pivots
                    if steps[t][0] in by_off.get(gaps(t, triple, j), {})]
        assert min(detected, default=None) == first
        if paired:
            for triple in selected:
                col = cols[triple[2]]
                local = list(local_stencil(col))
                assert len(local) <= 2*m-4 < m*(m-1)//2
                if not any(gaps(t, triple, j) in by_off for t, j in local):
                    k = next((t for t in range(1, m) if R[t] and col[t:] != col[:-t]), None)
                    if k is not None:
                        assert 2*k >= m and len({b-a for a, b in zip(col, col[k:])}) == 1
        for t in range(first if first is not None else m):
            for triple in selected:
                assert all(gaps(t, triple, j) not in by_off for j in range(m-t))
        if first is None:
            continue
        assert first <= m-2
        exterior, sign = steps[first]
        for triple in selected:
            for j in range(m-first):
                off = gaps(first, triple, j)
                mu = prod(factorial(x) for x in Counter(off).values())
                observed = {a: mu*gamma[triple[1]]*(-1)**len(a)*value
                            for a, value in by_off.get(off, {}).items()}
                linear = contrast(cols, gamma, triple, first, j)
                expected = {a: -linear*value for a, value in R[first].items() if linear}
                assert observed == expected, (F, G, triple, first, j, observed, expected)
        t, triple, j = next(probe for probe in probes if probe[0] == first)
        off = gaps(t, triple, j)
        lam = tuple(sorted(off + tuple(d*x for x in exterior)))
        discrepancy = left[lam]-right[lam]
        assert abs(discrepancy) in (1, 2) and 2**len(exterior) <= m-1
        assert len(lam) <= 3 + (m-1).bit_length()-1
        assert discrepancy*prod(factorial(x) for x in Counter(off).values()) == (
            gamma[triple[1]] * sign * contrast(cols, gamma, triple, t, j))
        witnesses.append((t, j, lam, discrepancy))
    return count, paired, witnesses


def controls():
    # The chosen entry in the introduction, with a neutral pin.
    F, G = {1, 2, 5, 6, 11, 13}, {1, 2, 6, 10, 11, 13}
    assert (1, 0, (1, 2, 5, 7), 1) in check(15, F, G)[2]

    # A nonzero selector on an unsupported displacement in `sec:factors`.
    inner = {1, 6, 7, 8, 11}
    base = {i+j for i in inner for j in (0, 15, 30)}
    F, G = base | {15}, base | {30}
    _, p, gamma, cols, _ = profile(45, F, G)
    assert p == 15 and len(gamma) == 5
    assert contrast(cols, gamma, (2, 1, 3), 1, 1) == -2
    assert not quotient(9, {3}, {6})[1]
    assert inventory(45, F) == inventory(45, G)

    # Dropping the all-grid check as well would miss this sampled failure:
    # all columns are constant and there is no selected target.
    P, Q = {1, 4, 5, 6, 9}, {3, 4, 6, 7, 11}
    common = set(range(1, 36, 3))
    F, G = (common | {3*i for i in cuts} for cuts in (P, Q))
    _, _, gamma, _, varying = profile(36, F, G)
    assert len(gamma) == 3 and not varying and inventory(12, P) != inventory(12, Q)

    # Fixed stencils: a last row alone, or only displacements below half
    # the sample weight, can vanish on an unequal pair even with pair tests.
    for F, G, triple, expected in [
        ({1, 5, 6, 8, 11, 12, 16}, {1, 6, 8, 11, 12, 15, 16},
         (2, 1, 3), {(1, 0), (2, 0), (2, 1)}),
        ({1, 5, 6, 8, 9, 13, 14, 17}, {1, 5, 6, 9, 12, 13, 14, 17},
         (1, 1, 2), {(3, 0), (4, 0), (4, 1)}),
    ]:
        _, paired, witnesses = check(20, F, G)
        assert paired and witnesses
        G, _, gamma, _, varying = profile(20, F, G)
        d = len(gamma)
        (options,) = choices(gamma, varying)
        assert triple in options
        u, v, r = triple
        left, right = inventory(20, F), inventory(20, G)
        off = {tuple(i for i in k if i % d) for k in left.keys() | right.keys()
               if left[k] != right[k]}
        m = 20 // d
        hits = {(ell, j) for ell in range(m) for j in range(ell+1)
                if tuple(sorted((u, v+d*j, 20-r-d*ell))) in off}
        assert hits == expected
        assert all(ell < m-1 for ell, j in hits) or all(2*(ell-j) >= m for ell, j in hits)
    print('PASS all-grid, last-row and short-displacement negative controls')

    # The samples have equal inventories but are neither equal nor reversals.
    base = set(range(1, 36, 4)) | {18}
    F, G = base | {4, 12, 16, 28}, base | {8, 12, 20, 32}
    _, paired, witnesses = check(36, F, G)
    assert not paired and witnesses[0][:2] == (1, 3)
    lam = (2, 4, 4, 8, 18)
    assert inventory(36, F)[lam]-inventory(36, G)[lam] == 1
    print('PASS omitted paired count differs at', lam, 'pinned witness', witnesses[0])

    # Every switch preserves the columns; a nonswitch birth is essential.
    base = set(range(1, 36, 4)) | {2, 10, 14, 22, 26, 34}
    F, G = base | {4, 12, 32}, base | {4, 24, 32}
    _, paired, witnesses = check(36, F, G)
    assert paired and witnesses[0][0] == 4
    print('PASS nonswitch birth with two exterior parts:', witnesses[0])

    # Both signs, several orbits, and a genuine nonconstant-column equality.
    for a in (1, 5):
        base = {a, a+6, a+12, 2, 16, 9}
        assert check(18, base | {6}, base | {12})[2]
    base = {i+j for i in (3, 6, 7, 11) for j in (0, 12, 24)}
    assert check(36, base | {12}, base | {24}) == (1, True, [])


if __name__ == '__main__':
    pairs = selections = unequal = 0
    for n in range(1, 16):
        for F, G in candidates(n):
            count, _, witnesses = check(n, F, G)
            pairs += 1
            selections += count
            unequal += bool(witnesses)
    assert (pairs, selections, unequal) == (31, 43, 14)
    print('PASS sparse selectors through weight 15:', pairs, 'pairs,', selections, 'selections')
    controls()
    print('ALL PASS')
