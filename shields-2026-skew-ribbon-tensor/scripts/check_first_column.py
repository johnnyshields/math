r"""Paper section `app:first-column` (Recognition from the first columns).

Check `thm:first-column` on integer inventories for every choice of
representatives and pins.  Independently evaluate `lem:prefix` at two
integer specializations.  Detection uses the counts, not the evaluations.
"""

from itertools import product
from math import factorial, prod
from collections import Counter

from check_pinned_test import candidates, choices, inventory, profile, reverse


def solve(mask, rhs, h):
    ans = []
    for i, bit in enumerate(mask):
        ans.append(bit * (rhs[i] + sum(ans[j] * h[i - j] for j in range(i))))
    return ans


def multiply(a, b):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(len(a))]


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def check(n, F, G):
    G, _, gamma, cols, varying = profile(n, F, G)
    d = len(gamma)
    m = n // d
    grid = lambda C: {j for j in range(1, m) if j * d in C}
    if inventory(m, grid(F)) != inventory(m, grid(G)):
        return 0, 0
    counts = inventory(n, F)
    counts.subtract(inventory(n, G))
    delta = {lam: x for lam, x in counts.items() if x}
    assert all(len(x) >= 4 for x in delta)
    all_tests = 0
    for selection in product(*choices(gamma, varying)):
        detected = False
        for u, v, r in selection:
            entries = []
            for lam, value in delta.items():
                off = tuple(i for i in lam if i % d)
                if len(off) != 3:
                    continue
                k = sum(i // d for i in lam if not i % d)
                if off != tuple(sorted((u, v, n - r - d * k))):
                    continue
                assert 1 <= k < m
                mu = prod(factorial(c) for c in Counter(off).values())
                entries.append((k, mu * gamma[v] * value, tuple(i // d for i in lam if not i % d)))
            detected |= bool(entries)
            for seed in [1, 3]:
                h = [0] + [seed * i * i + i + 1 for i in range(1, m)]
                X = lambda rhs: solve([1] * m, rhs, h)

                def prefix(C):
                    return solve(
                        [1] + [int(i * d in C) for i in range(1, m)], [1] + [0] * (m - 1), h
                    )

                direct, other = F, reverse(n, G)
                if gamma[v] < 0:
                    direct, other = other, direct
                U, V, W, Z = map(prefix, [direct, reverse(n, other), other, reverse(n, direct)])
                assert multiply(U, Z) == multiply(V, W)
                A = (0,) * m if gamma[u] else cols[u]
                B = cols[r]

                def phi(T):
                    return solve(B, add(X(T), solve(A, T, h)), h)

                def psi(T):
                    a = solve(A, T, h)
                    return add(X(a), solve(B, a, h))

                def both(L, R):
                    return add(multiply(phi(L), R), multiply(L, psi(R)))

                response = [(a - b) * (1 + abs(gamma[u])) for a, b in zip(both(U, Z), both(V, W))]
                observed = [0] * m
                for k, value, grid_parts in entries:
                    observed[k] += value * prod(h[i] for i in grid_parts)
                assert response == observed, (n, F, G, selection, response, observed)
        assert bool(delta) == detected, (n, F, G, selection)
        all_tests += 1
    return all_tests, int(bool(delta))


if __name__ == '__main__':
    pairs = selections = unequal = 0
    for n in range(1, 16):
        for F, G in candidates(n):
            count, diff = check(n, F, G)
            pairs += 1
            selections += count
            unequal += diff
    assert (pairs, selections, unequal) == (31, 43, 14)
    print(
        'PASS through weight 15', pairs, 'pairs', selections, 'selections', unequal, 'unequal pairs'
    )
    for d in [4, 5]:
        for i in (1, d - 1):
            base = set(range(i, 9 * d, d)) | {4 * d + 2, 5 * d - 2}
            ct, diff = check(
                9 * d, base | {d, 3 * d, 4 * d, 7 * d}, base | {2 * d, 3 * d, 5 * d, 8 * d}
            )
            assert ct == d - 3 and diff
    print('PASS both signs with unequal quotient responses')
    # A nonswitch birth is needed even though all switches preserve the column.
    base = set(range(1, 36, 4)) | {2, 10, 14, 22, 26, 34}
    assert check(36, base | {4, 12, 32}, base | {4, 24, 32}) == (1, 1)
    base = set(range(1, 36, 4)) | {18}
    F, G = base | {4, 12, 16, 28}, base | {8, 12, 20, 32}
    left, right = inventory(36, F), inventory(36, G)
    assert (left[1, 1, 4, 12, 18], right[1, 1, 4, 12, 18]) == (6, 3)
    for counts in (left, right):
        assert not any(
            tuple(i for i in lam if i % 4) in ((1, 1, 30), (1, 1, 26), (1, 1, 22)) for lam in counts
        )
    assert left[1, 4, 13, 18] - right[1, 4, 13, 18] == 2
    assert check(36, F, G) == (1, 1)
    print('PASS later first-column term needed, and nonswitch shift')
    for a in (1, 5):
        base = set(range(a, 18, 6)) | {2, 16, 9}
        assert check(18, base | {6}, base | {12})[1]
    base = {i + j for i in (3, 6, 7, 11) for j in (0, 12, 24)}
    assert check(36, base | {12}, base | {24}) == (1, 0)
    print('PASS multiple orbits and nonconstant equality')
    print('ALL PASS')
