"""Satisfiability of the flag-level conclusion of the all-live mixed native data.

When every interior head of a mixed (c) mate is live, the mate's live component has closed flags
`(X, Y)` (rows `X`, columns `Y`, `|X| = |Y| = r + 1`) on the band `[0, w]` with the profile of a
legal mark: `0 not in X`, `0 in Y`, `w in X`, `w not in Y`, positive height `#(Y <= k) - #(X <= k)`
on `0 <= k < w`, and height one at `k = 0` and `k = w - 1`.  The deleting cap of the mate omits column
zero and one row `s'` of `X`; the candidate zero is `X' = {t'} + (X - {s'})` with `t' not in X` and
`0 <= t' < s' <= w`, and the keeping cap has all rows of the reflection of `Y` and the column
`u = w - t'` in place of column zero of the reflection of `X`.

For every such `(X, Y, s', t')` and every width `1 <= w <= 6` the script asserts exactly:

 (a) the contacts are consistent: `0 in reflect(X)` (from `w in X`), `u not in reflect(X)` (from
     `t' not in X`) and `u > 0` (from `t' < s' <= w`), so the keeping cap is a legal column
     replacement of the reflection of `X`;
 (b) the paired cap weight identity
     `wt(L, I) + wt(R, C) = wt(X, Y) + wt(reflect Y, reflect X) - (s' - t') - w`, with `L = X' - {t'}`,
     `I = Y - {0}`, `R = reflect(Y)`, `C = (reflect(X) - {0}) + {u}`, and `wt(P, Q) = sum P - sum Q`;
 (c) both caps have nonnegative height at every position, and the caps have the ranks `r` and
     `r + 1`;
 (d) the number of solutions is exactly 1, 4, 17, 72, 303, 1268 for `w = 1, ..., 6`, so the
     conclusion is satisfiable at every width and not only at the smallest.

This is a check of the flag-level conclusion only.  It does not test the chart-level hypotheses (the
two-heads residue data and the word facts of a pin) from which that conclusion is derived, and it
reads no Lean data.  Paper sections: `rs:two-mixed-tails`, `subsec:two-mixed-tails-e50` (every head
live, one pole fixes the literal native data), `subsec:one-mixed-tail-e48` (rank calibration
`2r - 1`, `s' - t' = s - t`).
"""
from itertools import combinations

EXPECTED = {1: 1, 2: 4, 3: 17, 4: 72, 5: 303, 6: 1268}


def height(X, Y, k):
    return sum(1 for y in Y if y <= k) - sum(1 for x in X if x <= k)


def wt(X, Y):
    return sum(X) - sum(Y)


def is_profile(X, Y, w):
    if len(X) != len(Y):
        return False
    if 0 in X or 0 not in Y or w not in X or w in Y:
        return False
    if any(height(X, Y, k) <= 0 for k in range(0, w)):
        return False
    return height(X, Y, 0) == 1 and height(X, Y, w - 1) == 1


def count_solutions(w):
    pts = range(0, w + 1)
    found = 0
    for r in range(0, w + 1):
        for X in combinations(pts, r + 1):
            for Y in combinations(pts, r + 1):
                X, Y = set(X), set(Y)
                if not is_profile(X, Y, w):
                    continue
                refX = {w - x for x in X}
                refY = {w - y for y in Y}
                for s1 in X:
                    for t1 in pts:
                        if t1 in X or not (0 <= t1 < s1 <= w):
                            continue
                        Xp = (X - {s1}) | {t1}
                        L, I = Xp - {t1}, Y - {0}
                        u = w - t1
                        assert 0 in refX and u not in refX and u > 0
                        R, C = refY, (refX - {0}) | {u}
                        lhs = wt(L, I) + wt(R, C)
                        rhs = wt(X, Y) + wt(refY, refX) - (s1 - t1) - w
                        assert lhs == rhs, (X, Y, s1, t1, lhs, rhs)
                        for k in range(-1, w + 2):
                            assert height(L, I, k) >= 0
                            assert height(R, C, k) >= 0
                        assert len(L) == len(X) - 1 and len(I) == len(Y) - 1
                        assert len(R) == len(X) and len(C) == len(Y)
                        found += 1
    return found


for w, expected in EXPECTED.items():
    got = count_solutions(w)
    assert got == expected, (w, got, expected)
    print(f"w = {w}: {got} solutions")
print("PASS")
