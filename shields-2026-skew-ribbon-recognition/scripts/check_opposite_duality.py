"""Which half-turn-type operation pairs the numerator outside block of J with a denominator
outside block of the opposite finer: the half-turn J* (Lean `L.rotate`) or the antitranspose J^dagger
(Lean `L.anti`, paper `ph:transpose`)?

Exact, on every connected profile with at most 5 rows, row lengths <= 6.  Beta lists are the Lean
`Profile.xi`/`zeta`; `Profile.rotate` reverses both lists.  The antitranspose flags are the proved
`betaX_antitranspose_iff`/`betaY_antitranspose_iff` (X^dag = (0,N) \\ Y, Y^dag = (0,N) \\ X on (0,N)).
availableRows J v = (v,N) \\ X,  availableCols J v = (v,N) cap Y.
This compares the position sets only: it decides whether a position-wise duality can exist."""
import itertools

R = 6


def betas(r, g):
    n = len(r) - 1
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    xi = [zeta[i] + r[i] for i in range(n + 1)]
    return xi, zeta


def profiles(maxrows):
    for rows in range(1, maxrows + 1):
        for r in itertools.product(range(1, R + 1), repeat=rows):
            ranges = [range(0, min(r[j], r[j + 1])) for j in range(rows - 1)]
            for g in itertools.product(*ranges):
                yield list(r), list(g)


def avail(X, Y, N, v):
    rows = {i for i in range(v + 1, N) if i not in X}
    cols = {j for j in range(v + 1, N) if j in Y}
    return rows, cols


count = anti_ok = rot_pos_match = rot_card_mismatch = 0
for r, g in profiles(5):
    xi, zeta = betas(r, g)
    N = xi[0]
    X, Y = set(xi), set(zeta)
    # rotation: reverse both lists
    xr, zr = betas(r[::-1], g[::-1])
    Xr, Yr = set(xr), set(zr)
    assert Xr == {N - y for y in Y} and Yr == {N - x for x in X}, (r, g)
    for v in range(0, N):
        count += 1
        P, G = avail(X, Y, N, v)
        # antitranspose flags on (0,N)
        Xa = {k for k in range(1, N) if k not in Y}
        Ya = {k for k in range(1, N) if k not in X}
        Pa, Ga = avail(Xa, Ya, N, v)
        assert P == Ga and G == Pa
        anti_ok += 1
        Pr, Gr = avail(Xr, Yr, N, v)
        if len(P) != len(Gr):
            rot_card_mismatch += 1
        if P == Gr:
            rot_pos_match += 1
print("cases", count)
print("anti: numerator positions of J == denominator positions of J^dagger, and conversely:", anti_ok == count)
print("rotate: |numerator positions of J| != |denominator positions of J*| in", rot_card_mismatch, "cases")
print("rotate: position sets equal in", rot_pos_match, "cases")
assert anti_ok == count and rot_card_mismatch > 0
print("PASS")
