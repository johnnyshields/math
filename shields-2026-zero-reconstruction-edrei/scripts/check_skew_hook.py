#!/usr/bin/env python3
"""The skew-hook estimate behind the oscillation claim of thm:transfer.

`thm:transfer` asserts that the exterior transfer block

    K_{n,k} = E_n T_{n,k}^{-1} E_n,     Khat = K_{n,k}[{0..m-1}, {k..n-1}],

is oscillatory on a strict rank-k stratum with k < R.  Total nonnegativity and
nonsingularity are determinantal and hold; the Gantmacher-Krein criterion needs
one more thing, positivity on the first sub- and super-diagonals.  Because

    Khat[u,v] * det T_{n,k} = M(v, k+u) := det T_{n,k}[rows != v | cols != k+u],

that reduces to strict positivity of a deleted-row/deleted-column minor of the
Toeplitz window at adjacent index pairs.  This script settles what that minor is,
which identity expands it, and exactly when it is positive.

Conventions.  d_r = [t^r] f(t) plays the role of h_r, so `jacobiTrudi d lam =
det[d_{lam_i - i + j}]` is the straight test at shape lam, the alphabet has
b = #beta even variables and a = #alpha odd ones, and Delta_{n,k} = jacobiTrudi d
(k^n).

Sections.

  1.  The shape.  M(v,c) is the skew test at lam = ((k+1)^v, k^{n-1-v}) against
      mu = (1^c), a single *column*; equivalently the Pieri sum over nu obtained
      from lam by deleting a vertical strip of size c.

  2.  The criterion.  s_nu(f) > 0 exactly when nu_{b+1} <= a (the hook law), so
      M(v,c) > 0 exactly when some vertical-strip complement of lam of size c
      fits in the (b|a) hook.  The diagonal-entry criterion one might expect from
      the theory of nonsingular totally nonnegative matrices is *false* here, and
      an explicit counterexample is recorded.

  3.  The branching identity that expands the minor without Littlewood-Richardson
      coefficients, in the two forms a formalization needs: adding one odd
      variable is a Cauchy-Binet product against a bidiagonal factor on one side,
      and row multilinearity on the other.

  4.  The estimate itself.  `symbolWindow` is the *transposed* window [d_{k+i-j}],
      so the minor `hhook` names is M(k+u, v) in the orientation of section 1: its
      skew shape is lam = ((k+1)^{k+u}, k^{N-k-u}) against mu = (1^v), and its
      witness is nu = ((k+1)^{k+u-v}, k^{N-k-u+v}).  Adjacency with k >= 1 gives
      v <= k+u, which is what keeps the witness a partition, and bounds its
      parameter k+u-v by k+1.  Scope is a strict rank-k stratum -- k a surviving
      rank, so k <= a -- together with k < R = max(a,b).  The obvious dominating
      shape, the rectangle ((k+1)^N), is *not* available: it vanishes inside the
      scope.  The dominating shape is ((k+1)^{k+1}, k^{N-k-1}).

  5.  Scope: k = 0 fails and k > R fails; adjacency is essential, a pair past
      k+u-v = k+1 vanishing in scope, and at k = R even an adjacent pair does.

  6.  Pieri for multiplication by d_1, the identity `ShapeMonotone` runs on, with
      the empty-last-row hypothesis shown load-bearing; then the rectangle
      ((k+1)^N) carrying the whole staircase family downward by monotonicity, and
      the one stratum where it vanishes -- k = a < b with s > b, where the estimate
      is nonetheless true, so the gap is in this route and not in the theorem.

All arithmetic is exact over the rationals; determinants are Bareiss.
"""

from itertools import combinations, product

import sympy as sp

# ---------------------------------------------------------------------------
# symbols, windows, straight and skew tests
# ---------------------------------------------------------------------------


def coeffs_rational(alphas, betas, nmax):
    """[t^r] prod(1 + a t) / prod(1 - b t) for r = 0..nmax, exactly."""
    t = sp.Symbol("t")
    num = sp.prod([1 + sp.Rational(a) * t for a in alphas]) if alphas else sp.Integer(1)
    den = sp.prod([1 - sp.Rational(b) * t for b in betas]) if betas else sp.Integer(1)
    ser = sp.series(num / den, t, 0, nmax + 1).removeO()
    poly = sp.Poly(sp.expand(ser), t)
    return [sp.Rational(poly.coeff_monomial(t**r)) for r in range(nmax + 1)]


def d_at(d, r):
    """d_r extended by zero outside the computed range."""
    if r < 0 or r >= len(d):
        return sp.Integer(0)
    return d[r]


def det_exact(mat):
    if mat.rows == 0:
        return sp.Integer(1)
    return sp.expand(mat.det(method="bareiss"))


def jacobi_trudi(d, lam):
    """det[d_{lam_i - i + j}], the straight test at shape lam."""
    p = len(lam)
    return det_exact(sp.Matrix(p, p, lambda i, j: d_at(d, lam[i] - i + j)))


def skew_jacobi_trudi(d, lam, mu):
    """det[d_{lam_i - mu_j - i + j}], the skew test."""
    p = len(lam)
    mu = list(mu) + [0] * (p - len(mu))
    return det_exact(sp.Matrix(p, p, lambda i, j: d_at(d, lam[i] - mu[j] - i + j)))


def toeplitz_window(d, k, n):
    """T_{n,k} = [d_{k + j - i}]."""
    return sp.Matrix(n, n, lambda i, j: d_at(d, k + j - i))


def deleted_minor(d, k, n, v, c):
    """M(v,c) = det T_{n,k} with row v and column c removed."""
    rows = [i for i in range(n) if i != v]
    cols = [j for j in range(n) if j != c]
    return det_exact(
        sp.Matrix(len(rows), len(cols), lambda a, b: d_at(d, k + cols[b] - rows[a]))
    )


def minor_shape(n, k, v, c):
    """The pair (lam, mu) the deleted minor is the skew test of."""
    return [k + 1] * v + [k] * (n - 1 - v), [1] * c


# ---------------------------------------------------------------------------
# vertical strips and the Pieri sum
# ---------------------------------------------------------------------------


def is_partition(lam):
    return all(lam[i] >= lam[i + 1] for i in range(len(lam) - 1)) and all(
        x >= 0 for x in lam
    )


def vertical_strip_subshapes(lam, size):
    """All nu = lam - eps with eps in {0,1}^len(lam), sum eps = size, nu a
    partition -- i.e. lam/nu a vertical strip of the given size."""
    out = []
    for eps in product((0, 1), repeat=len(lam)):
        if sum(eps) != size:
            continue
        nu = [lam[i] - eps[i] for i in range(len(lam))]
        if is_partition(nu):
            out.append(nu)
    return out


def pieri_sum(d, lam, size):
    return sp.expand(sum(jacobi_trudi(d, nu) for nu in vertical_strip_subshapes(lam, size)))


def in_hook(nu, a, b):
    """The hook law: s_nu is nonzero at b even and a odd variables iff nu_{b+1} <= a."""
    return (nu[b] if b < len(nu) else 0) <= a


# ---------------------------------------------------------------------------
# a supply of test symbols
# ---------------------------------------------------------------------------

SYMBOLS = [
    ([2], []),
    ([1, 3], []),
    ([1, 2, 5], []),
    ([sp.Rational(1, 2), 3, 2, 1], []),
    ([], [2]),
    ([], [1, 3]),
    ([3], [2]),
    ([1, 2], [3]),
    ([2], [1, 5]),
    ([1, sp.Rational(3, 2)], [2, sp.Rational(1, 3)]),
    ([1, 2, 3], [1]),
]

failures = []


def note(msg):
    failures.append(msg)
    print("  FAIL " + msg)


# ---------------------------------------------------------------------------
# 1.  The minor is the skew test at ((k+1)^v, k^{n-1-v}) / (1^c)
# ---------------------------------------------------------------------------

print("=" * 72)
print("1. M(v,c) = skew test at lam = ((k+1)^v, k^{n-1-v}) against mu = (1^c)")
print("=" * 72)

checked = 0
for alphas, betas in SYMBOLS[:6]:
    for n in range(2, 6):
        d = coeffs_rational(alphas, betas, n + 5)
        for k in range(0, min(4, n) + 1):
            for v in range(n):
                for c in range(n):
                    lam, mu = minor_shape(n, k, v, c)
                    lhs = deleted_minor(d, k, n, v, c)
                    checked += 1
                    if sp.simplify(lhs - skew_jacobi_trudi(d, lam, mu)) != 0:
                        note(f"shape: a={alphas} b={betas} n={n} k={k} v={v} c={c}")
                    if sp.simplify(lhs - pieri_sum(d, lam, c)) != 0:
                        note(f"Pieri: a={alphas} b={betas} n={n} k={k} v={v} c={c}")
print(f"  {checked} minors matched both the skew test and its Pieri sum")
assert not failures, failures[:5]

# ---------------------------------------------------------------------------
# 2.  The hook law, and the exact positivity criterion it gives
# ---------------------------------------------------------------------------

print()
print("=" * 72)
print("2. the hook law, and what it says about M(v,c)")
print("=" * 72)

tested = 0
for alphas, betas in SYMBOLS:
    a, b = len(alphas), len(betas)
    d = coeffs_rational(alphas, betas, 14)
    for length in range(1, 5):
        for parts in product(range(0, 5), repeat=length):
            nu = list(parts)
            if not is_partition(nu):
                continue
            val = jacobi_trudi(d, nu)
            tested += 1
            if val < 0:
                note(f"negative straight test a={alphas} b={betas} nu={nu}: {val}")
            if (val > 0) != in_hook(nu, a, b):
                note(f"hook law a={alphas} b={betas} nu={nu}: s_nu={val}")
print(f"  {tested} straight tests: s_nu > 0 exactly when nu_(b+1) <= a")
assert not failures, failures[:5]

tested = agree = 0
for alphas, betas in SYMBOLS:
    a, b = len(alphas), len(betas)
    for n in range(2, 7):
        d = coeffs_rational(alphas, betas, n + 5)
        for k in range(0, min(5, n) + 1):
            if det_exact(toeplitz_window(d, k, n)) == 0:
                continue  # not a strict stratum
            for v in range(n):
                for c in range(n):
                    lam, _ = minor_shape(n, k, v, c)
                    m = deleted_minor(d, k, n, v, c)
                    if m < 0:
                        note(f"negative minor a={alphas} b={betas} n={n} k={k} v={v} c={c}")
                    pred = any(
                        in_hook(nu, a, b) for nu in vertical_strip_subshapes(lam, c)
                    )
                    tested += 1
                    if (m > 0) == pred:
                        agree += 1
                    else:
                        note(
                            f"criterion a={alphas} b={betas} n={n} k={k} v={v} c={c}: "
                            f"minor={m}, some-nu-in-hook={pred}"
                        )
print(f"  {agree}/{tested} deleted minors on strict strata: positive iff some nu fits the hook")
assert not failures, failures[:5]

# The diagonal-entry criterion for minors of a nonsingular totally nonnegative
# matrix -- "positive iff every a_{r_i,c_i} is positive" -- is FALSE for these
# windows, so it is not a route to the estimate.
d = coeffs_rational([3], [2], 8)
W = toeplitz_window(d, 1, 3)
assert det_exact(W) != 0, W
m = deleted_minor(d, 1, 3, 2, 0)
diag = [d_at(d, 1 + [1, 2][i] - [0, 1][i]) for i in range(2)]
assert all(x > 0 for x in diag) and m == 0, (diag, m)
print(f"  counterexample to the diagonal criterion: f=(1+3t)/(1-2t), n=3, k=1,")
print(f"    v=2, c=0: diagonal entries {diag} both positive, minor {m}")

# ---------------------------------------------------------------------------
# 3.  The branching identity, in the two forms a formalization uses
# ---------------------------------------------------------------------------

print()
print("=" * 72)
print("3. adding one odd variable: Cauchy-Binet on one side, multilinearity on the other")
print("=" * 72)


def shifted_sum(d, w):
    """The coefficient sequence of f(t)(1 + w t): d_m + w d_{m-1}."""
    return [d_at(d, m) + w * d_at(d, m - 1) for m in range(len(d) + 1)]


w = sp.Symbol("w")
tested = 0
for alphas, betas in SYMBOLS[:7]:
    d = coeffs_rational(alphas, betas, 12)
    dw = shifted_sum(d, w)
    for length in range(1, 5):
        for parts in product(range(0, 4), repeat=length):
            lam = list(parts)
            if not is_partition(lam) or lam[0] == 0:
                continue
            lhs = sp.expand(jacobi_trudi(dw, lam))
            # (a) row multilinearity: sum over eps in {0,1}^p of w^|eps| s_{lam-eps},
            #     the non-partition choices contributing zero through equal rows
            rhs_a = sp.expand(
                sum(
                    w ** sum(eps) * jacobi_trudi(d, [lam[i] - eps[i] for i in range(length)])
                    for eps in product((0, 1), repeat=length)
                )
            )
            # (b) the same polynomial read off the skew tests against (1^c)
            rhs_b = sp.expand(
                sum(w**c * skew_jacobi_trudi(d, lam, [1] * c) for c in range(length + 1))
            )
            tested += 1
            if sp.simplify(lhs - rhs_a) != 0:
                note(f"multilinearity a={alphas} b={betas} lam={lam}")
            if sp.simplify(lhs - rhs_b) != 0:
                note(f"Cauchy-Binet a={alphas} b={betas} lam={lam}")
print(f"  {tested} shapes: jacobiTrudi(d + w.shift d) equals both expansions")
assert not failures, failures[:5]

# The Cauchy-Binet factorization made explicit.  Write the straight-test matrix
# of f(t)(1 + w t) as D * N, where D is the p x (p+1) staircase array of d on the
# column range x = -1 .. p-1 and N is (p+1) x p with w on the diagonal and 1 on
# the subdiagonal.  Then det D with column x = c-1 deleted is the skew test
# against (1^c), and det N with the matching row deleted is exactly w^c, so
# Cauchy-Binet reads off the whole expansion in one step.
for p in range(1, 6):
    N = sp.Matrix(p + 1, p, lambda x, bb: (w if x == bb else (1 if x == bb + 1 else 0)))
    for c in range(p + 1):
        keep = [x for x in range(p + 1) if x != c]
        assert sp.expand(det_exact(N[keep, :]) - w**c) == 0, (p, c)
print("  the bidiagonal factor's row-c-deleted minors are exactly w^c")

for alphas, betas in SYMBOLS[:4]:
    d = coeffs_rational(alphas, betas, 12)
    dw = shifted_sum(d, w)
    for length in range(1, 5):
        for parts in product(range(1, 4), repeat=length):
            lam = list(parts)
            if not is_partition(lam):
                continue
            D = sp.Matrix(length, length + 1, lambda i, x: d_at(d, lam[i] - i + x - 1))
            N = sp.Matrix(
                length + 1, length, lambda x, bb: (w if x == bb else (1 if x == bb + 1 else 0))
            )
            assert sp.expand(det_exact(D * N) - jacobi_trudi(dw, lam)) == 0, lam
            for c in range(length + 1):
                keep = [x for x in range(length + 1) if x != c]
                lhs = det_exact(D[:, keep])
                rhs = skew_jacobi_trudi(d, lam, [1] * c) if c <= length else 0
                assert sp.expand(lhs - rhs) == 0, (lam, c)
print("  D * N is the straight test of f(t)(1+wt), and D's deleted-column minors are the skew tests")

# ---------------------------------------------------------------------------
# 4.  The estimate: adjacent pairs, 1 <= k < R, strict stratum
# ---------------------------------------------------------------------------

print()
print("=" * 72)
print("4. hhook: adjacent pairs are strictly positive for 1 <= k < R")
print("=" * 72)


# The minor `hhook` names is the one of the *transposed* window [d_{k+i-j}], which
# `EdreiRecon.DualJacobiTrudi.symbolWindow` is: rows omit v, columns omit k+u there,
# which is M(k+u, v) in the orientation above.  So the shape parameters swap, the
# skew shape is lam = ((k+1)^{k+u}, k^{N-k-u}) against mu = (1^v), and the witness
# clears the *bottom* v rows of the (k+1)-run rather than all of them.


def witness(N, k, vp, cp):
    """nu = ((k+1)^{vp-cp}, k^{N-vp+cp}): remove one box from each of the bottom cp
    rows of the (k+1)-run of lam = ((k+1)^vp, k^{N-vp}).  Needs cp <= vp <= N."""
    return [k + 1] * (vp - cp) + [k] * (N - vp + cp)


tested = 0
for alphas, betas in SYMBOLS:
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    for n in range(2, 7):
        N = n - 1
        d = coeffs_rational(alphas, betas, n + 5)
        for k in range(1, min(a, Rk - 1, n - 1) + 1):
            m_dim = n - k
            if det_exact(toeplitz_window(d, k, n)) <= 0:
                continue
            for u in range(m_dim):
                for v in range(m_dim):
                    if abs(u - v) != 1:
                        continue
                    vp, cp = k + u, v
                    val = deleted_minor(d, k, n, vp, cp)
                    tested += 1
                    if val <= 0:
                        note(f"hhook a={alphas} b={betas} n={n} k={k} u={u} v={v}: {val}")
                    lam, _ = minor_shape(n, k, vp, cp)
                    nu = witness(N, k, vp, cp)
                    # the witness is a legitimate vertical-strip complement ...
                    if nu not in vertical_strip_subshapes(lam, cp):
                        note(f"witness not a strip: n={n} k={k} vp={vp} cp={cp} nu={nu}")
                    # ... it sits inside the rectangle ((k+1)^N) ...
                    if any(x > k + 1 for x in nu):
                        note(f"witness too big: n={n} k={k} vp={vp} cp={cp}")
                    # ... and it carries the positivity on its own.
                    if jacobi_trudi(d, nu) <= 0:
                        note(f"witness test not positive: a={alphas} b={betas} n={n} nu={nu}")
print(f"  {tested} adjacent-pair minors, all strictly positive, all with the witness working")
assert not failures, failures[:5]

bad = [
    (k, u, v)
    for k in range(1, 7)
    for u in range(0, 7)
    for v in range(0, 7)
    if abs(u - v) == 1 and v > k + u
]
assert not bad, bad
print("  adjacency with k >= 1 forces v <= k+u, which is what puts the witness in range")

# Every witness is one of the staircases W_j = ((k+1)^j, k^{N-j}) interpolating
# between the rectangles Delta_{N,k} = W_0 and Delta_{N,k+1} = W_N, and the whole
# family is the coefficient sequence of Delta_{N,k+1} for the symbol f(t)(1+wt).
# Adjacency uses only j = k+u-v, which is k-1 or k+1, so only j <= k+1 is needed --
# and that is sharp: the top rectangle W_N can vanish in scope, so it is *not* a
# dominating shape.  The dominating shape is W_{k+1} itself.
tested = 0
top_vanishes = None
for alphas, betas in SYMBOLS:
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    for n in range(2, 7):
        N = n - 1
        d = coeffs_rational(alphas, betas, n + 6)
        dw = shifted_sum(d, w)
        for k in range(1, min(a, Rk - 1, n - 1) + 1):
            if det_exact(toeplitz_window(d, k, n)) <= 0:
                continue
            Wj = [jacobi_trudi(d, [k + 1] * j + [k] * (N - j)) for j in range(N + 1)]
            assert Wj[0] == jacobi_trudi(d, [k] * N)
            assert Wj[N] == jacobi_trudi(d, [k + 1] * N)
            # the w-expansion collects the whole family
            if N >= 1:
                lhs = sp.expand(jacobi_trudi(dw, [k + 1] * N))
                rhs = sp.expand(sum(w ** (N - j) * Wj[j] for j in range(N + 1)))
                if sp.simplify(lhs - rhs) != 0:
                    note(f"staircase expansion a={alphas} b={betas} n={n} k={k}")
            # in scope, every staircase up to j = k+1 is positive
            for j in range(0, min(k + 1, N) + 1):
                tested += 1
                if Wj[j] <= 0:
                    note(f"staircase a={alphas} b={betas} n={n} k={k} j={j}: {Wj[j]}")
            if Wj[N] == 0:
                top_vanishes = (alphas, betas, n, k)
# Shape monotonicity of positivity, the hypothesis the Lean names to collapse the
# family to its largest member: for partitions nu contained in lam, a positive test
# at lam forces one at nu.  Both shapes must be partitions -- nu = (-1,...) against
# lam = (0,...) has s_lam = 1 and s_nu = d_{-1} = 0, which is why the Lean statement
# quantifies over N-valued antitone shapes.
mono_tested = 0
for alphas, betas in SYMBOLS:
    a, b = len(alphas), len(betas)
    d = coeffs_rational(alphas, betas, 14)
    for length in range(1, 4):
        for parts in product(range(0, 4), repeat=length):
            lam = list(parts)
            if not is_partition(lam) or jacobi_trudi(d, lam) <= 0:
                continue
            for parts2 in product(range(0, 4), repeat=length):
                nu = list(parts2)
                if not is_partition(nu) or any(nu[i] > lam[i] for i in range(length)):
                    continue
                mono_tested += 1
                if jacobi_trudi(d, nu) <= 0:
                    note(f"monotonicity a={alphas} b={betas} lam={lam} nu={nu}")
print(f"  {mono_tested} contained partition pairs: positivity is inherited downward")
assert not failures, failures[:5]

# and the unrestricted form really is false
d0 = coeffs_rational([2], [], 6)
assert jacobi_trudi(d0, [0]) == 1 and d_at(d0, -1) == 0
print("  the unrestricted form is false: nu = (-1) against lam = (0) gives 0 against 1")

print(f"  {tested} staircases with j <= k+1, all positive in scope")
assert not failures, failures[:5]
assert top_vanishes is not None, "expected the top rectangle to vanish somewhere in scope"
al, be, n, k = top_vanishes
print(f"  but the top rectangle Delta_(N,k+1) vanishes in scope at a={al} b={be} n={n} k={k},")
print("    so W_N is not a dominating shape; W_(k+1) is, and every j <= k+1 sits inside it")
for k in range(1, 7):
    for u in range(0, 7):
        for v in range(0, 7):
            if abs(u - v) == 1 and v <= k + u:
                assert k + u - v <= k + 1, (k, u, v)
print("  adjacency bounds the witness parameter k+u-v by k+1")

# ---------------------------------------------------------------------------
# 5.  Scope: every hypothesis bites
# ---------------------------------------------------------------------------

print()
print("=" * 72)
print("5. scope of the estimate")
print("=" * 72)

# (a) k = 0: the sub-diagonal minors vanish, so Khat is not oscillatory there.
d = coeffs_rational([2], [], 8)
n = 5
zero_at_k0 = [deleted_minor(d, 0, n, v, u) for u in range(n) for v in range(n) if u == v + 1]
assert all(z == 0 for z in zero_at_k0), zero_at_k0
print(f"  k=0, f=1+2t, n=5: all {len(zero_at_k0)} sub-diagonal minors vanish")

# (b) k > R: what fails is the strict stratum itself, not the individual minors.
#     Delta_{n,k} = 0 as soon as n > b, so the hypothesis det W > 0 is unavailable
#     -- and some deleted minors of the block are nonetheless positive there, so
#     "k > R kills the block" would be the wrong reason.
alphas, betas = [1, 3], []
Rk = len(alphas) + len(betas)
d = coeffs_rational(alphas, betas, 10)
assert d_at(d, Rk) > 0 and d_at(d, Rk + 1) == 0, (d, Rk)
n, k = 5, Rk + 1
assert det_exact(toeplitz_window(d, k, n)) == 0
survivors = [
    (u, v, deleted_minor(d, k, n, v, k + u)) for u in range(n - k) for v in range(n - k)
]
assert any(m > 0 for _, _, m in survivors), survivors
print(f"  k=R+1={k}, n={n}: Delta_(n,k) = 0, so the stratum is not strict --")
print(f"    but {sum(1 for _, _, m in survivors if m > 0)} of {len(survivors)} block minors")
print("    are still positive, so the stratum is the operative hypothesis, not d_k")

# (c) Adjacency is essential, and the bound it supplies is sharp.  In scope a pair
#     with k+u-v > k+1 can vanish: the witness then keeps more than k+1 rows of
#     length k+1, and nu_(b+1) = k+1 exceeds a.  Adjacency bounds k+u-v by k+1,
#     which is exactly the range section 4 verified.
found = None
for alphas, betas in SYMBOLS:
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    for n in range(3, 7):
        d = coeffs_rational(alphas, betas, n + 5)
        for k in range(1, min(a, Rk - 1, n - 1) + 1):
            if det_exact(toeplitz_window(d, k, n)) <= 0:
                continue
            for u in range(n - k):
                for v in range(n - k):
                    if k + u - v <= k + 1:
                        continue
                    if deleted_minor(d, k, n, k + u, v) == 0:
                        found = (alphas, betas, n, k, u, v)
                        break
                if found:
                    break
            if found:
                break
        if found:
            break
    if found:
        break
assert found is not None, "expected a vanishing non-adjacent pair in scope"
al, be, n, k, u, v = found
print(f"  in scope, a pair past the adjacency bound vanishes: a={al} b={be} n={n} k={k}")
print(f"    u={u} v={v}, k+u-v = {k + u - v} > k+1 = {k + 1}, minor = 0")

# (d) And at k = R even adjacent pairs fail, so k < R is not decoration either.
found = None
for alphas, betas in SYMBOLS:
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    for n in range(3, 7):
        d = coeffs_rational(alphas, betas, n + 5)
        for k in range(1, min(a, n - 1) + 1):
            if k < Rk or det_exact(toeplitz_window(d, k, n)) <= 0:
                continue
            for u in range(n - k):
                for v in range(n - k):
                    if abs(u - v) != 1:
                        continue
                    if deleted_minor(d, k, n, k + u, v) == 0:
                        found = (alphas, betas, n, k, u, v)
                        break
                if found:
                    break
            if found:
                break
        if found:
            break
    if found:
        break
assert found is not None, "expected an adjacent pair to fail at k = R"
al, be, n, k, u, v = found
print(f"  at k = R an adjacent pair fails: a={al} b={be} n={n} k={k} u={u} v={v}, minor = 0")

# ---------------------------------------------------------------------------
# 6.  Multiplication by d_1, shape monotonicity, and what the rectangle covers
# ---------------------------------------------------------------------------

print()
print("=" * 72)
print("6. Pieri for multiplication by d_1, and the rectangle that carries the family")
print("=" * 72)

# The identity `lean/EdreiRecon/ShapeMonotone.jacobiTrudi_mul_coeff_one`: with an
# empty last row, the straight test times d_1 is the sum of the tests of the shapes
# obtained by adding one box.  The empty row is what keeps every added box inside
# the matrix; without it the identity fails.
tested = 0
for alphas, betas in SYMBOLS:
    d = coeffs_rational(alphas, betas, 16)
    for length in range(0, 4):
        for parts in product(range(0, 4), repeat=length):
            lam = list(parts) + [0]
            if not is_partition(lam):
                continue
            lhs = jacobi_trudi(d, lam) * d_at(d, 1)
            rhs = sp.Integer(0)
            for a in range(len(lam)):
                mu = list(lam)
                mu[a] += 1
                rhs += jacobi_trudi(d, mu)
            tested += 1
            if sp.simplify(lhs - rhs) != 0:
                note(f"mul-Pieri a={alphas} b={betas} lam={lam}")
print(f"  {tested} shapes with an empty last row: s_lam * d_1 = sum over one-box additions")
assert not failures, failures[:3]

broken = 0
total = 0
for alphas, betas in SYMBOLS:
    d = coeffs_rational(alphas, betas, 16)
    for length in range(1, 4):
        for parts in product(range(1, 4), repeat=length):
            lam = list(parts)
            if not is_partition(lam):
                continue
            total += 1
            lhs = jacobi_trudi(d, lam) * d_at(d, 1)
            rhs = sum(
                jacobi_trudi(d, [lam[i] + (1 if i == a else 0) for i in range(length)])
                for a in range(length)
            )
            if sp.simplify(lhs - rhs) != 0:
                broken += 1
assert broken > 0, "expected the identity to fail without an empty last row"
print(f"  without one, {broken}/{total} shapes break it -- the escaping box is real")

# The rectangle ((k+1)^s) carries the whole staircase family by monotonicity, and
# it is positive exactly when k+1 <= a or s <= b.  In scope that covers every case
# except k = a < b at sizes s > b, where the estimate still holds but needs the
# hook law.
covered = uncovered = 0
holds_uncovered = 0
for alphas, betas in SYMBOLS:
    a, b = len(alphas), len(betas)
    Rk = max(a, b)
    for n in range(3, 7):
        N = n - 1
        d = coeffs_rational(alphas, betas, n + 5)
        for k in range(1, min(a, Rk - 1, n - 1) + 1):
            if det_exact(toeplitz_window(d, k, n)) <= 0:
                continue
            rect = jacobi_trudi(d, [k + 1] * N)
            predicted = (k + 1 <= a) or (N <= b)
            if (rect > 0) != predicted:
                note(f"rectangle a={alphas} b={betas} n={n} k={k}: {rect}, predicted {predicted}")
            if rect > 0:
                covered += 1
                for j in range(N + 1):
                    if jacobi_trudi(d, [k + 1] * j + [k] * (N - j)) <= 0:
                        note(f"monotone descent a={alphas} b={betas} n={n} k={k} j={j}")
            else:
                uncovered += 1
                assert k == a and a < b and N > b, (alphas, betas, n, k)
                ok = all(
                    deleted_minor(d, k, n, k + u, v) > 0
                    for u in range(n - k)
                    for v in range(n - k)
                    if abs(u - v) == 1
                )
                if ok:
                    holds_uncovered += 1
print(f"  {covered} in-scope strata have Delta_(s,k+1) > 0, and every staircase below it is")
print(f"    positive; {uncovered} do not, all of them k = a < b with s > b")
print(f"  on all {holds_uncovered} of those the estimate is nonetheless true, so the")
print("    uncovered stratum is a gap in this route and not in the theorem")
assert not failures, failures[:3]

print()
if failures:
    print(f"{len(failures)} FAILURES")
    raise SystemExit(1)
print("All assertions passed.")
