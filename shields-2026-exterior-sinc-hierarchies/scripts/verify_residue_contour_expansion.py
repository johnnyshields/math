"""Residue/contour expansion of the Andreief representation eq:andreief-staircase.

Deforming each of the k contour variables of eq:andreief-staircase outward past
the selected pole cluster E_k(z) produces a finite expansion indexed by the
number l of variables left on the outer circle |u| = R and the residue set
S subset E_k(z), |S| = k - l.  Three checks.

Part 1  The expansion identity with the constant
            (-1)^{k(k-1)/2 + k-l} / ( l! (2 pi i)^l z^{k-l} ),
        a squared Vandermonde on S union {u_1,...,u_l}, and residue factors
        s^{-n-k}/f'(s).  Compared against the exact staircase determinant
        eq:Dnk-general, det[c_{k+j-i}(p)], computed independently.

Part 2  The all-residue term (l = 0, S = E_k) equals eq:exterior-amplitude times
        R_k(z)^{-n}, sign (-1)^{k(k+1)/2} included, and the mixed terms are
        below the (s_k/R)^n comparison used in the proof of thm:exterior-cluster.

Part 3  Behavior of an individual mixed term at an internal collision of two
        selected roots.  A term whose residue set retains one member of the
        colliding pair and drops the other carries 1/f'(s) with no compensating
        Vandermonde factor, so it is unbounded as z approaches the collision
        value, while the full sum stays finite.  Hence a termwise bound
        |I_{n,l,S} / (A_k R_k^{-n})| <= C_K (s_k/R)^{l n} holding on every
        compact K subset Omega_r does not exist; it holds on the simple-root
        locus only, which is where the proof of thm:exterior-cluster states it.

Model: f(t) = prod_nu (1 - t/x_nu), positive x_nu, h = 1 - f, level h(t) = 1/z.
"""

import itertools

from mpmath import mp, mpc, mpf, exp, pi, polyroots, fabs, sqrt, matrix, det, log, ceil

mp.dps = 40

XS = [mpf(1), mpf(2), mpf("3.5"), mpf(6), mpf(10)]
K = 3


def node_counts(R, s_next, digits=32):
    """Trapezoid on |u|=R converges geometrically at rate R/s_next, the nearest
    pole outside.  Size each l-fold rule so its own error is negligible: the l=1
    term is the largest, the l=k term is already below 1e-25 relative."""
    base = int(ceil(digits * log(10) / log(s_next / R)))
    return {1: max(base, 64), 2: max(min(base, 224), 64), 3: 64}


def _prod_expand(shifts):
    """Ascending coefficients of prod (1 + shift_nu * t)."""
    c = [mpf(1)]
    for a in shifts:
        new = [mpf(0)] * (len(c) + 1)
        for i, ci in enumerate(c):
            new[i] += ci
            new[i + 1] += ci * a
        c = new
    return c


C_ASC = _prod_expand([-1 / x for x in XS])  # f(t)  = sum C_ASC[n] t^n
D_ASC = _prod_expand([1 / x for x in XS])  # f(-t) = sum D_ASC[n] t^n
DC_ASC = [i * C_ASC[i] for i in range(1, len(C_ASC))]


def _horner(coeffs_asc, t):
    s = mpf(0)
    for c in reversed(coeffs_asc):
        s = s * t + c
    return s


def f(t):
    return _horner(C_ASC, t)


def fprime(t):
    return _horner(DC_ASC, t)


def h(t):
    return 1 - f(t)


def staircase_det(p, n, k):
    """eq:Dnk-general: D_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}."""

    def c(m):
        if m < 0 or m >= len(D_ASC):
            return mpf(0)
        return mpf(1) if m == 0 else p * D_ASC[m]

    M = matrix(n, n)
    for i in range(n):
        for j in range(n):
            M[i, j] = c(k + j - i)
    return det(M)


def level_roots(z):
    """Solutions of h(t) = 1/z, i.e. f(t) = 1 - 1/z, sorted by modulus."""
    asc = list(C_ASC)
    asc[0] -= 1 - 1 / mpc(z)
    rts = polyroots(list(reversed(asc)), maxsteps=300, extraprec=300)
    return sorted(rts, key=lambda t: fabs(t))


def vandermonde_sq(vals):
    v = mpc(1)
    for a in range(len(vals)):
        for b in range(a + 1, len(vals)):
            v *= (vals[b] - vals[a]) ** 2
    return v


def mixed_term(z, n, k, S, ell, R, m):
    """I_{n,l,S} exactly as proposed: constant, Vandermonde, residue factors."""
    const = mpf(-1) ** (k * (k - 1) // 2 + k - ell) / (mp.factorial(ell) * mpc(z) ** (k - ell))
    res = vandermonde_sq(list(S))
    for s in S:
        res *= s ** (-n - k) / fprime(s)
    if ell == 0:
        return const * res

    nodes = [R * exp(2j * pi * mpf(j) / m) for j in range(m)]
    # per-node weight: u^{-n-k}/(1-z h(u)) * (du/dtheta)/(2 pi i) -> u/m, times
    # the cross factors to the residue set.
    w = []
    for u in nodes:
        v = u ** (-n - k) / (1 - z * h(u)) * u / mpf(m)
        for s in S:
            v *= (u - s) ** 2
        w.append(v)
    total = mpc(0)
    for idx in itertools.product(range(m), repeat=ell):
        v = mpc(1)
        for a in range(ell):
            v *= w[idx[a]]
        for a in range(ell):
            for b in range(a + 1, ell):
                v *= (nodes[idx[b]] - nodes[idx[a]]) ** 2
        total += v
    return const * res * total


def expansion(z, n, k, Ek, R, mq):
    per_l = {}
    for ell in range(k + 1):
        acc = mpc(0)
        for idx in itertools.combinations(range(k), k - ell):
            acc += mixed_term(z, n, k, [Ek[i] for i in idx], ell, R, mq.get(ell, 0))
        per_l[ell] = acc
    return sum(per_l.values(), mpc(0)), per_l


def amplitude(z, k, Ek):
    """eq:exterior-amplitude."""
    den = mpc(1)
    for t in Ek:
        den *= fprime(t) * t**k
    return mpf(-1) ** (k * (k + 1) // 2) * mpc(z) ** (-k) * vandermonde_sq(list(Ek)) / den


def report(tag, a, b, tol):
    rel = fabs(a - b) / fabs(b)
    print(f"  {tag}: rel err {mp.nstr(rel, 5)}")
    assert rel < tol, f"{tag} FAILED: {mp.nstr(a, 15)} vs {mp.nstr(b, 15)}"


def part1_and_2():
    print("Part 1/2: expansion identity, all-residue term, mixed-term comparison")
    for z, n in [(mpf("2.3"), 5), (mpf("-1.7"), 6), (mpc("1.4", "0.9"), 7)]:
        rts = level_roots(z)
        Ek = rts[:K]
        s_k, s_k1 = fabs(rts[K - 1]), fabs(rts[K])
        R = sqrt(s_k * s_k1)
        print(f"\n  z={mp.nstr(z,6)}  n={n}  s_k={mp.nstr(s_k,7)}"
              f"  s_(k+1)={mp.nstr(s_k1,7)}  R={mp.nstr(R,7)}")
        assert s_k < R < s_k1

        exact = staircase_det(z, n, K)
        mq = node_counts(R, s_k1)
        total, per_l = expansion(z, n, K, Ek, R, mq)
        for ell in sorted(per_l):
            print(f"    l={ell}: {mp.nstr(per_l[ell], 12)}")
        report("expansion vs exact determinant", total, exact, mpf("1e-22"))

        Rk = mpc(1)
        for t in Ek:
            Rk *= t
        leading = amplitude(z, K, Ek) * Rk ** (-n)
        report("l=0 term vs A_k R_k^{-n}", per_l[0], leading, mpf("1e-30"))

        ratio = fabs((total - per_l[0]) / leading)
        bound = (s_k / R) ** n
        print(f"    |mixed sum / leading| = {mp.nstr(ratio, 6)}"
              f"   (s_k/R)^n = {mp.nstr(bound, 6)}")
        assert ratio < bound, "mixed sum exceeds the (s_k/R)^n comparison"
        for ell in (1, 2, 3):
            per_term = fabs(per_l[ell] / leading)
            assert per_term < (s_k / R) ** (ell * n) * 10 ** 6


def part3():
    print("\nPart 3: individual mixed term at an internal collision")
    lo, hi = XS[1], XS[2]
    for _ in range(200):
        mid = (lo + hi) / 2
        if fprime(mid) * fprime(lo) > 0:
            lo = mid
        else:
            hi = mid
    sigma = (lo + hi) / 2
    z_star = 1 / (1 - f(sigma))
    print(f"  collision at sigma={mp.nstr(sigma,10)}, f(sigma)={mp.nstr(f(sigma),10)},"
          f" z*={mp.nstr(z_star,10)}")

    n = 5
    print("   |z-z*|/z*    |I_{n,1,S+}/lead|   |I_{n,1,S+} + I_{n,1,S-}|/lead"
          "    |expansion - det|/det")
    prev = None
    for e in [1, 2, 4, 6, 8, 10, 12, 14]:
        z = z_star * (1 + mpf(10) ** (-e))
        rts = level_roots(z)
        Ek = rts[:K]
        s_k, s_k1 = fabs(rts[K - 1]), fabs(rts[K])
        R = sqrt(s_k * s_k1)
        Rk = mpc(1)
        for t in Ek:
            Rk *= t
        leading = amplitude(z, K, Ek) * Rk ** (-n)
        # the two selected roots colliding at sigma
        order = sorted(range(K), key=lambda i: fabs(Ek[i] - sigma))
        pair = order[:2]
        mq = node_counts(R, s_k1)
        # omit one member of the pair, retain the other: the two terms are
        # individually singular at the collision, their sum is not.
        halves = [
            mixed_term(z, n, K, [Ek[i] for i in range(K) if i != d], 1, R, mq[1])
            for d in pair
        ]
        one = fabs(halves[0] / leading)
        both = fabs((halves[0] + halves[1]) / leading)
        total, _ = expansion(z, n, K, Ek, R, mq)
        exact = staircase_det(z, n, K)
        drift = fabs(total - exact) / fabs(exact)
        print(f"   1e-{e:<2}       {mp.nstr(one, 8):>16}   {mp.nstr(both, 8):>24}"
              f"    {mp.nstr(drift, 4)}")
        assert drift < mpf("1e-18")
        assert both < 1, "the branch-summed pair is not bounded"
        if prev is not None:
            assert one > prev, "mixed term did not grow toward the collision"
        prev = one
    assert prev > mpf("1e4"), "mixed term did not blow up"
    print("  The individual mixed term diverges like the reciprocal of the root")
    print("  separation (one decade of |z-z*| buys sqrt(10)); the sum over the")
    print("  omitted branch stays bounded, and so does the determinant.  No")
    print("  constant bounds the terms ONE BY ONE on a compact containing a")
    print("  collision value, which is the obstruction the paragraph before")
    print("  prop:packet-sum states and the reason sec:exterior never groups")
    print("  the individual terms.")


if __name__ == "__main__":
    part1_and_2()
    part3()
    print("\nALL PASS")
