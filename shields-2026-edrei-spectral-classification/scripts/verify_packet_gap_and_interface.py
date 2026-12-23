r"""Paper sections 8-9 -- eq:packet-gaps, prop:collision-filter, thm:principal-pair.

Checks the statements of the Lean modules `EdreiClass.PacketGap` and
`EdreiClass.InterfaceCharge`, which supply the two clauses of `thm:principal-pair` that had
no counterpart in the development.

1.  `rank_mem_pair`.  With the ordered moduli nondecreasing and both gaps of eq:packet-gaps
    strict, every rank whose modulus lies in the pair's modulus window is one of the pair's
    two ranks: the pair never exchanges a member with the rank below or above.  Checked
    exhaustively on random monotone families, including ties, which are the only way the
    conclusion could fail.

2.  `exists_nhd_packet_gap_ratio`.  prop:two-cluster consumes eq:packet-gaps not pointwise but
    as a ratio bounded away from 1 on an open V containing a compact K.  The construction
    checked here is the Lean one -- take the max of the ratio on K, halve the distance to 1,
    and let V be the sublevel set -- and it is checked to contain K and to bound the ratio,
    including at complex points off the real axis, where the paper's positive-distance
    argument also lands.

3.  `prod_erase_lt_of_gap`.  The k-subsets of a (k+1)-root packet each omit one member, so
    omitting a member of larger modulus gives a smaller product: the two smallest products
    omit the pair's two ranks, and the lower gap separates every other subset by the factor
    m(pair)/m(neighbor) > 1.  This is what makes the exterior potential a maximum of exactly
    TWO harmonic sheets, which is the local model of prop:collision-filter.

4.  The gaps and the two-sheet claim on a real symbol.  With gamma = 0 and finite parameter
    families the pencil H_p = (1-p)C + pA is a polynomial, so the level roots are exact.  The
    two gaps are measured across (0,1) at odd rank, and the subset products are ranked.

5.  `circleAverage_potential_eq_of_le` and `lt_circleAverage_potential`.  prop:collision-filter
    at j = k: the interface carries charge exactly where the two sheets exchange dominance.
    The charge is measured as the mean-value defect of U = max(v_+, v_-) on a circle -- the
    only sense available at the pinned Mathlib, which has no subharmonic functions and no
    Riesz measure.  Checked on the closed-form model v_mp = -+ Im z, where the defect is
    2r/pi exactly, and on the two competing subset products of the symbol of section 4.

Arbitrary precision (mpmath) throughout; the polynomial root finding is mpmath's.
"""

import random

import mpmath as mp

mp.mp.dps = 30


# ----------------------------------------------------------------------------
# 1.  rank_mem_pair
# ----------------------------------------------------------------------------

def check_rank_mem_pair():
    """No rank outside {k+1, k+2} has its modulus in the pair's window."""
    print("=" * 74)
    print("1. rank_mem_pair: the pair never exchanges a member with a neighbor")
    print("=" * 74)
    rng = random.Random(20260804)
    trials = 0
    for _ in range(4000):
        n = rng.randint(6, 12)
        # a nondecreasing family with deliberate ties
        m = sorted(rng.choice([rng.randint(0, 6), rng.randint(0, 6)]) for _ in range(n))
        for k in range(0, n - 3):
            lo_gap = m[k] < m[k + 1]
            hi_gap = m[k + 2] < m[k + 3]
            if not (lo_gap and hi_gap):
                continue          # hypotheses of rank_mem_pair not met
            trials += 1
            for j in range(n):
                if m[k + 1] <= m[j] <= m[k + 2]:
                    assert j in (k + 1, k + 2), \
                        ("rank_mem_pair violated", m, k, j)
    assert trials > 500, ("too few instances met the hypotheses", trials)
    print("  [ok] %d instances met both gaps; in every one the modulus window of the"
          % trials)
    print("       pair contained ranks k+1 and k+2 and no other.")
    # sharpness: dropping one gap breaks it
    m = [0, 1, 1, 1, 2]      # k = 0: lower gap holds, upper gap m[2] < m[3] FAILS
    assert m[0] < m[1] and not (m[2] < m[3])
    bad = [j for j in range(len(m)) if m[1] <= m[j] <= m[2] and j not in (1, 2)]
    assert bad == [3], ("expected rank 3 to intrude", m, bad)
    print("  [ok] both gaps are load-bearing: with the upper gap dropped (moduli")
    print("       0,1,1,1,2) rank 3 enters the pair's window, so the conclusion fails.")
    print()


# ----------------------------------------------------------------------------
# 2.  exists_nhd_packet_gap_ratio
# ----------------------------------------------------------------------------

def check_nhd_ratio(mfuncs, K, label):
    """The Lean construction of V and q, checked on K and on a complex thickening."""
    ratios = [lambda z, a=mfuncs[0], b=mfuncs[1]: a(z) / b(z),
              lambda z, a=mfuncs[2], b=mfuncs[3]: a(z) / b(z)]
    q0 = max(max(r(z) for z in K) for r in ratios)
    assert q0 < 1, ("ratio not below 1 on K", label, q0)
    q = (q0 + 1) / 2
    assert q < 1
    # V = {z : both ratios < q}.  Check K subset V, and that V contains a genuine
    # complex neighborhood of K (the paper's V is open in C, not in R).
    for z in K:
        assert all(r(z) < q for r in ratios), ("K not inside V", label, z)
    eps = mp.mpf("1e-3")
    off = 0
    for z in K:
        for dz in (eps, -eps, eps * 1j, -eps * 1j, eps * (1 + 1j)):
            w = z + dz
            if all(r(w) < q for r in ratios):
                off += 1
    assert off == 5 * len(K), ("V does not contain a complex neighborhood", label, off)
    return q0, q


# ----------------------------------------------------------------------------
# 3.  prod_erase_lt_of_gap
# ----------------------------------------------------------------------------

def check_prod_erase(m):
    """prodOmit(a) * m[a] = prodOmit(b) * m[b], and the gap ratio consequence."""
    n = len(m)

    def omit(i):
        out = mp.mpf(1)
        for j in range(n):
            if j != i:
                out *= m[j]
        return out

    for a in range(n):
        for b in range(n):
            lhs, rhs = omit(a) * m[a], omit(b) * m[b]
            assert abs(lhs - rhs) <= mp.mpf("1e-25") * max(abs(lhs), 1), \
                ("prod_erase_mul_eq", m, a, b, lhs, rhs)
    # the two smallest products omit the two largest moduli
    order = sorted(range(n), key=lambda i: omit(i))
    largest = sorted(range(n), key=lambda i: -m[i])
    assert set(order[:2]) == set(largest[:2]), ("two smallest products", m, order, largest)
    return omit


# ----------------------------------------------------------------------------
# 4.  A real symbol: level roots, gaps, subset products
# ----------------------------------------------------------------------------

def pencil_coeffs(alphas, betas, p):
    """Coefficients (highest first) of H_p = (1-p) C + p A, gamma = 0."""
    A = [mp.mpf(1)]
    for a in alphas:                       # A(t) = prod (1 - alpha_i t)
        A = [A[i] if i < len(A) else mp.mpf(0) for i in range(len(A) + 1)]
        A = poly_mul(A[:-1], [-mp.mpf(a), mp.mpf(1)])
    C = [mp.mpf(1)]
    for b in betas:                        # C(t) = prod (1 + beta_j t)
        C = poly_mul(C, [mp.mpf(b), mp.mpf(1)])
    n = max(len(A), len(C))
    A = A + [mp.mpf(0)] * (n - len(A))
    C = C + [mp.mpf(0)] * (n - len(C))
    H = [(1 - p) * C[i] + p * A[i] for i in range(n)]
    return list(reversed(H))               # mpmath wants highest degree first


def poly_mul(u, v):
    """Ascending-order polynomial product."""
    out = [mp.mpf(0)] * (len(u) + len(v) - 1)
    for i, ui in enumerate(u):
        for j, vj in enumerate(v):
            out[i + j] += ui * vj
    return out


def level_moduli(alphas, betas, p):
    coeffs = pencil_coeffs(alphas, betas, p)
    while len(coeffs) > 1 and abs(coeffs[0]) < mp.mpf("1e-25"):
        coeffs = coeffs[1:]
    roots = mp.polyroots(coeffs, maxsteps=200, extraprec=200)
    return sorted(abs(r) for r in roots), roots


def check_symbol_gaps():
    print("=" * 74)
    print("2-4. eq:packet-gaps, the ratio neighborhood, and the two-sheet claim")
    print("=" * 74)
    alphas = ["3.0", "1.7", "0.9", "0.4", "0.15", "0.05"]
    betas = ["2.6", "1.3", "0.7", "0.3", "0.11", "0.04"]
    # `k` is the 0-based lower neighbor, so the pair sits at 0-based k+1, k+2, which is
    # 1-based k+2, k+3.  eq:packet-gaps needs the two NEIGHBORING loci to be the even ones
    # lem:switching-parity empties, i.e. 1-based k+1 and k+3 even, i.e. k ODD (0-based).
    k = 1
    grid = [mp.mpf(x) / 20 for x in range(2, 19)]
    worst_lo, worst_hi = mp.mpf(0), mp.mpf(0)
    tol = mp.mpf("1e-20")
    for p in grid:
        m, _ = level_moduli(alphas, betas, p)
        assert len(m) >= k + 4, ("not enough level roots", p, len(m))
        # lem:switching-parity, measured: every tie of consecutive ordered moduli sits at an
        # ODD 1-based rank, i.e. an even 0-based index.
        ties = [j for j in range(len(m) - 1) if abs(m[j] - m[j + 1]) <= tol * max(m[j + 1], 1)]
        assert all(j % 2 == 0 for j in ties), \
            ("a tie at an even 1-based rank contradicts lem:switching-parity", p, ties, m)
        assert m[k] < m[k + 1], ("lower gap of eq:packet-gaps failed", p, m)
        assert m[k + 2] < m[k + 3], ("upper gap of eq:packet-gaps failed", p, m)
        worst_lo = max(worst_lo, m[k] / m[k + 1])
        worst_hi = max(worst_hi, m[k + 2] / m[k + 3])
    print("  [ok] lem:switching-parity measured: every equimodular tie on the grid sits at")
    print("       an odd 1-based rank, so the two neighboring loci are empty and both gaps")
    print("       of eq:packet-gaps are strict.  Worst ratios over the grid:")
    print("       |t_k/t_{k+1}| = %s and |t_{k+2}/t_{k+3}| = %s"
          % (mp.nstr(worst_lo, 8), mp.nstr(worst_hi, 8)))

    # the neighborhood construction, on a compact subinterval
    K = [mp.mpf(x) / 20 for x in range(6, 15)]
    mem = {}

    def mfun(idx):
        def g(z):
            key = (mp.nstr(mp.re(z), 20), mp.nstr(mp.im(z), 20))
            if key not in mem:
                mm, _ = level_moduli(alphas, betas, z)
                mem[key] = mm
            return mem[key][idx]
        return g

    q0, q = check_nhd_ratio([mfun(k), mfun(k + 1), mfun(k + 2), mfun(k + 3)], K, "symbol")
    print("  [ok] exists_nhd_packet_gap_ratio: sup ratio on K is %s, so q = %s < 1,"
          % (mp.nstr(q0, 8), mp.nstr(q, 8)))
    print("       and V = {ratio < q} contains a complex neighborhood of every point of K.")

    # two-sheet claim: rank the k-subsets of the (k+1)-root packet
    p = mp.mpf("0.5")
    m, _ = level_moduli(alphas, betas, p)
    packet = m[:k + 3]                      # ranks 0..k+2: the pair plus its lower neighbors
    omit = check_prod_erase(packet)
    prods = sorted((omit(i), i) for i in range(len(packet)))
    assert {prods[0][1], prods[1][1]} == {k + 1, k + 2}, \
        ("the two smallest subset products are not the pair's", prods)
    sep = prods[1][0] / prods[2][0]
    assert sep < 1, ("third subset not separated", sep)
    print("  [ok] prod_erase_lt_of_gap: of the %d subsets the two smallest products omit"
          % len(packet))
    print("       ranks %d and %d -- the pair -- and the third is separated by the factor"
          % (k + 1, k + 2))
    print("       %s < 1, which equals the gap ratio m[k]/m[k+1] = %s."
          % (mp.nstr(sep, 10), mp.nstr(packet[k] / packet[k + 1], 10)))
    assert abs(sep - packet[k] / packet[k + 1]) < mp.mpf("1e-20"), \
        ("separation factor is not the gap ratio", sep, packet[k] / packet[k + 1])
    print()
    return alphas, betas, k


# ----------------------------------------------------------------------------
# 5.  The interface charge
# ----------------------------------------------------------------------------

def circle_average(f, c, r, n=2048):
    """(1/2pi) int_0^{2pi} f(c + r e^{i th}) d th, trapezoid on a periodic integrand."""
    total = mp.mpf(0)
    for j in range(n):
        th = 2 * mp.pi * j / n
        total += f(c + r * mp.exp(1j * th))
    return total / n


def check_interface_charge():
    print("=" * 74)
    print("5. prop:collision-filter at j = k: the mean-value defect of U = max(v+, v-)")
    print("=" * 74)

    # (a) the closed-form model of the Lean non-vacuity witness: v_mp = -+ Im z.
    #     U = |Im z| and the defect at the origin is exactly 2r/pi.
    for r in [mp.mpf("0.5"), mp.mpf(1), mp.mpf(3)]:
        U = lambda z: max(-mp.im(z), mp.im(z))
        avg = circle_average(U, mp.mpc(0, 0), r)
        exact = 2 * r / mp.pi
        assert abs(avg - exact) < mp.mpf("1e-6") * max(exact, 1), \
            ("model defect", r, avg, exact)
        assert avg > 0, ("active case gives no charge", r, avg)
    print("  [ok] active model v± = ∓Im z: defect = circleAverage|Im| - |Im(0)| = 2r/pi,")
    print("       matching to 1e-6 at r = 0.5, 1, 3 -- strictly positive, so charge.")

    # (b) inactive: one sheet dominates on the whole disc.  U equals it, so the defect
    #     vanishes identically.
    vp = lambda z: mp.re(z) - 1
    vm = lambda z: mp.re(z)
    for c in [mp.mpc(0, 0), mp.mpc("0.4", "0.2")]:
        for r in [mp.mpf("0.3"), mp.mpf(1)]:
            U = lambda z: max(vp(z), vm(z))
            avg = circle_average(U, c, r)
            assert abs(avg - U(c)) < mp.mpf("1e-20"), ("inactive defect nonzero", c, r, avg)
    print("  [ok] inactive model v+ = Re z - 1 < v- = Re z: U = v-, harmonic, and the")
    print("       mean-value defect is 0 to 1e-20 at every tested center and radius.")

    # (c) the symbol's own pair, on and off the band.  The two competing subsets share
    #     the inner packet, so the sheets differ only by their own branch and
    #         U = max(-log|t_+|, -log|t_-|) = -log min(|t_+|, |t_-|) = -log m_{k+1},
    #     the (k+1)-st smallest modulus.  Dropping the common inner factor is what keeps
    #     the model clean: an inner rank pair may itself tie (the odd loci Sigma_1, ...,
    #     Sigma_{k-2} are not excluded by lem:switching-parity), and that tie is a
    #     different interface carrying no charge at rank k by prop:collision-filter.
    alphas = ["3.0", "1.7", "0.9", "0.4", "0.15", "0.05"]
    betas = ["2.6", "1.3", "0.7", "0.3", "0.11", "0.04"]
    k = 1
    tol = mp.mpf("1e-18")

    def pair_tied(p):
        m, _ = level_moduli(alphas, betas, p)
        return abs(m[k + 1] - m[k + 2]) <= tol * m[k + 2]

    def U0(z):
        m, _ = level_moduli(alphas, betas, z)
        return -mp.log(m[k + 1])

    # the band is a proper subinterval of (0,1), so the grid has to reach both ends:
    # as p -> 0 the level roots approach the zeros of C and as p -> 1 those of A, all
    # real and distinct on the simple-factor stratum.
    grid5 = ([mp.mpf(10) ** (-e) for e in (5, 4, 3, 2)]
             + [mp.mpf(x) / 20 for x in range(1, 20)]
             + [1 - mp.mpf(10) ** (-e) for e in (2, 3, 4, 5)])
    band = [p for p in grid5 if pair_tied(p)]
    free = [p for p in grid5 if not pair_tied(p)]
    assert band and free, ("need both an on-band and an off-band parameter", len(band), len(free))
    print("  [ok] ranks %d,%d are equimodular at %d of the %d grid parameters and"
          % (k + 1, k + 2, len(band), len(grid5)))
    print("       separated at the other %d, so the symbol exhibits both cases;" % len(free))
    print("       the separated ones are the extremes %s and %s, as thm:principal-pair"
          % (mp.nstr(min(free), 4), mp.nstr(max(free), 4)))
    print("       requires of a band compactly inside (0,1).")

    c_on = band[len(band) // 2]
    r = mp.mpf("0.004")

    # The inactive center must have its whole disc off the band: a disc straddling the
    # band endpoint p_{k,+} does meet the interface and does carry charge.  (Measured:
    # at p = 0.99 with r = 0.004 the point 0.986 is still on the band, and the defect is
    # 1.6e-2 rather than 0.)  Pick an off-band center whose circle carries no tie.
    def circle_free(c, rad, n=24):
        return all(not pair_tied(c + rad * mp.exp(2j * mp.pi * j / n)) for j in range(n))

    c_off = None
    for cand in sorted(free, reverse=True):
        if cand < 1 and circle_free(mp.mpc(cand, 0), r):
            c_off = cand
            break
    assert c_off is not None, "no off-band center with an off-band circle"

    d_on = circle_average(U0, mp.mpc(c_on, 0), r, n=256) - U0(mp.mpc(c_on, 0))
    d_off = circle_average(U0, mp.mpc(c_off, 0), r, n=256) - U0(mp.mpc(c_off, 0))
    print("       ACTIVE   p = %s (on the band):  defect = %s"
          % (mp.nstr(c_on, 6), mp.nstr(d_on, 6)))
    print("       INACTIVE p = %s (off the band): defect = %s"
          % (mp.nstr(c_off, 6), mp.nstr(d_off, 6)))
    assert d_on > mp.mpf("1e-8"), ("active: no charge", c_on, d_on)
    assert abs(d_off) < mp.mpf("1e-10"), ("inactive: spurious charge", c_off, d_off)
    print("       [ok] strictly positive on the band and zero off it, which is the")
    print("            dichotomy of prop:collision-filter at j = k: charge exactly where")
    print("            the two sheets exchange dominance.")
    print()


def main():
    check_rank_mem_pair()
    check_symbol_gaps()
    check_interface_charge()
    print("=" * 74)
    print("VERDICT: eq:packet-gaps holds on the tested symbol at every parameter of the")
    print("  band; the ratio neighborhood construction of the Lean proof contains a")
    print("  complex neighborhood of the compact set; the two smallest subset products")
    print("  are the pair's and the third is separated by exactly the gap ratio, so the")
    print("  potential is a maximum of two sheets and no more; and the mean-value defect")
    print("  of that maximum is strictly positive exactly where the sheets exchange")
    print("  dominance.  ALL PASS")
    print("=" * 74)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
