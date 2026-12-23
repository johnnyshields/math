"""Independent check of the rank-one limit measure and the log-moment series of `Xi`.

`ExtSinc.ScalarLimit` closes, at rank one, the §8 input that `cor:scalar-rigidity` waits on.  The
mechanism is the paper's own remark that the scalar power sums are *exactly* affine in `n` rather
than affine up to an exponentially small error:

    sum_j rho_{n,j}^ell  =  n m_ell + gamma_ell           (1 <= ell <= n),

so the empirical measure of the `n-1` zeros has `ell`-th moment `(n m_ell + gamma_ell)/(n-1)`,
which tends to `m_ell` with no asymptotic input at all.  Four things are checked, and they fail in
different ways.

1. **The exact power sums** `eq:exact-power-sums`, on two symbols.  No root-finding is used: the
   power sums are read off the reversed array `Qtilde_n(w) = prod(1 - rho_j w)` by Newton's
   identities, which is exact in the coefficients and is also the route the Lean proof takes.  A
   wrong `m_ell` shows as an error growing linearly in `n`; a wrong `gamma_ell` as a constant
   offset.  The identity is asserted only in its stated range `1 <= ell <= n`, and the first `ell`
   past that range is *shown* to break it for at least one symbol -- so the bound is sharp
   rather than conservative.  It is not broken by every symbol: `h(t) = t/(1-t)` gives
   `Q_n = (1+p)^{n-1}`, whose power sums are affine in `n` for every `ell`, and that degenerate
   case is reported rather than asserted away.

2. **The normalized power sums converge to `m_ell`, at rate exactly `1/(n-1)`.**  The residual is
   `(m_ell + gamma_ell)/(n-1)` identically, so `(n-1)` times the error is a constant, and that
   constant is checked against `m_ell + gamma_ell` computed independently.  Asserting the rate is
   sharper than a tolerance: a wrong limit leaves an error that does not shrink at all.

3. **The log-moment series of `Xi`**, which is what the identification runs on:

       -int log(1 - w p) dmu(p)  =  sum_{ell >= 1} m_ell(mu) w^ell / ell,

   hence `Xi_mu(w) = w exp(sum m_ell w^ell / ell)`.  Checked against direct numerical integration
   on three discrete measures, at `w` of both signs and approaching the radius `1/b`.  The series
   is truncated with the same tail bound `c^(N+1)/(1-c)` the Lean proof uses, and the measured
   error is confirmed to sit under it -- so the bound is checked not to be optimistic.  Where
   `c` is small the bound falls below working precision and the comparison is roundoff-limited;
   that floor is named in the assertion rather than absorbed into a tolerance.

5. **The dilation equivalence.**  The scalar moments are invariant under `g(ct) = f(t)`, the
   inverse picks up the constant as `chi_g = c chi_f`, and the constant is `d_1(f)/d_1(g)` --
   the three statements `ExtSinc.ScalarDilation` proves formally.  Two *unrelated* symbols are
   also checked to have different moments, without which the invariance would be consistent
   with the moments carrying no information at all.

4. **The identification itself**, `Xi_{mu_{f,1}} = d_1 chi`.  Since `m_ell = ell [w^ell]
   log(d_1 chi(w)/w)`, the exponent of point 3 is `log(d_1 chi(w)/w)` and `Xi` collapses to
   `d_1 chi`.  This is checked as a power-series identity to high order against `chi` obtained by
   series reversion of `h`, on both symbols.
"""

import mpmath as mp

mp.mp.dps = 40

ORDER = 26          # series order carried throughout


# ------------------------------------------------------------------ power series utilities

def ps_mul(a, b, n=ORDER):
    """Product of two series given as coefficient lists, truncated at degree n."""
    out = [mp.mpf(0)] * (n + 1)
    for i, ai in enumerate(a[:n + 1]):
        if ai == 0:
            continue
        for j, bj in enumerate(b[:n + 1 - i]):
            out[i + j] += ai * bj
    return out


def ps_log(a, n=ORDER):
    """log of a series with constant term 1, by the standard recursion on L' a = a'."""
    assert abs(a[0] - 1) < mp.mpf(10) ** (-30), "log needs constant term 1"
    L = [mp.mpf(0)] * (n + 1)
    for k in range(1, n + 1):
        acc = k * a[k] if k < len(a) else mp.mpf(0)
        for j in range(1, k):
            acc -= j * L[j] * (a[k - j] if k - j < len(a) else mp.mpf(0))
        L[k] = acc / k
    return L


def ps_deriv(a):
    return [i * a[i] for i in range(1, len(a))]


def ps_reverse(h, n=ORDER):
    """Compositional inverse chi of a series h with h[0]=0, h[1]!=0, by Lagrange-free iteration."""
    assert abs(h[0]) < mp.mpf(10) ** (-30)
    assert abs(h[1]) > mp.mpf(10) ** (-30)
    chi = [mp.mpf(0)] * (n + 1)
    chi[1] = 1 / h[1]
    for k in range(2, n + 1):
        # coefficient of w^k in h(chi(w)) must vanish; the k-th coefficient of chi enters
        # linearly through h[1]*chi[k], everything else is already determined.
        acc = mp.mpf(0)
        powc = [mp.mpf(0)] * (n + 1)
        powc[0] = mp.mpf(1)                       # chi^0
        cur = powc
        for j in range(1, k + 1):
            cur = ps_mul(cur, chi, n)
            if j >= 2 and j < len(h):
                acc += h[j] * cur[k]
        chi[k] = -acc / h[1]
    return chi


def ps_compose_check(h, chi, n=ORDER):
    """h(chi(w)) through degree n, to confirm the reversion."""
    out = [mp.mpf(0)] * (n + 1)
    cur = [mp.mpf(0)] * (n + 1)
    cur[0] = mp.mpf(1)
    for j in range(1, n + 1):
        cur = ps_mul(cur, chi, n)
        hj = h[j] if j < len(h) else mp.mpf(0)
        if hj != 0:
            for i in range(n + 1):
                out[i] += hj * cur[i]
    return out


# ------------------------------------------------------------------ the symbols

def symbol_rational(n=ORDER):
    """h(t) = t/(1-t): h_j = 1 for j >= 1.  chi(w) = w/(1+w), m_ell = (-1)^ell."""
    h = [mp.mpf(0)] + [mp.mpf(1)] * n
    return "h(t) = t/(1-t)", h


def symbol_exponential(n=ORDER):
    """h(t) = 1 - e^{-t}: h_j = (-1)^{j+1}/j!.  chi(w) = -log(1-w)."""
    h = [mp.mpf(0)] + [mp.mpf((-1) ** (j + 1)) / mp.factorial(j) for j in range(1, n + 1)]
    return "h(t) = 1 - e^{-t}", h


def symbol_two_zeros(n=ORDER):
    """h(t) = 1 - (1-t)(1-t/2), a finite symbol; the identity is formal, so it applies."""
    f = [mp.mpf(1), -mp.mpf(3) / 2, mp.mpf(1) / 2] + [mp.mpf(0)] * (n - 2)
    h = [-c for c in f]
    h[0] = mp.mpf(0)
    return "h(t) = 1 - (1-t)(1-t/2)", h


# ------------------------------------------------------------------ the arrays

def B_coeffs(h, n):
    """B_n(p) as an ascending coefficient list in p, from B_n = p sum_{j=1}^n h_j B_{n-j}."""
    B = [[mp.mpf(1)]]
    for k in range(1, n + 1):
        acc = [mp.mpf(0)] * (k + 1)
        for j in range(1, k + 1):
            hj = h[j] if j < len(h) else mp.mpf(0)
            if hj == 0:
                continue
            for i, c in enumerate(B[k - j]):
                acc[i + 1] += hj * c
        B.append(acc)
    return B[n]


def power_sums_from_array(h, n, ellmax):
    """The power sums of the zeros of Q_n, by Newton's identities on the reversed array.

    Q_n(p) = B_n(p)/(p d_1^n) is monic of degree n-1, and Qtilde_n(w) = w^{n-1} Q_n(1/w)
    = prod_j (1 - rho_j w) has constant term 1, so log Qtilde_n = -sum_ell (w^ell/ell) sum_j
    rho_j^ell.  Reading the logarithm's coefficients is exact and needs no root-finding."""
    d1 = h[1]
    Bn = B_coeffs(h, n)
    assert abs(Bn[0]) < mp.mpf(10) ** (-30), "B_n must vanish at p = 0"
    Q = [c / d1 ** n for c in Bn[1:]]                # ascending, degree n-1, monic
    assert abs(Q[-1] - 1) < mp.mpf(10) ** (-25), (
        f"Q_{n} should be monic, leading coefficient {mp.nstr(Q[-1], 10)}")
    Qt = list(reversed(Q))                            # Qtilde: ascending in w
    Qt = Qt + [mp.mpf(0)] * max(0, ellmax + 1 - len(Qt))
    L = ps_log(Qt, ellmax)
    return [-(ell) * L[ell] for ell in range(len(L))]  # index ell gives sum rho^ell


def m_gamma_from_chi(h, ellmax, n=ORDER):
    """m_ell = ell [w^ell] log(d_1 chi(w)/w) and gamma_ell = -ell [w^ell] log(w chi'(w)/chi(w))."""
    chi = ps_reverse(h, n)
    d1 = h[1]
    # d_1 chi(w)/w, as a series with constant term 1
    a = [d1 * chi[i + 1] for i in range(n)]
    assert abs(a[0] - 1) < mp.mpf(10) ** (-25)
    La = ps_log(a, n - 1)
    m = [mp.mpf(0)] + [ell * La[ell] for ell in range(1, min(ellmax, n - 1) + 1)]
    # w chi'(w)/chi(w): chi' has coefficients (i+1)chi[i+1]; chi/w has coefficients chi[i+1]
    cp = [(i + 1) * chi[i + 1] for i in range(n)]
    cw = [chi[i + 1] for i in range(n)]
    # divide: b = cp / cw, both with constant term chi[1] != 0
    b = [mp.mpf(0)] * n
    b[0] = cp[0] / cw[0]
    for k in range(1, n):
        acc = cp[k]
        for j in range(k):
            acc -= b[j] * cw[k - j]
        b[k] = acc / cw[0]
    assert abs(b[0] - 1) < mp.mpf(10) ** (-25)
    Lb = ps_log(b, n - 1)
    g = [mp.mpf(0)] + [-ell * Lb[ell] for ell in range(1, min(ellmax, n - 1) + 1)]
    return chi, m, g


# ------------------------------------------------------------------ the checks

def check_exact_power_sums(name, h, nmax=12, ellmax=6):
    """Point 1, and the sharpness of the range `ell <= n`."""
    chi, m, g = m_gamma_from_chi(h, max(ellmax, nmax + 2))
    comp = ps_compose_check(h, chi)
    assert abs(comp[1] - 1) < mp.mpf(10) ** (-25) and all(
        abs(comp[i]) < mp.mpf(10) ** (-22) for i in range(2, 12)), (
        f"{name}: the reversion is wrong, h(chi(w)) = {[mp.nstr(c, 6) for c in comp[:6]]}")
    worst = mp.mpf(0)
    for n in range(2, nmax + 1):
        S = power_sums_from_array(h, n, min(ellmax, n))
        for ell in range(1, min(ellmax, n) + 1):
            if ell >= len(S):
                continue
            rhs = n * m[ell] + g[ell]
            worst = max(worst, abs(S[ell] - rhs))
    assert worst < mp.mpf(10) ** (-18), (
        f"{name}: the exact power sums are off by {mp.nstr(worst, 6)}")
    return worst, m, g


def range_gap(h, n=6):
    """How far the identity misses at `ell = n+1`, one past its stated range.

    The paper states `eq:exact-power-sums` for `1 <= ell <= n`, and the congruence it comes from
    genuinely stops there.  The gap is nonzero for a symbol whose array has content, and *zero*
    for the degenerate `h(t) = t/(1-t)`, whose `Q_n` is `(1+p)^{n-1}` -- every zero at `-1`, so
    every power sum is `(n-1)(-1)^ell` and the affine law happens to continue.  So this is
    reported per symbol rather than asserted uniformly; what is asserted below is that the range
    is not conservative for *every* symbol, which is what would make the restriction an
    artifact."""
    _, m, g = m_gamma_from_chi(h, n + 4)
    S = power_sums_from_array(h, n, n + 2)
    if n + 1 >= len(S):
        return None
    return abs(S[n + 1] - (n * m[n + 1] + g[n + 1]))


def check_normalized_rate(name, h, m, g, ellmax=4, ns=(20, 40, 80, 160)):
    """Point 2: the normalized power sums approach m_ell with (n-1)*error = m_ell + gamma_ell."""
    rows = []
    for ell in range(1, ellmax + 1):
        scaled = []
        for n in ns:
            S = power_sums_from_array(h, n, ellmax)
            norm = S[ell] / (n - 1)
            scaled.append((n - 1) * (norm - m[ell]))
        target = m[ell] + g[ell]
        worst = max(abs(x - target) for x in scaled)
        assert worst < mp.mpf(10) ** (-16), (
            f"{name}, ell={ell}: (n-1)(normalized - m) should be the constant "
            f"{mp.nstr(target, 10)}, but strays by {mp.nstr(worst, 6)}")
        rows.append((ell, target, worst))
    return rows


def check_log_moment_series(name, points, weights, b, ws, N=200):
    """Point 3: -int log(1-wp) dmu = sum m_ell w^ell/ell, inside the tail bound."""
    assert abs(sum(weights) - 1) < mp.mpf(10) ** (-25), f"{name}: weights must sum to 1"
    out = []
    for w in ws:
        c = abs(w) * b
        assert c < 1, f"{name}: |w| b = {mp.nstr(c, 6)} must be below 1"
        lhs = -sum(wt * mp.log(1 - w * p) for p, wt in zip(points, weights))
        series = mp.mpf(0)
        for ell in range(1, N + 1):
            mom = sum(wt * p ** ell for p, wt in zip(points, weights))
            series += mom * w ** ell / ell
        tail = c ** (N + 1) / (1 - c)
        err = abs(lhs - series)
        # Where the tail bound drops below working precision the comparison is limited by
        # roundoff in the partial sums, not by the mathematics; that floor is named rather
        # than hidden in a tolerance.
        floor = mp.mpf(10) ** (-(mp.mp.dps - 5))
        assert err <= tail + floor, (
            f"{name}: at w={mp.nstr(w, 6)} the truncation error {mp.nstr(err, 6)} exceeds the "
            f"proof's bound c^(N+1)/(1-c) = {mp.nstr(tail, 6)} by more than the precision "
            f"floor {mp.nstr(floor, 6)}")
        xi_series = w * mp.exp(series)
        xi_direct = w * mp.exp(lhs)
        # Xi differs by exactly |Xi| |e^delta - 1| with |delta| the exponent error, so the
        # proof's tail bound transfers to Xi without a fresh tolerance.
        xi_gap = abs(xi_series - xi_direct)
        xi_bound = abs(xi_direct) * (mp.exp(tail + floor) - 1) + floor
        assert xi_gap <= xi_bound, (
            f"{name}: at w={mp.nstr(w, 6)}, Xi from the series and Xi from the integral differ "
            f"by {mp.nstr(xi_gap, 6)}, past the bound {mp.nstr(xi_bound, 6)} the exponent's "
            f"tail estimate allows")
        out.append((w, lhs, err, tail, xi_series))
    return out


def check_identification(name, h, wtest, K=20):
    """Point 4: w exp(sum_{ell<=K} m_ell w^ell/ell) reproduces d_1 chi(w)."""
    chi, m, _ = m_gamma_from_chi(h, K)
    d1 = h[1]
    worst = mp.mpf(0)
    for w in wtest:
        series = sum(m[ell] * w ** ell / ell for ell in range(1, K + 1))
        xi = w * mp.exp(series)
        target = d1 * sum(chi[i] * w ** i for i in range(1, K + 1))
        worst = max(worst, abs(xi - target))
    assert worst < mp.mpf(10) ** (-8), (
        f"{name}: Xi built from the moments differs from d_1 chi by {mp.nstr(worst, 6)}")
    return worst


def rescale(h, c):
    """h(ct) as a coefficient list: the dilation of the symbol."""
    return [h[j] * c ** j for j in range(len(h))]


def check_dilation_invariance(name, h, cs=(mp.mpf(2), mp.mpf(1) / 3, mp.mpf(7) / 5), ellmax=8):
    """Point 5: the scalar moments do not see a dilation, and the constant is d_1(f)/d_1(g).

    `ExtSinc.ScalarDilation` proves this over an arbitrary commutative ring, from the one fact
    that `m_ell = [w^{ell-1}](q' p)` is a *logarithmic* derivative and a logarithmic derivative
    does not see a constant factor.  Here it is confirmed numerically, together with the two
    things that make the equivalence an equivalence: the inverse really does pick up the scalar
    (`chi_g = c chi_f`), and the constant really is the ratio of the `d_1`."""
    _, m_f, _ = m_gamma_from_chi(h, ellmax)
    chi_f = ps_reverse(h)
    worst_m = mp.mpf(0)
    worst_chi = mp.mpf(0)
    worst_c = mp.mpf(0)
    for c in cs:
        # h_f(t) = h_g(ct) means h_g is the symbol whose rescale by c is h; take h_g = h and
        # h_f = rescale(h, c), which is the paper's g(ct) = f(t).
        hf = rescale(h, c)
        _, m_hf, _ = m_gamma_from_chi(hf, ellmax)
        worst_m = max(worst_m, max(abs(m_hf[ell] - m_f[ell]) for ell in range(1, ellmax + 1)))
        chi_hf = ps_reverse(hf)
        # chi_g = c chi_f with g the undilated symbol: chi_h = c * chi_{hf}
        worst_chi = max(worst_chi,
                        max(abs(chi_f[i] - c * chi_hf[i]) for i in range(1, 12)))
        # and c = d_1(f)/d_1(g)
        worst_c = max(worst_c, abs(c - hf[1] / h[1]))
    assert worst_m < mp.mpf(10) ** (-22), (
        f"{name}: the scalar moments moved under a dilation, by {mp.nstr(worst_m, 6)}")
    assert worst_chi < mp.mpf(10) ** (-22), (
        f"{name}: chi did not pick up the dilation constant, off by {mp.nstr(worst_chi, 6)}")
    assert worst_c < mp.mpf(10) ** (-25), (
        f"{name}: the constant is not d_1(f)/d_1(g), off by {mp.nstr(worst_c, 6)}")
    return worst_m, worst_chi, worst_c


def check_dilation_is_the_only_freedom(ellmax=8):
    """The converse's contrapositive: two symbols *not* related by a dilation have different
    moments.  Without this the invariance above would be consistent with the moments carrying no
    information at all."""
    _, h1 = symbol_exponential()
    _, h2 = symbol_two_zeros()
    _, m1, _ = m_gamma_from_chi(h1, ellmax)
    _, m2, _ = m_gamma_from_chi(h2, ellmax)
    diffs = [abs(m1[ell] - m2[ell]) for ell in range(1, ellmax + 1)]
    assert max(diffs) > mp.mpf(1) / 100, (
        "two unrelated symbols came out with the same scalar moments, so the moments would "
        f"carry no information (largest difference {mp.nstr(max(diffs), 6)})")
    return max(diffs)


def main():
    symbols = [symbol_rational(), symbol_exponential(), symbol_two_zeros()]
    gaps = []

    for name, h in symbols:
        worst, m, g = check_exact_power_sums(name, h)
        print(f"{name}")
        print(f"  exact power sums hold to {mp.nstr(worst, 6)} for n <= 12, ell <= min(6, n)")
        gap = range_gap(h)
        gaps.append((name, gap))
        if gap is not None:
            verdict = ("fails past it, by " + mp.nstr(gap, 6)) if gap > mp.mpf(10) ** (-12) \
                else "continues past it (degenerate array)"
            print(f"  at ell = n+1, one past the stated range: {verdict}")
        rows = check_normalized_rate(name, h, m, g)
        for ell, target, worst2 in rows:
            print(f"  ell={ell}: (n-1)(normalized - m_ell) = {mp.nstr(target, 10)} "
                  f"= m_ell + gamma_ell, constant to {mp.nstr(worst2, 4)}")
        wid = check_identification(name, h,
                                   [mp.mpf(1) / 20, mp.mpf(1) / 10, -mp.mpf(1) / 20])
        print(f"  identification: w exp(sum m_ell w^ell/ell) = d_1 chi(w) to {mp.nstr(wid, 6)}")
        wm, wc, wd = check_dilation_invariance(name, h)
        print(f"  dilation: m_ell invariant to {mp.nstr(wm, 4)}; chi_g = c chi_f to "
              f"{mp.nstr(wc, 4)}; c = d_1(f)/d_1(g) to {mp.nstr(wd, 4)}")

    # The restriction `ell <= n` is not an artifact: some symbol must break past it, or the
    # bound could simply be dropped.
    broken = [nm for nm, g in gaps if g is not None and g > mp.mpf(10) ** (-12)]
    assert broken, (
        "no symbol broke the identity at ell = n+1, so the stated range ell <= n would be "
        "conservative rather than sharp")
    print(f"the range ell <= n is sharp: it is broken past n by {len(broken)} of "
          f"{len(gaps)} symbols ({', '.join(broken)})")

    sep = check_dilation_is_the_only_freedom()
    print(f"the moments do carry information: two unrelated symbols differ in m_ell by up to "
          f"{mp.nstr(sep, 6)}")

    b = mp.mpf(1) / 2
    cases = [
        ("two atoms", [mp.mpf(1) / 10, mp.mpf(2) / 5], [mp.mpf(1) / 3, mp.mpf(2) / 3]),
        ("five atoms", [b * mp.mpf(i) / 5 for i in range(1, 6)], [mp.mpf(1) / 5] * 5),
        ("atom at the endpoint", [mp.mpf(0), b], [mp.mpf(1) / 4, mp.mpf(3) / 4]),
    ]
    ws = [mp.mpf(1), mp.mpf(3) / 2, -mp.mpf(1), mp.mpf(19) / 10]
    print("the log-moment series of Xi, on measures carried by [0, 1/2]")
    for name, pts, wts in cases:
        out = check_log_moment_series(name, pts, wts, b, ws)
        for w, lhs, err, tail, xi in out:
            print(f"  {name:>22}  w={mp.nstr(w, 5):>7}  -int log = {mp.nstr(lhs, 12):>16}  "
                  f"error {mp.nstr(err, 4):>10} <= bound {mp.nstr(tail, 4):>10}  "
                  f"Xi = {mp.nstr(xi, 10)}")

    print("PASS check_scalar_limit")


if __name__ == "__main__":
    main()
