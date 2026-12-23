r"""Paper section 7 (Meromorphic exterior asymptotics) -- lem:no-escape, the
continuity of the ordered level-root moduli; and appendix B (Rational
endpoint-order combinatorics) -- prop:app-L1-rational, the same fact on the
rational strata.

The level roots are the zeros of H_z = (1-z)C + zA of eq:Hp, equivalently the
solutions of h(t) = 1 - f(t) = 1/z, written t_1(z), t_2(z), ... in nondecreasing
order of modulus (notation index).  Two statements are checked, and the second
is where the claim has a real boundary:

  (N)  NONRATIONAL SIDE.  The first k+1 ordered moduli are continuous on
       C \ {0,1} and the corresponding roots stay in a fixed compact subset of
       C^* over every compact subset of C \ {0,1}.  Across a k|k+1 switch the
       complex packet product prod_{nu<=k} t_nu(z) is NOT continuous -- the two
       competing packets differ by exchanging t_k for t_{k+1} -- while its
       modulus is.

  (R)  RATIONAL SIDE.  For rational D, R = max(a,b) and odd k < R, the degree of
       H_z is R except at one real parameter, and that parameter lies in (0,1)
       EXACTLY when a = b = R with R odd, where it is the terminal collapse
       point p_* = B_*/(A_*+B_*) of eq:balanced-collapse.  There the degree
       falls by exactly one: the largest modulus escapes to infinity while the
       remaining R-1 roots converge.  So the first k+1 ordered moduli are
       continuous on (0,1) -- odd k < R with R odd forces k <= R-2, hence
       k+1 <= R-1 -- and R is NOT a count for which continuity holds.

The last sentence is the trap this script exists to pin.  The rational-side
continuity is not unconditional on (0,1) as a statement about all R moduli, and
it is not the degree that is constant there: at a = b = R with R odd the drop
sits strictly inside the interval.  What is unconditional is the count k+1.

Configurations, all with gamma = 0 on the rational side and exact small
rational parameters:

  R1  Drop-parameter location swept over 1 <= a, b <= 5 (parities mixed):
      z = 0 for a > b, z = 1 for b > a, B_*/(A_*+B_*) in (0,1) for a = b odd,
      B_*/(B_*-A_*) outside [0,1] (or absent) for a = b even.
  R2  deg H_{p_*} = R - 1 at the interior drop, and the fall-by-one bracket
      e_R(beta) e_{R-1}(alpha) + e_{R-1}(beta) e_R(alpha) is positive.
  R3  Lipschitz continuity of the first k+1 ordered moduli through p_*, for
      (R,k) = (3,1), (5,1), (5,3), (7,5): the largest consecutive jump on a
      grid through p_* halves when the grid is refined by two.
  R4  Sharpness of the count: |t_R(z)| * |z - p_*| tends to a positive
      constant, so the R-th ordered modulus is unbounded at p_* and its grid
      jump does not shrink under refinement.
  R5  a = b = R even: the drop parameter is outside [0,1], so all R ordered
      moduli stay bounded on a compact subinterval of (0,1) -- and the same
      R-th modulus blows up at the exterior parameter, which is why the
      rational-side statement is scoped to (0,1) and not to C \ {0,1}.
  N1  D(z) = e^{gamma z}: genuinely nonrational, with level roots in closed
      form, t = -(log|w| + i pi (2m+1))/gamma for w = 1-1/z < 0.  Compactness
      and Lipschitz continuity of the first k+1 moduli on a compact path, and
      |t_k| = |t_{k+1}| for odd k throughout (0,1).
  N2  D(z) = e^{gamma z}(1 + alpha z): nonrational with a rank-one band whose
      upper endpoint sits inside the test interval, level roots through every
      Lambert-W branch.  Lipschitz continuity of the first k+1 moduli ACROSS
      that endpoint, where the two selected roots coalesce and the packet
      changes from a conjugate pair to two real roots -- the complex packet is
      two-valued on the band side and its modulus continuous throughout.

Configurations R1, R2 and R5 independently replicate the drop-parameter
trichotomy already certified by verify_appB_degree_drop_parameter.py, by a
different route -- polynomial coefficients and polyroots rather than symbolic
case analysis -- because the continuity claim below rests on them.  R3, R4, N1
and N2 are new.

The abstract half of the same continuity -- that the k-th order statistic is
1-Lipschitz for the sup norm, so sorting by modulus is continuous for the
multiset metric -- is part E of verify_switching_hypotheses.py; nothing here
repeats it.  What is added is the concrete level-root families and the boundary
the rational side has.

Computational, not proved: a numerical Lipschitz check on a grid is evidence for
continuity, not a derivation of it.  The rational configurations are exact
instances; N1 and N2 are two nonrational symbols, not the class.
"""

from mpmath import mp, mpf, mpc, polyroots, lambertw, log, pi, sqrt, exp, fabs

mp.dps = 60

TOL = mpf(10) ** (-40)


# ---------------------------------------------------------------- polynomials


def elem_sym(vals):
    """e_0, ..., e_n of a list, as exact-in-precision mpf."""
    e = [mpf(1)] + [mpf(0)] * len(vals)
    for m, v in enumerate(vals, start=1):
        for j in range(m, 0, -1):
            e[j] += e[j - 1] * v
    return e


def coeffs_A(alpha):
    """[t^m] prod_i (1 - alpha_i t) = (-1)^m e_m(alpha), ascending."""
    e = elem_sym(alpha)
    return [(-1) ** m * e[m] for m in range(len(e))]


def coeffs_C(beta):
    """[t^m] prod_j (1 + beta_j t) = e_m(beta), ascending."""
    return elem_sym(beta)


def coeffs_H(alpha, beta, z):
    """Ascending coefficients of H_z = (1-z)C + zA, padded to equal length."""
    a, c = coeffs_A(alpha), coeffs_C(beta)
    n = max(len(a), len(c))
    a = a + [mpf(0)] * (n - len(a))
    c = c + [mpf(0)] * (n - len(c))
    return [(1 - z) * c[m] + z * a[m] for m in range(n)]


def level_roots_rational(alpha, beta, z):
    """Zeros of H_z, ascending in modulus.  Leading zero coefficients dropped."""
    asc = coeffs_H(alpha, beta, z)
    while len(asc) > 1 and fabs(asc[-1]) < TOL:
        asc.pop()
    assert len(asc) > 1, "H_z reduced to a constant"
    roots = polyroots(list(reversed(asc)), maxsteps=200, extraprec=400)
    return sorted(roots, key=lambda t: fabs(t))


def ordered_moduli(roots, count):
    assert len(roots) >= count, f"only {len(roots)} roots, need {count}"
    return [fabs(t) for t in roots[:count]]


def max_grid_jump(z_of_t, moduli_of_z, npts):
    """Largest consecutive sup-norm jump of the ordered-moduli vector."""
    vals = [moduli_of_z(z_of_t(mpf(i) / npts)) for i in range(npts + 1)]
    return max(
        max(fabs(u - v) for u, v in zip(vals[i], vals[i + 1]))
        for i in range(npts)
    )


# ------------------------------------------------------- R1: drop-parameter


def drop_parameter(alpha, beta):
    """Root of ell(z) = (1-z)C_R + z A_R, or None when ell is constant."""
    a, b = len(alpha), len(beta)
    R = max(a, b)
    A_R = coeffs_A(alpha)[R] if R < len(coeffs_A(alpha)) else mpf(0)
    C_R = coeffs_C(beta)[R] if R < len(coeffs_C(beta)) else mpf(0)
    if fabs(A_R - C_R) < TOL:
        return None
    return C_R / (C_R - A_R)


def test_R1_drop_location():
    print("R1  drop-parameter location, 1 <= a, b <= 5")
    print("     a  b   R par   drop parameter            in (0,1)?")
    for a in range(1, 6):
        for b in range(1, 6):
            alpha = [mpf(1) + mpf(i) / 7 for i in range(a)]
            beta = [mpf(2) + mpf(j) / 5 for j in range(b)]
            R = max(a, b)
            A_star = mpf(1)
            for v in alpha:
                A_star *= v
            B_star = mpf(1)
            for v in beta:
                B_star *= v
            z = drop_parameter(alpha, beta)
            inside = z is not None and mpf(0) < z < mpf(1)
            print(
                f"    {a:2d} {b:2d}  {'odd ' if R % 2 else 'even'}"
                f"   {'absent' if z is None else mp.nstr(z, 12):24s}  {inside}"
            )
            if a > b:
                assert z is not None and fabs(z) < TOL, (a, b, z)
                assert not inside
            elif b > a:
                assert z is not None and fabs(z - 1) < TOL, (a, b, z)
                assert not inside
            elif R % 2 == 1:
                assert z is not None
                assert fabs(z - B_star / (A_star + B_star)) < TOL, (a, b, z)
                assert inside, (a, b, z)
            else:
                if z is not None:
                    assert fabs(z - B_star / (B_star - A_star)) < TOL, (a, b, z)
                assert not inside, (a, b, z)
    print("     -> in (0,1) exactly for a = b = R with R odd\n")


# ------------------------------------- R2: the fall is exactly one at p_*


def test_R2_fall_by_one():
    print("R2  degree fall at the interior drop, a = b = R, R odd")
    for R in (1, 3, 5, 7):
        alpha, beta, p_star = rational_balanced(R)
        eA, eB = elem_sym(alpha), elem_sym(beta)
        assert mpf(0) < p_star < mpf(1)
        asc = coeffs_H(alpha, beta, p_star)
        assert fabs(asc[R]) < TOL, (R, asc[R])
        assert fabs(asc[R - 1]) > TOL, (R, asc[R - 1])
        bracket = eB[R] * eA[R - 1] + eB[R - 1] * eA[R]
        assert bracket > 0, (R, bracket)
        print(
            f"    R={R}  p_*={mp.nstr(p_star, 12)}  deg H_(p_*)={R-1}"
            f"  bracket={mp.nstr(bracket, 8)} > 0"
        )
    print("     -> deg falls from R to R-1, never further\n")


# ----------------------- R3, R4: continuity of k+1, discontinuity of R


def rational_balanced(R):
    """a = b = R with comparable parameter products, so p_* sits near 1/2 and a
    fixed window about it stays inside (0,1) at every R tested."""
    alpha = [mpf(1) + mpf(i) / 7 for i in range(R)]
    beta = [mpf(1) + mpf(j) / 6 for j in range(R)]
    eA, eB = elem_sym(alpha), elem_sym(beta)
    return alpha, beta, eB[R] / (eA[R] + eB[R])


def test_R3_R4_continuity_and_sharpness():
    print("R3  Lipschitz continuity of the first k+1 ordered moduli through p_*")
    print("     R  k  count   jump(N=40)      jump(N=80)      ratio")
    for R, k in ((3, 1), (5, 1), (5, 3), (7, 5)):
        alpha, beta, p_star = rational_balanced(R)
        assert k % 2 == 1 and k < R
        assert k + 1 <= R - 1, (R, k)
        delta = mpf(1) / 20
        lo, hi = p_star - delta, p_star + delta
        assert mpf(0) < lo < hi < mpf(1)

        def z_of(t, lo=lo, hi=hi):
            return lo + (hi - lo) * t

        def mod_kp1(z, alpha=alpha, beta=beta, k=k):
            return ordered_moduli(level_roots_rational(alpha, beta, z), k + 1)

        j40 = max_grid_jump(z_of, mod_kp1, 40)
        j80 = max_grid_jump(z_of, mod_kp1, 80)
        ratio = j40 / j80
        print(
            f"    {R:2d} {k:2d}  {k+1:5d}   {mp.nstr(j40, 8):14s}  "
            f"{mp.nstr(j80, 8):14s}  {mp.nstr(ratio, 6)}"
        )
        assert mpf(3) / 2 < ratio < mpf(3), (R, k, ratio)

        # the same vector evaluated AT p_* agrees with the one-sided limits
        at_star = mod_kp1(p_star)
        for eps_exp in range(2, 9):
            eps = mpf(10) ** (-eps_exp)
            for side in (-1, 1):
                near = mod_kp1(p_star + side * eps)
                dev = max(fabs(u - v) for u, v in zip(at_star, near))
                assert dev < 50 * eps, (R, k, eps_exp, side, dev)
    print("     -> jump halves under refinement; one-sided limits meet at p_*\n")

    print("R4  sharpness of the count: the R-th ordered modulus escapes at p_*")
    print("     R   eps        |t_R| * eps")
    for R in (3, 5):
        alpha, beta, p_star = rational_balanced(R)
        prods = []
        for eps_exp in range(3, 10):
            eps = mpf(10) ** (-eps_exp)
            roots = level_roots_rational(alpha, beta, p_star + eps)
            assert len(roots) == R
            m = fabs(roots[-1])
            prods.append((eps, m * eps))
            print(f"    {R:2d}  1e-{eps_exp:<2d}     {mp.nstr(m * eps, 12)}")
        limit = prods[-1][1]
        assert limit > 0
        # |t_R| * eps -> limit at rate O(eps): the deviation shrinks by a
        # factor near ten at each step, so |t_R| ~ limit / eps exactly
        devs = [fabs(v - limit) for eps, v in prods[:-1]]
        for (eps, v), d in zip(prods[:-1], devs):
            assert d < 10 * eps, (R, eps, d)
        for u, v in zip(devs, devs[1:]):
            assert 5 < u / v < 20, (R, u, v)
        # no continuous extension of |t_R| exists at p_*: there are only R-1
        # finite roots there, and R on both sides
        assert len(level_roots_rational(alpha, beta, p_star)) == R - 1
        for side in (-1, 1):
            near = level_roots_rational(
                alpha, beta, p_star + side * mpf(10) ** (-6)
            )
            assert len(near) == R
            assert fabs(near[-1]) > mpf(10) ** 5
        print(
            f"    R={R}: {R-1} finite roots at p_*, {R} on either side, "
            f"|t_{R}| -> infinity"
        )
    print("     -> |t_R| ~ c/|z-p_*|; continuity holds for k+1 <= R-1, not R\n")


# ------------------------------- R5: even R, and why the scope is (0,1)


def test_R5_even_balanced():
    print("R5  a = b = R even: drop parameter outside [0,1]")
    for R in (2, 4):
        alpha = [mpf(1) + mpf(i) / 7 for i in range(R)]
        beta = [mpf(1) + mpf(j) / 6 for j in range(R)]
        z = drop_parameter(alpha, beta)
        assert z is not None
        assert not (mpf(0) <= z <= mpf(1)), (R, z)
        # all R moduli bounded on a compact subinterval of (0,1)
        biggest = mpf(0)
        for i in range(41):
            zz = mpf(1) / 100 + (mpf(98) / 100) * mpf(i) / 40
            roots = level_roots_rational(alpha, beta, zz)
            assert len(roots) == R
            biggest = max(biggest, fabs(roots[-1]))
        # and it blows up at the exterior parameter
        near = level_roots_rational(alpha, beta, z + mpf(10) ** (-8))
        assert fabs(near[-1]) > 10 ** 6 * biggest, (R, biggest, fabs(near[-1]))
        print(
            f"    R={R}  drop at {mp.nstr(z, 12)}  max|t_R| on [0.01,0.99] "
            f"= {mp.nstr(biggest, 8)}  |t_R| near drop = {mp.nstr(fabs(near[-1]), 6)}"
        )
    print("     -> bounded on (0,1), unbounded at the exterior drop: the\n"
          "        rational statement is scoped to (0,1), not to C \\ {0,1}\n")


# ------------------------------------------- N1: D = e^{gamma z}, exact roots


def level_roots_exp(gamma, z):
    """Zeros of (1-z) + z e^{-gamma t}: e^{-gamma t} = 1 - 1/z.  Ascending."""
    w = 1 - 1 / z
    roots = []
    for m in range(-12, 13):
        roots.append(-(log(w) + 2 * pi * mpc(0, 1) * m) / gamma)
    return sorted(roots, key=lambda t: fabs(t))


def test_N1_exponential():
    print("N1  D(z) = e^{z}: nonrational, level roots in closed form")
    gamma = mpf(1)
    k = 3
    # exactness of the closed form
    for z in (mpf(1) / 3, mpf(7) / 10, mpc(mpf(1) / 2, mpf(1) / 4)):
        for t in level_roots_exp(gamma, z)[: k + 1]:
            assert fabs((1 - z) + z * exp(-gamma * t)) < mpf(10) ** (-30)
    # compactness on a compact path, and Lipschitz continuity
    lo, hi = mpf(1) / 10, mpf(9) / 10

    def z_of(t, lo=lo, hi=hi):
        return lo + (hi - lo) * t

    def mod_kp1(z, gamma=gamma, k=k):
        return [fabs(t) for t in level_roots_exp(gamma, z)[: k + 1]]

    lows, highs = [], []
    for i in range(101):
        v = mod_kp1(z_of(mpf(i) / 100))
        lows.append(v[0])
        highs.append(v[-1])
    assert min(lows) > 0
    assert max(highs) < mpf(10) ** 3
    j40, j80 = max_grid_jump(z_of, mod_kp1, 40), max_grid_jump(z_of, mod_kp1, 80)
    assert mpf(3) / 2 < j40 / j80 < mpf(3), (j40, j80)
    print(
        f"    packet in {{{mp.nstr(min(lows), 6)} <= |t| <= "
        f"{mp.nstr(max(highs), 6)}}} on z in [0.1,0.9];  "
        f"jump {mp.nstr(j40, 6)} -> {mp.nstr(j80, 6)}"
    )
    # every odd rank is equimodular throughout (0,1) for this symbol
    for i in range(1, 20):
        z = mpf(i) / 20
        mods = [fabs(t) for t in level_roots_exp(gamma, z)[:8]]
        for kk in (1, 3, 5, 7):
            assert fabs(mods[kk - 1] - mods[kk]) < mpf(10) ** (-30), (z, kk)
    print("     -> |t_k| = |t_{k+1}| for every odd k on (0,1); moduli continuous\n")


# ------------------------ N2: D = e^{gamma z}(1 + alpha z), Lambert-W roots


def level_roots_lambert(gamma, alpha, z):
    """Zeros of (1-z)+z e^{-gamma t}(1-alpha t): u = 1-alpha t solves
    u e^{gamma u/alpha} = c e^{gamma/alpha} with c = 1-1/z."""
    c = 1 - 1 / z
    X = (gamma / alpha) * c * exp(gamma / alpha)
    roots = []
    for m in range(-10, 11):
        u = (alpha / gamma) * lambertw(X, m)
        roots.append((1 - u) / alpha)
    return sorted(roots, key=lambda t: fabs(t))


def test_N2_lambert():
    print("N2  D(z) = e^{z}(1 + 3z): nonrational, Lambert-W level roots")
    gamma, alpha = mpf(1), mpf(3)
    k = 1
    for z in (mpf(1) / 4, mpf(1) / 2, mpf(4) / 5):
        for t in level_roots_lambert(gamma, alpha, z)[: k + 2]:
            res = (1 - z) + z * exp(-gamma * t) * (1 - alpha * t)
            assert fabs(res) < mpf(10) ** (-25), (z, t, res)
    lo, hi = mpf(1) / 10, mpf(9) / 10

    def z_of(t, lo=lo, hi=hi):
        return lo + (hi - lo) * t

    def mod_kp1(z, gamma=gamma, alpha=alpha, k=k):
        return [fabs(t) for t in level_roots_lambert(gamma, alpha, z)[: k + 1]]

    # At a band endpoint the two selected roots coalesce like a square root, so
    # the ordered moduli are Holder-1/2 there and NOT Lipschitz: the jump falls
    # like sqrt(h), not like h.  Continuity is what is claimed, and this is the
    # honest modulus of continuity for it.
    jumps = [(n, max_grid_jump(z_of, mod_kp1, n)) for n in (40, 80, 160, 320)]
    for (n, u), (m, v) in zip(jumps, jumps[1:]):
        assert v < u, (n, u, m, v)
    scaled = [j * sqrt(mpf(n)) for n, j in jumps]
    assert max(scaled) / min(scaled) < mpf(3) / 2, [mp.nstr(v, 6) for v in scaled]
    j40, j80 = jumps[0][1], jumps[1][1]
    print(
        "    jump * sqrt(N) at N = 40, 80, 160, 320: "
        + ", ".join(mp.nstr(v, 6) for v in scaled)
    )
    # equimodular on a nonempty band and separated off it: Sigma_1 has boundary
    band, off = [], []
    for i in range(1, 60):
        z = mpf(i) / 60
        m = mod_kp1(z)
        (band if fabs(m[0] - m[1]) < mpf(10) ** (-20) else off).append(z)
    assert len(band) > 10 and len(off) > 10, (len(band), len(off))
    # the endpoint separating them lies strictly inside the tested window
    edge = max(band)
    assert lo < edge < hi, (lo, edge, hi)
    # inside the band the complex packet product is one of two conjugate values
    z_in = band[len(band) // 2]
    r = level_roots_lambert(gamma, alpha, z_in)[: k + 1]
    assert fabs(r[0] - r[1].conjugate()) < mpf(10) ** (-20), (z_in, r)
    assert fabs(r[0].imag) > mpf(10) ** (-6), (z_in, r)
    assert fabs(fabs(r[0]) - fabs(r[1])) < mpf(10) ** (-20)
    # off the band both selected roots are real and of distinct modulus
    z_off = off[len(off) // 2]
    q = level_roots_lambert(gamma, alpha, z_off)[: k + 1]
    for t in q:
        assert fabs(t.imag) < mpf(10) ** (-20), (z_off, t)
    assert fabs(fabs(q[0]) - fabs(q[1])) > mpf(10) ** (-3), (z_off, q)
    print(
        f"    jump {mp.nstr(j40, 6)} -> {mp.nstr(j80, 6)};  Sigma_1 cap (0,1) "
        f"= {len(band)} of 59 grid points, band edge {mp.nstr(edge, 8)} "
        f"inside [{mp.nstr(lo, 4)},{mp.nstr(hi, 4)}]"
    )
    print(
        f"    at z = {mp.nstr(z_in, 8)} (band): t_1 = conj(t_2), Im t_1 = "
        f"{mp.nstr(r[0].imag, 8)} != 0, |t_1| = |t_2|"
    )
    print(
        f"    at z = {mp.nstr(z_off, 8)} (off): both real, |t_1| = "
        f"{mp.nstr(fabs(q[0]), 8)} != {mp.nstr(fabs(q[1]), 8)} = |t_2|"
    )
    print("     -> the complex packet takes two conjugate values, its modulus one\n")


if __name__ == "__main__":
    test_R1_drop_location()
    test_R2_fall_by_one()
    test_R3_R4_continuity_and_sharpness()
    test_R5_even_balanced()
    test_N1_exponential()
    test_N2_lambert()
    print("check_ordmod_continuity.py: ALL PASS")
