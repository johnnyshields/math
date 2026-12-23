"""eq:PickR at an infinite family: which form converges, and why.

`PickInfinite.edreiRInf` sums the paper's own coordinates,

    R(z) = gamma z + sum_i m_i z/(x_i - z) + sum_j n_j z/(z + y_j),

and `summable_pickTerm` says the Schoenberg-Edrei condition `sum_i m_i/|x_i| < infinity` is by
itself enough to make it converge off the poles.  Four things are checked, and three of them are
about hypotheses that could have been dropped or added by mistake.

1.  **The paper's coordinates converge; the UNregularized partial fractions do not.**  Each
    summand `m z/(x - z)` is asymptotically `m z/x`, so `sum m_i/x_i < infinity` is exactly right.
    The bare partial fraction `m x/(x - z)` has lost the factor that decays: its terms tend to `m`,
    so the series diverges however fast the `x_i` grow.

    What this does **not** say -- and an earlier reading of it did -- is that the paper's
    coordinates are a third form needing no regularization.  Item 6 below shows they *are* the
    regularized form: `m z/(x - z) = (m x)(1/(x - z) - 1/x)` identically.  The paper writes the
    constant `-c/l` inside the summand instead of beside it, which is why nothing has to be
    subtracted afterwards.

2.  **`|x_i| -> infinity` is a consequence, not a hypothesis.**  Multiplicities are integers, so
    wherever `m_i >= 1` the summand dominates `1/|x_i|` and convergence forces `|x_i| -> infinity`
    there, while `m_i = 0` zeroes the term.  Checked on a family that is bounded on the `m_i = 0`
    indices and unbounded only where `m_i >= 1`: the series still converges.

3.  **`x_i != 0` cannot be dropped.**  At `x = 0` the summand is the constant `-m`, so a family
    with infinitely many `x_i = 0` gives a divergent series.  In Lean the quotient `m/|x|` is `0`
    at `x = 0` by the division convention, so the summability hypothesis would be *satisfied* by
    that family -- the statement would be false without `x_i != 0`.  The partial sums are exhibited
    growing linearly.

4.  **`Im R = Im z * R'`** with `R'` the weight of eq:Rprime, and `R' > 0`, so `R` is a Pick
    function on the upper half-plane.  Checked against the truncated series at several `z`.

5.  **The factorization identity** `-z f'/f = R` for
    `f(z) = e^{-gamma z} prod (1 - z/x_i) / prod (1 + z/y_j)`, which is what
    `neg_mul_logDeriv_edreiProductInf` states.  Checked against `f'` computed numerically from the
    truncated product rather than from the series, so the two sides are reached by different
    routes.  This is the item that would catch a sign slip in `gamma`, or the pole product built at
    `+y_j` instead of the reflected `-y_j`; both are exhibited failing.

6.  **A summand of eq:PickR is a regularized partial fraction**, which is
    `PickInfinite.pickTerm_eq_regularized` and is what lets
    `Shields.eq_affine_add_regularizedParts_of_pick` apply to `edreiRInf` with no change of
    coordinates: `m z/(x - z) = (m x)(1/(x - z) - 1/x)`, with the weight `c = m x` -- the same
    `atomWeight` the finite case uses.  Checked as an identity over a grid of `x`, `m`, `z`
    including a negative `x`, since the pole family enters at the reflected point.

The reflection `n z/(z + y) = -(n z/((-y) - z))` used by `pickTerm_pole` is checked as an identity
at the same points, since it is what lets one summand lemma serve both families.
"""

import mpmath as mp

mp.mp.dps = 40

GAMMA = mp.mpf(1) / 2
NTERMS = 4000


def x_geom(i):
    """A Schoenberg-Edrei family: x_i = 2^i, so sum 1/x_i = 2 < infinity."""
    return mp.mpf(2) ** i


def term(x, m, z):
    """pickTerm x m z = m z/(x - z)."""
    return m * z / (x - z)


def partial_fraction_term(x, m, z):
    """The partial-fraction summand m x/(x - z), which has lost the decaying factor."""
    return m * x / (x - z)


def main():
    print(__doc__)

    Z = mp.mpc("0.3", "1.7")

    # ---------------------------------------------------------------- 1
    print("1. The paper's coordinates converge; the partial-fraction ones do not.")
    tail = [abs(term(x_geom(i), 1, Z)) for i in (10, 20, 30, 40)]
    pf = [abs(partial_fraction_term(x_geom(i), 1, Z)) for i in (10, 20, 30, 40)]
    for i, t, p in zip((10, 20, 30, 40), tail, pf):
        print(f"   i = {i:3d}:  |m z/(x-z)| = {mp.nstr(t, 6):<14}"
              f"  |m x/(x-z)| = {mp.nstr(p, 6)}")
    assert tail[-1] < tail[0] * mp.mpf(10) ** -8, "the paper's summand must decay"
    assert abs(pf[-1] - 1) < mp.mpf(10) ** -8, \
        f"the partial-fraction summand must tend to m = 1, got {pf[-1]}"
    # partial sums: one settles, the other grows linearly
    s_paper = mp.fsum([term(x_geom(i), 1, Z) for i in range(NTERMS)])
    s_paper_half = mp.fsum([term(x_geom(i), 1, Z) for i in range(NTERMS // 2)])
    assert abs(s_paper - s_paper_half) < mp.mpf(10) ** -30, \
        "the paper's series must have settled by half the terms"
    s_pf = abs(mp.fsum([partial_fraction_term(x_geom(i), 1, Z) for i in range(200)]))
    s_pf_half = abs(mp.fsum([partial_fraction_term(x_geom(i), 1, Z) for i in range(100)]))
    print(f"   partial sums: paper {mp.nstr(s_paper, 10)} (settled),"
          f"  partial fraction |S_100| = {mp.nstr(s_pf_half, 6)},"
          f" |S_200| = {mp.nstr(s_pf, 6)}")
    assert s_pf > s_pf_half * mp.mpf("1.9"), \
        "the partial-fraction partial sums must grow about linearly"

    # ---------------------------------------------------------------- 2
    print()
    print("2. |x_i| -> infinity is a consequence: it is only forced where m_i >= 1.")
    # bounded x wherever m = 0, unbounded only where m >= 1
    def x_mixed(i):
        return mp.mpf(1) / 3 if i % 2 == 0 else mp.mpf(2) ** (i // 2)

    def m_mixed(i):
        return 0 if i % 2 == 0 else 1

    sm = mp.fsum([m_mixed(i) / abs(x_mixed(i)) for i in range(200)])
    s2 = mp.fsum([term(x_mixed(i), m_mixed(i), Z) for i in range(2 * NTERMS)])
    s2h = mp.fsum([term(x_mixed(i), m_mixed(i), Z) for i in range(NTERMS)])
    print(f"   sum m_i/|x_i| = {mp.nstr(sm, 8)} (finite), and the x_i are bounded on the")
    print(f"   m_i = 0 indices; the series still settles: |S_2N - S_N| ="
          f" {mp.nstr(abs(s2 - s2h), 4)}")
    assert abs(s2 - s2h) < mp.mpf(10) ** -30, "the series must converge on the mixed family"
    assert min(abs(x_mixed(i)) for i in range(0, 200, 2)) < 1, \
        "the m = 0 indices must actually be bounded, or the check is empty"

    # ---------------------------------------------------------------- 3
    print()
    print("3. x_i != 0 cannot be dropped: at x = 0 the summand is the constant -m.")
    t0 = term(mp.mpf(0), 1, Z)
    print(f"   term at x = 0: {mp.nstr(t0, 8)}   (= -m, independent of z)")
    assert abs(t0 + 1) < mp.mpf(10) ** -30, f"expected -1, got {t0}"
    for N in (100, 200, 400):
        S = abs(mp.fsum([term(mp.mpf(0), 1, Z) for _ in range(N)]))
        print(f"   partial sum over {N:4d} such indices: {mp.nstr(S, 6)}")
    S1 = abs(mp.fsum([term(mp.mpf(0), 1, Z) for _ in range(200)]))
    S2 = abs(mp.fsum([term(mp.mpf(0), 1, Z) for _ in range(400)]))
    assert abs(S2 - 2 * S1) < mp.mpf(10) ** -20, "the divergence must be linear"
    print("   so a family with infinitely many x_i = 0 diverges, while Lean's m/|x| = 0 at")
    print("   x = 0 would report the summability hypothesis as satisfied.  Hence the guard.")

    # ---------------------------------------------------------------- 4
    print()
    print("4. Im R = Im z * R', with R' > 0: the Pick property.")
    for z in (mp.mpc("0.3", "1.7"), mp.mpc("-2.5", "0.4"), mp.mpc(0, 3),
              mp.mpc("5.0", "0.01")):
        R = GAMMA * z
        W = GAMMA
        for i in range(NTERMS):
            x, y = x_geom(i), x_geom(i)
            R += term(x, 1, z) + 1 * z / (z + y)
            W += x / abs(x - z) ** 2 + y / abs(z + y) ** 2
        lhs, rhs = mp.im(R), mp.im(z) * W
        print(f"   z = {mp.nstr(z, 6):<18} Im R = {mp.nstr(lhs, 10):<16}"
              f" Im z * R' = {mp.nstr(rhs, 10)}   R' = {mp.nstr(W, 8)}")
        assert abs(lhs - rhs) < mp.mpf(10) ** -25, f"Im R != Im z * R' at {z}"
        assert W > 0, "the weight must be positive"
        if mp.im(z) > 0:
            assert lhs > 0, "Im R must be positive in the open upper half-plane"

    # the reflection identity, which is what lets one summand lemma serve both families
    print()
    print("   the reflection n z/(z+y) = -(n z/((-y) - z)), used by pickTerm_pole:")
    worst = mp.mpf(0)
    for z in (mp.mpc("0.3", "1.7"), mp.mpc("-2.5", "0.4"), mp.mpc(0, 3)):
        for y in (mp.mpf(1), mp.mpf(7), mp.mpf(1) / 4):
            worst = max(worst, abs(2 * z / (z + y) - (-term(-y, 2, z))))
    print(f"   worst residual over the sample: {mp.nstr(worst, 4)}")
    assert worst < mp.mpf(10) ** -30, f"the reflection identity failed by {worst}"

    # ---------------------------------------------------------------- 5
    print()
    print("5. The factorization identity -z f'/f = R, against a numerical derivative.")
    NPROD = 60          # the tail beyond this is below the working precision

    def f_trunc(z, gam=GAMMA, sign_pole=1):
        """e^{-gamma z} prod (1 - z/x_i) / prod (1 + sign_pole * z/y_j), truncated."""
        out = mp.e ** (-gam * z)
        for i in range(NPROD):
            out *= (1 - z / x_geom(i)) / (1 + sign_pole * z / x_geom(i))
        return out

    def R_series(z, gam=GAMMA):
        out = gam * z
        for i in range(NPROD):
            out += term(x_geom(i), 1, z) + z / (z + x_geom(i))
        return out

    for z in (mp.mpc("0.3", "1.7"), mp.mpc("-2.5", "0.4"), mp.mpc(0, 3)):
        lhs = -z * mp.diff(f_trunc, z) / f_trunc(z)
        rhs = R_series(z)
        err = abs(lhs - rhs)
        print(f"   z = {mp.nstr(z, 6):<18} -z f'/f = {mp.nstr(lhs, 12):<28} R = {mp.nstr(rhs, 12)}"
              f"   |diff| = {mp.nstr(err, 4)}")
        assert err < mp.mpf(10) ** -20, f"the factorization identity failed by {err} at {z}"

    # the two conventions that could have been wrong, exhibited failing
    z0 = mp.mpc("0.3", "1.7")
    bad_gamma = abs(-z0 * mp.diff(lambda w: f_trunc(w, gam=-GAMMA), z0)
                    / f_trunc(z0, gam=-GAMMA) - R_series(z0))
    bad_pole = abs(-z0 * mp.diff(lambda w: f_trunc(w, sign_pole=-1), z0)
                   / f_trunc(z0, sign_pole=-1) - R_series(z0))
    print(f"   with gamma's sign flipped the identity misses by {mp.nstr(bad_gamma, 6)},")
    print(f"   with the pole product at +y_j instead of the reflected -y_j, by"
          f" {mp.nstr(bad_pole, 6)};")
    print("   so neither convention is free.")
    assert bad_gamma > mp.mpf("0.1"), "the gamma sign must be load-bearing"
    assert bad_pole > mp.mpf("0.1"), "the pole reflection must be load-bearing"

    # ---------------------------------------------------------------- 6
    print()
    print("6. A summand of eq:PickR IS a regularized partial fraction, weight c = m x.")
    worst_reg = mp.mpf(0)
    for xv in (mp.mpf(2), mp.mpf(7), mp.mpf(1) / 3, mp.mpf(-5)):
        for mv in (1, 3, 7):
            for zv in (mp.mpc("0.3", "1.7"), mp.mpc("-2.5", "0.4"), mp.mpc(0, 3),
                       mp.mpc("1.1", "-0.2")):
                lhs = mv * zv / (xv - zv)
                rhs = (mv * xv) * (1 / (xv - zv) - 1 / xv)
                worst_reg = max(worst_reg, abs(lhs - rhs))
    print(f"   worst |m z/(x-z) - (m x)(1/(x-z) - 1/x)| over the grid ="
          f" {mp.nstr(worst_reg, 6)}")
    assert worst_reg < mp.mpf(10) ** -30, f"the regularization identity failed by {worst_reg}"
    print("   and the two forms separate exactly where it matters, as x grows:")
    for i in (10, 20, 30):
        xv, zv = x_geom(i), mp.mpc("0.3", "1.7")
        bare = abs(1 * xv / (xv - zv))
        reg = abs(1 * xv * (1 / (xv - zv) - 1 / xv))
        print(f"     x = 2^{i:<3} unregularized c/(l-u) = {mp.nstr(bare, 8):<12}"
              f" regularized = {mp.nstr(reg, 8)}")
    xv, zv = x_geom(30), mp.mpc("0.3", "1.7")
    assert abs(abs(1 * xv / (xv - zv)) - 1) < mp.mpf(10) ** -8, \
        "the unregularized term must tend to c/l = m"
    assert abs(1 * xv * (1 / (xv - zv) - 1 / xv)) < mp.mpf(10) ** -8, \
        "the regularized term must tend to 0"

    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
