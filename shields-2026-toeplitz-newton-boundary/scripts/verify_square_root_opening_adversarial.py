r"""Paper section 4 (Möbius collapse and universal point-to-band opening) -- sec:mobius-opening.

Adversarial re-verification of the proposal for section 4
(lem:mobius-quadratic-packet + the rewritten proof of thm:square-root-opening).

Independent of scripts/verify_mobius_defect_and_opening.py: every identity is
re-derived from the raw parameter lists rather than from aggregate symbols,
and every rate is fitted on configurations that BREAK the crossed-family
degeneracy a*E_A = b*E_C, include gamma > 0, and include long residual tails.

Parts
  A. exact transverse identity for d(D), re-derived from explicit parameter
     lists (no aggregate substitution), plus the E^1 coefficient.
  B. the target paper's current  d = A B E + O(E^2)  is FALSE under the
     theorem's own hypotheses (alpha_1 -> A only): explicit counter-sequence.
  C. the critical equation of eq:PickR CARRIES a gamma term; the display
     eq:critical-equation in the target omits it, and the omission is
     load-bearing for the residual balance E in the same paragraph.
  D. r^2 identity, crossed-family specialization p_0 = m_eps, r = eta_eps/2,
     and the exactness of the linear coefficient p_0 - p.
  E. normal-form remainder rate, sup over |s| = 2, on asymmetric residual
     configurations (a E_A != b E_C), with gamma > 0 and with a 40-term tail.
  F. edge expansion p_pm = p_0 +- 2r + O(E) and tau_pm = +- r^{-1}(1+O(E^{1/2})).
  G. residual zeros/poles have modulus >= E^{-1}; |tau_pm| ~ E^{-1/2}.
  H. phase error sup_x |arg zeta_D(x) - arccos x|: interior rate, edge rate,
     and whether the claimed uniform O(E^{1/4}) is valid / sharp.
  J. derivative remainders (j<=1, l<=2) and the interior density rate.
  K. edge cases with E_A*E_C = 0, including the pure-gamma symbol.
  I. active switching set = [p_-, p_+]: |t_1(p)| != |t_2(p)| off that interval.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def hdr(s):
    print("\n" + "=" * 72)
    print(s)
    print("=" * 72)


# --------------------------------------------------------------------- A
def part_A():
    hdr("A. exact transverse identity for d(D), from explicit parameter lists")

    # Two residual factors per side plus gamma, all independent symbols.
    a, b, g, a2, a3, b2, b3 = sp.symbols("a b gamma a2 a3 b2 b3", positive=True)
    al = [a, a2, a3]
    be = [b, b2, b3]

    # log D = gamma z + sum log(1+alpha_i z) - sum log(1-beta_j z)
    c1 = g + sum(al) + sum(be)
    c2 = (sum(x**2 for x in be) - sum(x**2 for x in al)) / 2
    c3 = (sum(x**3 for x in al) + sum(x**3 for x in be)) / 3

    # d_r from c_r via D = exp(log D); normalized slice imposes c1 = 1.
    d1 = c1
    d2 = c2 + c1**2 / 2
    d3 = c3 + c1 * c2 + c1**3 / 6
    defect = (d2**2 - d1 * d3) / d1**4

    EA = g + a2 + a3
    EC = b2 + b3
    E = EA + EC
    s = a + b
    A2 = a2**2 + a3**2
    C2 = b2**2 + b3**2
    A3 = a2**3 + a3**3
    C3 = b2**3 + b3**3

    claimed = (
        a * b * s * E
        + E**2 * (3 * s**2 + 2 * s + 1) / 12
        + (b**2 - a**2) * (C2 - A2) / 2
        + (C2 - A2) ** 2 / 4
        - (A3 + C3) / 3
    )

    # Impose the slice c1 = 1, i.e. a + b = 1 - E, by eliminating b.
    sub = {b: 1 - E - a}
    diff = sp.simplify(sp.expand(defect.subs(sub) - claimed.subs(sub)))
    print("defect - claimed  (on the slice) =", diff)
    assert diff == 0, diff

    # E^1 coefficient along an arbitrary direction: distribute E as
    # EA = theta*E (split t between a2,a3), EC = (1-theta)*E, and let the
    # deficit be shared between a and b by an arbitrary parameter c.
    A0, th, t, cc, Eps = sp.symbols("A0 theta t c epsilon", positive=True)
    subs_dir = {
        g: 0,
        a2: th * t * Eps,
        a3: th * (1 - t) * Eps,
        b2: (1 - th) * cc * Eps,
        b3: (1 - th) * (1 - cc) * Eps,
        a: A0 - cc * Eps,
        b: 1 - A0 - (1 - cc) * Eps,
    }
    # check that slice is respected
    slice_res = sp.simplify(c1.subs(subs_dir) - 1)
    print("slice residual  c1 - 1 =", slice_res)
    assert slice_res == 0

    d_dir = sp.series(sp.simplify(defect.subs(subs_dir)), Eps, 0, 2).removeO()
    lin = sp.simplify(sp.expand(d_dir).coeff(Eps, 1))
    print("E^0 coefficient =", sp.simplify(sp.expand(d_dir).coeff(Eps, 0)))
    print("E^1 coefficient =", sp.factor(lin))
    assert sp.simplify(lin - A0 * (1 - A0)) == 0
    print("=> E^1 coefficient is A0(1-A0) = A B, direction-free.  OK")


# --------------------------------------------------------------------- B
def part_B():
    hdr("B. the target's  d = A B E + O(E^2)  is false under alpha_1 -> A alone")

    # alpha_1 = A + sqrt(E) (allowed: only convergence is assumed), one residual
    # numerator factor of size E, beta_1 = 1 - E - alpha_1.
    A0 = mp.mpf("0.4")
    rows = []
    for k in range(2, 9):
        E = mp.mpf(10) ** (-k)
        a = A0 + mp.sqrt(E)
        b = 1 - E - a
        al = [a, E]
        be = [b]
        c1 = mp.fsum(al) + mp.fsum(be)
        c2 = (mp.fsum([x**2 for x in be]) - mp.fsum([x**2 for x in al])) / 2
        c3 = (mp.fsum([x**3 for x in al]) + mp.fsum([x**3 for x in be])) / 3
        assert abs(c1 - 1) < mp.mpf(10) ** (-40)
        d = c2**2 - c3 + mp.mpf(1) / 12
        err_AB = abs(d - A0 * (1 - A0) * E)  # claimed  A B E + O(E^2)
        err_ab = abs(d - a * b * E)  # alternative  a b  E + O(E^2)
        rows.append((E, err_AB / E**2, err_ab / E**2))
        print(
            f"E=1e-{k}:  |d - AB*E|/E^2 = {mp.nstr(err_AB / E**2, 6):>12}"
            f"   |d - a*b*E|/E^2 = {mp.nstr(err_ab / E**2, 6):>12}"
        )
    # AB form: the ratio blows up like E^{-1/2}; ab form: bounded.
    assert rows[-1][1] / rows[0][1] > 100, "AB remainder should not be O(E^2)"
    assert max(float(r[2]) for r in rows) < 10, "ab remainder should be O(E^2)"
    print("=> d = AB*E + O(E^2) fails (remainder ~ E^{3/2}); d = a*b*E + O(E^2) holds.")


# --------------------------------------------------------------------- C
def part_C():
    hdr("C. the critical equation carries gamma; eq:critical-equation omits it")

    t, g = sp.symbols("t gamma", positive=True)
    a1, a2, b1, b2 = sp.symbols("alpha_1 alpha_2 beta_1 beta_2", positive=True)
    f = sp.exp(-g * t) * (1 - a1 * t) * (1 - a2 * t) / ((1 + b1 * t) * (1 + b2 * t))
    Rz = sp.simplify(-t * sp.diff(f, t) / f)

    withgamma = g + a1 / (1 - a1 * t) + a2 / (1 - a2 * t) + b1 / (1 + b1 * t) + b2 / (1 + b2 * t)
    print("R(t)/t - [gamma + sum...] =", sp.simplify(Rz / t - withgamma))
    assert sp.simplify(Rz / t - withgamma) == 0

    papers = a1 / (1 - a1 * t) + a2 / (1 - a2 * t) + b1 / (1 + b1 * t) + b2 / (1 + b2 * t)
    print("R(t)/t - [paper's display] =", sp.simplify(Rz / t - papers), " (= gamma)")
    assert sp.simplify(Rz / t - papers - g) == 0

    # And the omission is load-bearing: with gamma > 0 the residual terms sum
    # to E only when gamma is present.
    print("residual sum at t=0 with gamma  :", sp.simplify(withgamma - a1 / (1 - a1 * t) - b1 / (1 + b1 * t)).subs(t, 0))
    print("residual sum at t=0 without     :", sp.simplify(papers - a1 / (1 - a1 * t) - b1 / (1 + b1 * t)).subs(t, 0))
    print("=> the target display omits gamma; with gamma>0 the balance term is")
    print("   E = gamma + sum_{i>=2}alpha_i + sum_{j>=2}beta_j, not E - gamma.")


# --------------------------------------------------------------------- D
def part_D():
    hdr("D. r^2 identity, crossed-family specialization, exact linear coefficient")

    a, b, EA, EC = sp.symbols("a b E_A E_C", positive=True)
    E = EA + EC
    lhs = (a + EA) * b * EC + (b + EC) * a * EA
    rhs = a * b * E + (1 - E) * EA * EC
    print("r^2 forms differ by (on slice a+b=1-E):",
          sp.simplify(sp.expand((lhs - rhs).subs({b: 1 - E - a}))))
    assert sp.simplify(sp.expand((lhs - rhs).subs({b: 1 - E - a}))) == 0

    # crossed family, normalized:  (alpha+beta)(1+eps) = 1
    al, be, ep = sp.symbols("alpha beta epsilon", positive=True)
    norm = {}  # impose normalization by solving for nothing: check symbolically with the factor
    denom = (al + be) * (1 + ep)
    a_c, b_c = al, be
    EA_c, EC_c = ep * be, ep * al
    p0 = b_c + EC_c
    r2 = (a_c + EA_c) * b_c * EC_c + (b_c + EC_c) * a_c * EA_c
    m_eps = (be + ep * al) / denom
    eta_eps = 2 * sp.sqrt(ep * al * be) / denom
    # normalized slice: denom = 1
    sub1 = {be: 1 / (1 + ep) - al}
    print("p_0 - m_eps  (normalized) =", sp.simplify((p0 - m_eps).subs(sub1)))
    print("r^2 - (eta_eps/2)^2        =", sp.simplify((r2 - (eta_eps / 2) ** 2).subs(sub1)))
    assert sp.simplify((p0 - m_eps).subs(sub1)) == 0
    assert sp.simplify((r2 - (eta_eps / 2) ** 2).subs(sub1)) == 0
    print("=> p_0 = m_eps, r = eta_eps/2 exactly on the normalized crossed family.")
    print("   a*E_A - b*E_C there =", sp.simplify((a_c * EA_c - b_c * EC_c)))
    print("   (identically zero: the degeneracy the proposal claims not to use)")

    # exact linear coefficient of H_p
    p = sp.symbols("p")
    lin = (1 - p) * (b + EC) - p * (a + EA)
    print("(1-p)(b+E_C) - p(a+E_A) - (p_0 - p) on slice =",
          sp.simplify(sp.expand((lin - ((b + EC) - p)).subs({b: 1 - E - a}))))
    assert sp.simplify(sp.expand((lin - ((b + EC) - p)).subs({b: 1 - E - a}))) == 0
    print("=> the linear coefficient is EXACTLY p_0 - p.  OK")


# --------------------------------------------------------------------- helpers
def make_symbol(A0, E, direction, tail=0, gamma_frac=0):
    """Return (gamma, alphas, betas, a, b, EA, EC) on the slice sum = 1.

    direction: fraction of E carried by E_A.  tail: number of extra residual
    factors on each side, split geometrically (so a*E_A != b*E_C in general).
    """
    EA = direction * E
    EC = (1 - direction) * E
    g = gamma_frac * EA
    restA = EA - g
    a = A0
    b = 1 - E - A0
    alphas = [a]
    betas = [b]
    if restA > 0:
        # geometric split, deliberately asymmetric vs the beta side
        n = max(1, tail)
        w = [mp.mpf(2) ** (-k) for k in range(1, n + 1)]
        sw = mp.fsum(w)
        alphas += [restA * x / sw for x in w]
    if EC > 0:
        n = max(1, tail)
        w = [mp.mpf(3) ** (-k) for k in range(1, n + 1)]
        sw = mp.fsum(w)
        betas += [EC * x / sw for x in w]
    tot = g + mp.fsum(alphas) + mp.fsum(betas)
    assert abs(tot - 1) < mp.mpf(10) ** (-40), tot
    return g, alphas, betas, a, b, EA, EC


def Hfun(p, t, g, alphas, betas):
    A = mp.e ** (-g * t)
    for x in alphas:
        A *= 1 - x * t
    C = mp.mpf(1)
    for y in betas:
        C *= 1 + y * t
    return (1 - p) * C + p * A


def r_of(a, b, EA, EC):
    return mp.sqrt((a + EA) * b * EC + (b + EC) * a * EA)


def loglog_slope(pts):
    (x1, y1), (x2, y2) = pts[0], pts[-1]
    return (mp.log(y2) - mp.log(y1)) / (mp.log(x2) - mp.log(x1))


# --------------------------------------------------------------------- E
def part_E():
    hdr("E. normal-form remainder sup_{|s|=2,|y|<=3/2} |H_{p0+2ry}(s/r) - (1-2ys+s^2)|")

    A0 = mp.mpf("0.4")
    cases = [
        ("EA-heavy, gamma=0, 1 tail", mp.mpf("0.9"), 1, 0),
        ("balanced, gamma=0, 4 tails", mp.mpf("0.5"), 4, 0),
        ("EC-heavy, gamma=0, 4 tails", mp.mpf("0.1"), 4, 0),
        ("balanced, gamma=EA/2, 4 tails", mp.mpf("0.5"), 4, mp.mpf("0.5")),
        ("balanced, gamma=0, 40 tails", mp.mpf("0.5"), 40, 0),
    ]
    NS, NY = 24, 7
    for name, direction, tail, gf in cases:
        pts = []
        for k in range(3, 9):
            E = mp.mpf(10) ** (-k)
            g, al, be, a, b, EA, EC = make_symbol(A0, E, direction, tail, gf)
            r = r_of(a, b, EA, EC)
            p0 = b + EC
            worst = mp.mpf(0)
            for jy in range(NY):
                y = mp.mpf(-3) / 2 + 3 * mp.mpf(jy) / (NY - 1)
                p = p0 + 2 * r * y
                for js in range(NS):
                    s = 2 * mp.e ** (2j * mp.pi * js / NS)
                    model = 1 - 2 * y * s + s**2
                    worst = max(worst, abs(Hfun(p, s / r, g, al, be) - model))
            pts.append((E, worst))
        sl = loglog_slope(pts)
        aEA_bEC = "aE_A=bE_C" if abs(a * EA - b * EC) < mp.mpf(10) ** (-45) else "aE_A!=bE_C"
        print(f"{name:32s} slope = {mp.nstr(sl, 5):>8}   ({aEA_bEC})")
        assert 0.45 < float(sl) < 0.56, (name, sl)
    print("=> remainder is O(E^{1/2}) and the exponent is sharp, also with")
    print("   gamma>0, long tails, and a*E_A != b*E_C.")


# --------------------------------------------------------------------- roots
def active_pair(p, g, al, be, r, guess=None):
    """Return the two modulus-smallest roots of H_p, via s-plane rootfinding."""
    def F(s):
        return Hfun(p, s / r, g, al, be)

    roots = []
    if guess is None:
        guess = [mp.mpc(0, 1), mp.mpc(0, -1)]
    for z0 in guess:
        try:
            z = mp.findroot(F, z0, tol=mp.mpf(10) ** (-35))
        except Exception:
            z = None
        if z is not None:
            roots.append(z)
    return roots


# --------------------------------------------------------------------- F, G
def part_FG():
    hdr("F/G. edge expansion, escape rate, and residual modulus >= E^{-1}")

    A0 = mp.mpf("0.4")
    for name, direction, tail, gf in [
        ("EA-heavy, 4 tails", mp.mpf("0.9"), 4, 0),
        ("balanced, gamma>0", mp.mpf("0.5"), 4, mp.mpf("0.5")),
        ("EC-heavy, 4 tails", mp.mpf("0.1"), 4, 0),
    ]:
        rowsP, rowsT = [], []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            g, al, be, a, b, EA, EC = make_symbol(A0, E, direction, tail, gf)
            r = r_of(a, b, EA, EC)
            p0 = b + EC

            # residual modulus check
            for x in al[1:]:
                assert 1 / x >= 1 / E, (1 / x, 1 / E)
            for y in be[1:]:
                assert 1 / y >= 1 / E, (1 / y, 1 / E)

            # critical points: solve f'(t) = 0 i.e. gamma + sum ... = 0
            def crit(t):
                v = mp.mpf(g)
                for x in al:
                    v += x / (1 - x * t)
                for y in be:
                    v += y / (1 + y * t)
                return v

            tp = mp.findroot(crit, 1 / r, tol=mp.mpf(10) ** (-35))
            tm = mp.findroot(crit, -1 / r, tol=mp.mpf(10) ** (-35))

            def fval(t):
                v = mp.e ** (-g * t)
                for x in al:
                    v *= 1 - x * t
                for y in be:
                    v /= 1 + y * t
                return v

            pp = 1 / (1 - fval(tp))
            pm = 1 / (1 - fval(tm))
            rowsP.append((E, max(abs(pp - (p0 + 2 * r)), abs(pm - (p0 - 2 * r)))))
            rowsT.append((E, max(abs(tp * r - 1), abs(tm * r + 1))))
        print(f"{name:22s} |p_pm - (p0 +- 2r)| slope = {mp.nstr(loglog_slope(rowsP), 5):>8}"
              f"   |r*tau_pm -/+ 1| slope = {mp.nstr(loglog_slope(rowsT), 5):>8}")
        assert float(loglog_slope(rowsP)) > 0.9, "p_pm error should be O(E)"
        assert float(loglog_slope(rowsT)) > 0.45, "tau relative error should be O(E^{1/2})"
    print("=> p_pm = p_0 +- 2r + O(E) and tau_pm = +- r^{-1}(1+O(E^{1/2})).  OK")
    print("   residual zeros/poles all have modulus >= E^{-1}, no hypothesis needed.")


# --------------------------------------------------------------------- H
def part_H():
    hdr("H. phase error sup_x |arg zeta_D(x) - arccos x|: interior / edge / claim")

    A0 = mp.mpf("0.4")
    for name, direction, tail, gf in [
        ("EA-heavy, 4 tails", mp.mpf("0.9"), 4, 0),
        ("balanced, gamma>0", mp.mpf("0.5"), 4, mp.mpf("0.5")),
        ("EC-heavy, 4 tails", mp.mpf("0.1"), 4, 0),
    ]:
        rows_int, rows_e1, rows_e2 = [], [], []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            g, al, be, a, b, EA, EC = make_symbol(A0, E, direction, tail, gf)
            r = r_of(a, b, EA, EC)

            def crit(t):
                v = mp.mpf(g)
                for x in al:
                    v += x / (1 - x * t)
                for y in be:
                    v += y / (1 + y * t)
                return v

            def fval(t):
                v = mp.e ** (-g * t)
                for x in al:
                    v *= 1 - x * t
                for y in be:
                    v /= 1 + y * t
                return v

            tp = mp.findroot(crit, 1 / r, tol=mp.mpf(10) ** (-35))
            tm = mp.findroot(crit, -1 / r, tol=mp.mpf(10) ** (-35))
            pp, pm = 1 / (1 - fval(tp)), 1 / (1 - fval(tm))
            m, eta = (pp + pm) / 2, (pp - pm) / 2

            def phase_err(x):
                p = m + eta * x
                th0 = mp.acos(max(mp.mpf(-1), min(mp.mpf(1), x)))
                z0 = mp.e ** (1j * th0)
                s = mp.findroot(lambda s: Hfun(p, s / r, g, al, be), z0,
                                tol=mp.mpf(10) ** (-30))
                return abs(mp.arg(s) - th0)

            grid = [mp.mpf(-9) / 10 + mp.mpf(18) / 10 * mp.mpf(i) / 18 for i in range(19)]
            rows_int.append((E, max(phase_err(x) for x in grid)))
            rows_e1.append((E, phase_err(1 - mp.sqrt(E))))
            rows_e2.append((E, phase_err(1 - E / 4)))
        print(f"{name:22s} interior slope = {mp.nstr(loglog_slope(rows_int), 5):>8}"
              f"  x=1-sqrt(E) slope = {mp.nstr(loglog_slope(rows_e1), 5):>8}"
              f"  x=1-E/4 slope = {mp.nstr(loglog_slope(rows_e2), 5):>8}")
        # the E^{1/4} claim must hold, and the true rate is better
        for E, v in rows_int + rows_e1 + rows_e2:
            assert v <= 5 * E ** mp.mpf("0.25"), (E, v)
        assert float(loglog_slope(rows_int)) > 0.45
    print("=> uniform O(E^{1/4}) is VALID but not attained; the observed uniform")
    print("   rate is E^{1/2}, with the error decreasing toward the coalescence.")


# --------------------------------------------------------------------- I
def part_I():
    hdr("I. active switching set: |t_1(p)| = |t_2(p)| only on [p_-, p_+]")

    A0 = mp.mpf("0.4")
    E = mp.mpf("1e-4")
    for name, direction, tail, gf in [
        ("rational, EA-heavy", mp.mpf("0.9"), 3, 0),
        ("rational, EC-heavy", mp.mpf("0.1"), 3, 0),
    ]:
        g, al, be, a, b, EA, EC = make_symbol(A0, E, direction, tail, gf)
        assert g == 0
        r = r_of(a, b, EA, EC)

        def crit(t):
            v = mp.mpf(0)
            for x in al:
                v += x / (1 - x * t)
            for y in be:
                v += y / (1 + y * t)
            return v

        def fval(t):
            v = mp.mpf(1)
            for x in al:
                v *= 1 - x * t
            for y in be:
                v /= 1 + y * t
            return v

        tp = mp.findroot(crit, 1 / r, tol=mp.mpf(10) ** (-35))
        tm = mp.findroot(crit, -1 / r, tol=mp.mpf(10) ** (-35))
        pp, pm = 1 / (1 - fval(tp)), 1 / (1 - fval(tm))

        # H_p is a polynomial (gamma = 0): get all roots.
        def roots_of(p):
            cA = [mp.mpf(1)]
            for x in al:
                cA = [cA[0]] + [cA[i] - x * cA[i - 1] for i in range(1, len(cA))] + [-x * cA[-1]]
            cC = [mp.mpf(1)]
            for y in be:
                cC = [cC[0]] + [cC[i] + y * cC[i - 1] for i in range(1, len(cC))] + [y * cC[-1]]
            n = max(len(cA), len(cC))
            cA += [mp.mpf(0)] * (n - len(cA))
            cC += [mp.mpf(0)] * (n - len(cC))
            co = [(1 - p) * cC[i] + p * cA[i] for i in range(n)]
            while len(co) > 1 and co[-1] == 0:
                co.pop()
            return mp.polyroots(list(reversed(co)), maxsteps=200, extraprec=200)

        inside, outside = [], []
        for i in range(1, 60):
            p = mp.mpf(i) / 60
            mods = sorted(abs(z) for z in roots_of(p))
            gap = abs(mods[1] - mods[0]) / mods[0]
            (inside if pm <= p <= pp else outside).append(gap)
        print(f"{name:22s} band = [{mp.nstr(pm, 8)}, {mp.nstr(pp, 8)}]  "
              f"max gap inside = {mp.nstr(max(inside) if inside else 0, 4)}  "
              f"min gap outside = {mp.nstr(min(outside), 4)}")
        assert max(inside) < mp.mpf("1e-25"), "equimodular inside the band"
        assert min(outside) > mp.mpf("1e-3"), "strictly non-equimodular outside"
    print("=> Sigma_1 cap (0,1) = [p_-, p_+], no extra component.  OK")


# --------------------------------------------------------------------- J
def part_J():
    hdr("J. derivative remainders (j<=1, l<=2) and the interior density rate")

    A0 = mp.mpf("0.4")
    direction, tail, gf = mp.mpf("0.5"), 4, mp.mpf("0.5")

    # (1) sup over |s|=2, |y|<=3/2 of the j,l-differentiated remainder.
    for (j, l) in [(0, 1), (0, 2), (1, 0), (1, 1)]:
        pts = []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            g, al, be, a, b, EA, EC = make_symbol(A0, E, direction, tail, gf)
            r = r_of(a, b, EA, EC)
            p0 = b + EC

            def G(y, s):
                return Hfun(p0 + 2 * r * y, s / r, g, al, be) - (1 - 2 * y * s + s**2)

            worst = mp.mpf(0)
            for jy in range(5):
                y = mp.mpf(-3) / 2 + 3 * mp.mpf(jy) / 4
                for js in range(12):
                    s = 2 * mp.e ** (2j * mp.pi * js / 12)
                    if j == 0:
                        v = mp.diff(lambda z: G(y, z), s, l) if l else G(y, s)
                    else:
                        v = mp.diff(lambda w: (mp.diff(lambda z: G(w, z), s, l) if l else G(w, s)), y)
                    worst = max(worst, abs(v))
            pts.append((E, worst))
        sl = loglog_slope(pts)
        print(f"  j={j}, l={l}:  remainder slope = {mp.nstr(sl, 5):>8}")
        assert float(sl) > 0.45, (j, l, sl)

    # (2) interior density: d(mu~)/dx vs 1/(pi sqrt(1-x^2)) on [-0.8, 0.8].
    pts = []
    for k in range(3, 8):
        E = mp.mpf(10) ** (-k)
        g, al, be, a, b, EA, EC = make_symbol(A0, E, direction, tail, gf)
        r = r_of(a, b, EA, EC)

        def crit(t):
            v = mp.mpf(g)
            for x in al:
                v += x / (1 - x * t)
            for y in be:
                v += y / (1 + y * t)
            return v

        def fval(t):
            v = mp.e ** (-g * t)
            for x in al:
                v *= 1 - x * t
            for y in be:
                v /= 1 + y * t
            return v

        tp = mp.findroot(crit, 1 / r, tol=mp.mpf(10) ** (-35))
        tm = mp.findroot(crit, -1 / r, tol=mp.mpf(10) ** (-35))
        pp, pm = 1 / (1 - fval(tp)), 1 / (1 - fval(tm))
        m, eta = (pp + pm) / 2, (pp - pm) / 2

        def theta(x):
            th0 = mp.acos(x)
            s = mp.findroot(lambda z: Hfun(m + eta * x, z / r, g, al, be),
                            mp.e ** (1j * th0), tol=mp.mpf(10) ** (-30))
            return mp.arg(s)

        worst = mp.mpf(0)
        for i in range(9):
            x = mp.mpf(-8) / 10 + mp.mpf(16) / 10 * mp.mpf(i) / 8
            dens = -mp.diff(theta, x) / mp.pi
            worst = max(worst, abs(dens - 1 / (mp.pi * mp.sqrt(1 - x**2))))
        pts.append((E, worst))
    sl = loglog_slope(pts)
    print(f"  density error on [-0.8,0.8]: slope = {mp.nstr(sl, 5)}")
    assert float(sl) > 0.45, sl
    print("=> derivative remainders and the interior density error are O(E^{1/2}).  OK")



# --------------------------------------------------------------------- K
def part_K():
    hdr("K. edge cases: all residual mass on one side (E_A*E_C=0), incl. pure gamma")

    A0 = mp.mpf("0.4")
    for name, kind in [("pure gamma (E_A=E=gamma, E_C=0)", "g"),
                       ("numerator tail only (E_C=0)", "A"),
                       ("denominator tail only (E_A=0)", "C")]:
        nf, ed, ph = [], [], []
        for k in range(3, 8):
            E = mp.mpf(10) ** (-k)
            a, b = A0, 1 - E - A0
            g = E if kind == "g" else mp.mpf(0)
            al = [a] if kind != "A" else [a, E / 2, E / 2]
            be = [b] if kind != "C" else [b, E / 3, 2 * E / 3]
            EA = g + mp.fsum(al[1:])
            EC = mp.fsum(be[1:])
            assert abs(g + mp.fsum(al) + mp.fsum(be) - 1) < mp.mpf(10) ** (-40)
            assert min(EA, EC) == 0
            r = r_of(a, b, EA, EC)
            assert abs(r ** 2 - a * b * E) < mp.mpf(10) ** (-40) * r ** 2
            p0 = b + EC

            worst = mp.mpf(0)
            for jy in range(7):
                y = mp.mpf(-3) / 2 + 3 * mp.mpf(jy) / 6
                for js in range(24):
                    s = 2 * mp.e ** (2j * mp.pi * js / 24)
                    worst = max(worst, abs(Hfun(p0 + 2 * r * y, s / r, g, al, be)
                                           - (1 - 2 * y * s + s ** 2)))
            nf.append((E, worst))

            def crit(t):
                v = mp.mpf(g)
                for x in al:
                    v += x / (1 - x * t)
                for y in be:
                    v += y / (1 + y * t)
                return v

            def fv(t):
                v = mp.e ** (-g * t)
                for x in al:
                    v *= 1 - x * t
                for y in be:
                    v /= 1 + y * t
                return v

            tp = mp.findroot(crit, 1 / r, tol=mp.mpf(10) ** (-35))
            tm = mp.findroot(crit, -1 / r, tol=mp.mpf(10) ** (-35))
            pp, pm = 1 / (1 - fv(tp)), 1 / (1 - fv(tm))
            ed.append((E, max(abs(pp - (p0 + 2 * r)), abs(pm - (p0 - 2 * r)))))
            m, eta = (pp + pm) / 2, (pp - pm) / 2
            wp = mp.mpf(0)
            for i in range(19):
                x = mp.mpf(-9) / 10 + mp.mpf(18) / 10 * mp.mpf(i) / 18
                th0 = mp.acos(x)
                s = mp.findroot(lambda z: Hfun(m + eta * x, z / r, g, al, be),
                                mp.e ** (1j * th0), tol=mp.mpf(10) ** (-30))
                wp = max(wp, abs(mp.arg(s) - th0))
            ph.append((E, wp))
        print(f"{name:34s} normal-form {mp.nstr(loglog_slope(nf), 5):>8}"
              f"  edge {mp.nstr(loglog_slope(ed), 5):>8}"
              f"  phase {mp.nstr(loglog_slope(ph), 5):>8}")
        assert 0.45 < float(loglog_slope(nf)) < 0.56
        assert float(loglog_slope(ed)) > 0.9
        assert float(loglog_slope(ph)) > 0.45
    print("=> one-sided-residual and pure-gamma symbols obey the same rates.")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    part_D()
    part_E()
    part_FG()
    part_H()
    part_I()
    part_J()
    part_K()
    print("\nALL ADVERSARIAL CHECKS PASSED")
