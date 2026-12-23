r"""Paper section 8 (Exterior inverse-root envelopes and Riesz measures) --
cor:phase-density, eq:phase-law.

The printed proof of cor:phase-density derives \vartheta_k' < 0 from "the strict
angular monotonicity of Lemma lem:circular-rigidity", i.e. from
eq:angular-monotone

    \partial_\theta \log|f(r e^{i\theta})| > 0   at FIXED r.

The referee objects that this is a different derivative from
\frac{d}{dp}\arg\zeta_k(p), taken along the implicitly defined level curve
f(\zeta_k(p)) = 1 - 1/p, on which |\zeta_k(p)| is NOT constant.  This script

  (1) verifies the referee's proposed repair, which uses only machinery already
      in the paper (eq:PickR and lem:pick-rigidity):

          q(p) = (1-p)/p,   f(\zeta_k(p)) = -q(p),   R(z) = -z f'(z)/f(z)

          =>  \zeta_k'/\zeta_k = -(q'/q) \cdot 1/R(\zeta_k)
                              = [1/(p(1-p))] \cdot 1/R(\zeta_k),

      hence  \vartheta_k' = Im(\zeta_k'/\zeta_k)
                          = -[1/(p(1-p))] Im R(\zeta_k) / |R(\zeta_k)|^2 < 0
      because Im R > 0 in the open upper half-plane (lem:pick-rigidity);

  (2) shows that the fixed-radius derivative cannot be transported to the level
      curve, by exhibiting that |\zeta_k(p)| is non-monotone in p across the
      band -- so no reparametrization turns eq:angular-monotone into
      \vartheta_k' < 0 without a further argument.

Test symbol: the bi-infinite Schoenberg--Edrei symbol with x_i = i^2, y_j = j^2,
\gamma = 0, all factors simple (the generic bi-infinite simple-factor stratum of
sec:bands).  With u = \pi\sqrt t,

    f(t) = \prod_i (1-t/i^2) / \prod_j (1+t/j^2) = sin(u)/sinh(u),
    R(t) = -(u/2)(cot u - coth u).

Reciprocal summability: \sum 1/i^2 + \sum 1/j^2 = \pi^2/3 < \infty.

The level equation f(t) = -q is solved exactly rather than by seeded Newton:
sin(u) + q sinh(u) = u * \Psi(u^2) with

    \Psi(v) = \sum_{j>=0} v^j [(-1)^j + q] / (2j+1)! ,

so the level roots are t = v/\pi^2 over the zeros v of the entire function \Psi,
obtained from a high-degree truncation by mp.polyroots.  Arbitrary precision
throughout (mpmath); no float arithmetic in the verification loop.
"""

import mpmath as mp

mp.mp.dps = 40

PI = mp.pi
PSI_DEG = 34            # truncation degree of \Psi; smallest roots are exact to
                        # far beyond the tolerances asserted below


# ---------------------------------------------------------------- the symbol

def u_of_t(t):
    """u = pi*sqrt(t), principal branch (Re u >= 0)."""
    return PI * mp.sqrt(t)


def f_of_t(t):
    u = u_of_t(t)
    return mp.sin(u) / mp.sinh(u)


def R_of_t(t):
    """R(t) = -t f'(t)/f(t) = -(u/2)(cot u - coth u), eq:PickR."""
    u = u_of_t(t)
    return -(u / 2) * (mp.cot(u) - mp.coth(u))


def R_of_t_direct(t):
    """Independent route: numerical logarithmic derivative of f."""
    h = mp.mpf(10) ** (-(mp.mp.dps // 3))
    d = (mp.log(f_of_t(t + h)) - mp.log(f_of_t(t - h))) / (2 * h)
    return -t * d


# ------------------------------------------------------- level roots at f=-q

def level_roots_t(q):
    r"""All level roots t with f(t) = -q, ordered by modulus.

    Zeros of sin(u)+q sinh(u) other than u=0 are u^2 = v with \Psi(v)=0.
    """
    coeffs = [((-1) ** j + q) / mp.factorial(2 * j + 1) for j in range(PSI_DEG + 1)]
    # mp.polyroots wants highest degree first
    vs = mp.polyroots(list(reversed(coeffs)), maxsteps=200, extraprec=400)
    ts = [v / PI ** 2 for v in vs]
    ts.sort(key=lambda t: (abs(t), -mp.im(t)))
    return ts


def zeta_k(p, k=1):
    """Upper-half-plane member of the active pair at modulus ranks k, k+1."""
    q = (1 - p) / p
    ts = level_roots_t(q)
    t_a, t_b = ts[k - 1], ts[k]
    assert abs(abs(t_a) - abs(t_b)) < mp.mpf("1e-20") * abs(t_a), (
        "ranks k,k+1 are not equimodular at p=%s: |t_k|=%s |t_{k+1}|=%s"
        % (mp.nstr(p, 8), mp.nstr(abs(t_a), 12), mp.nstr(abs(t_b), 12))
    )
    z = t_a if mp.im(t_a) > 0 else t_b
    assert mp.im(z) > 0, "no strictly upper-half-plane member at p=%s" % mp.nstr(p, 8)
    return z


# ------------------------------------------------------------- band endpoints

def critical_point(lo, hi):
    """The unique critical point of f in (lo,hi), by sign change of f'."""
    # f is real on the real axis; the sqrt branch makes f_of_t return an mpc
    # with vanishing imaginary part for t < 0, so take the real part.
    freal = lambda t: mp.re(f_of_t(mp.mpf(t)))
    fp = lambda t: mp.re(mp.diff(freal, mp.mpf(t)))
    n = 400
    prev_t = mp.mpf(lo) + (mp.mpf(hi) - mp.mpf(lo)) / n
    prev = fp(prev_t)
    for i in range(2, n):
        t = mp.mpf(lo) + (mp.mpf(hi) - mp.mpf(lo)) * i / n
        cur = fp(t)
        if mp.sign(cur) != mp.sign(prev):
            return mp.findroot(fp, (prev_t, t), solver="bisect",
                               tol=mp.mpf(10) ** (-mp.mp.dps + 6))
        prev_t, prev = t, cur
    raise RuntimeError("no critical point bracketed in (%s,%s)" % (lo, hi))


def p_of_tau(tau):
    """eq:pkpm: p = 1/(1 - f(tau))."""
    return 1 / (1 - f_of_t(tau))


# ------------------------------------------------------------------ the tests

def main():
    k = 1

    print("=" * 74)
    print("symbol  f(t) = sin(pi sqrt t)/sinh(pi sqrt t)   (x_i=i^2, y_j=j^2, gamma=0)")
    print("=" * 74)

    # -- sanity: eq:PickR closed form against a direct log-derivative
    for t in (mp.mpc("0.3", "0.4"), mp.mpc("2.1", "1.3"), mp.mpf("-2.5")):
        a, b = R_of_t(t), R_of_t_direct(t)
        rel = abs(a - b) / abs(b)
        assert rel < mp.mpf("1e-18"), (t, rel)
        print("  [ok] eq:PickR closed form == direct -t f'/f at t=%s  rel=%s"
              % (mp.nstr(t, 6), mp.nstr(rel, 3)))

    # -- lem:pick-rigidity: Im R > 0 strictly in the open upper half-plane
    for t in (mp.mpc("0.5", "0.5"), mp.mpc("3", "2"), mp.mpc("-1", "4"),
              mp.mpc("0.05", "0.01"), mp.mpc("12", "0.3")):
        assert mp.im(R_of_t(t)) > 0, ("Im R <= 0 in UHP", t, R_of_t(t))
    print("  [ok] lem:pick-rigidity: Im R > 0 at 5 upper-half-plane points")

    # -- level-root enumeration cross-check: each claimed root really solves f=-q
    q0 = mp.mpf("2")
    for t in level_roots_t(q0)[:6]:
        assert abs(f_of_t(t) + q0) < mp.mpf("1e-25"), (t, f_of_t(t))
    print("  [ok] level roots from Psi satisfy f(t) = -q to 1e-25 (q=2, 6 roots)")

    # -- band endpoints, eq:pkpm.  tau_{1,+} in (x_1,x_2)=(1,4);
    #    tau_{1,-} in (-y_2,-y_1)=(-4,-1).
    tp = mp.re(critical_point(1, 4))
    tm = mp.re(critical_point(-4, -1))
    print("  tau_{1,+} = %s in (1,4);   f = %s"
          % (mp.nstr(tp, 14), mp.nstr(f_of_t(tp), 12)))
    print("  tau_{1,-} = %s in (-4,-1); f = %s"
          % (mp.nstr(tm, 14), mp.nstr(f_of_t(tm), 12)))
    assert 1 < tp < 4 and -4 < tm < -1, (tp, tm)
    assert mp.re(f_of_t(tp)) < 0 and mp.re(f_of_t(tm)) < 0, "critical values negative"
    pp, pm = mp.re(p_of_tau(tp)), mp.re(p_of_tau(tm))
    assert 0 < pm < pp < 1, ("ordering p_{k,-} < p_{k,+} fails", pm, pp)
    print("  band  [p_{1,-}, p_{1,+}] = [%s, %s]" % (mp.nstr(pm, 14), mp.nstr(pp, 14)))

    ps = [pm + (pp - pm) * mp.mpf(j) / 12 for j in range(1, 12)]

    print()
    print("-" * 74)
    print("(1) implicit-differentiation identity and the sign of vartheta_k'")
    print("-" * 74)
    print("      p            |zeta_1|       arg zeta_1    Im R(zeta)     vartheta'")

    moduli, thetas = [], []
    for p in ps:
        z = zeta_k(p, k)
        Rz = R_of_t(z)

        # closed form from the Pick route
        closed = (1 / (p * (1 - p))) / Rz

        # independent route: numerical d/dp of zeta_1(p)
        h = (pp - pm) / mp.mpf(10) ** 8
        num = (zeta_k(p + h, k) - zeta_k(p - h, k)) / (2 * h) / z

        rel = abs(closed - num) / abs(closed)
        assert rel < mp.mpf("1e-10"), ("implicit identity failed", mp.nstr(p, 8), rel)

        theta = mp.arg(z)
        thetaprime = mp.im(closed)

        assert mp.im(Rz) > 0, ("Im R(zeta) <= 0", p)
        assert thetaprime < 0, ("vartheta' >= 0", mp.nstr(p, 10), thetaprime)

        moduli.append(abs(z))
        thetas.append(theta)
        print("  %s  %s  %s  %s  %s"
              % (mp.nstr(p, 9), mp.nstr(abs(z), 10), mp.nstr(theta, 10),
                 mp.nstr(mp.im(Rz), 8), mp.nstr(thetaprime, 10)))

    print("  [ok] zeta'/zeta = [1/(p(1-p))]/R(zeta) matches numerical d/dp at 11")
    print("       interior points (rel < 1e-10)")
    print("  [ok] Im R(zeta_1(p)) > 0 at all 11 points  (lem:pick-rigidity)")
    print("  [ok] vartheta_1'(p) < 0 at all 11 points   (density positive)")

    for a, b in zip(thetas, thetas[1:]):
        assert b < a, "arg zeta_1 not decreasing"
    print("  [ok] arg zeta_1 strictly decreasing across the band: %s -> %s"
          % (mp.nstr(thetas[0], 10), mp.nstr(thetas[-1], 10)))

    print()
    print("-" * 74)
    print("(2) the fixed-radius derivative is NOT the one needed")
    print("-" * 74)
    incr = sum(1 for a, b in zip(moduli, moduli[1:]) if b > a)
    decr = sum(1 for a, b in zip(moduli, moduli[1:]) if b < a)
    print("  |zeta_1(p)| along the band: %s increases, %s decreases" % (incr, decr))
    print("  first %s  last %s  min %s  max %s"
          % (mp.nstr(moduli[0], 10), mp.nstr(moduli[-1], 10),
             mp.nstr(min(moduli), 10), mp.nstr(max(moduli), 10)))
    assert incr > 0 and decr > 0, (
        "|zeta_1(p)| must be non-monotone across the band for the fixed-radius "
        "statement to be untransportable; got %s increases, %s decreases"
        % (incr, decr))
    if incr and decr:
        print("  [ok] |zeta_1(p)| is NON-monotone across the band, so a fixed-r")
        print("       statement cannot be transported to d/dp arg zeta_1 by any")
        print("       reparametrization of the radius.")
    else:
        print("  [note] |zeta_1(p)| is monotone on this band; the objection then rests")
        print("         on the derivative mismatch alone, since eq:angular-monotone")
        print("         still says nothing about the radial variation's contribution.")

    # The two derivatives are genuinely different quantities: compare
    # d/dtheta log|f(r e^{i theta})| at r=|zeta| with d/dp arg zeta.
    print()
    print("  the two derivatives, at the band midpoint:")
    pmid = ps[5]
    z = zeta_k(pmid, k)
    r, th = abs(z), mp.arg(z)
    dtheta = mp.diff(lambda s: mp.log(abs(f_of_t(r * mp.exp(mp.mpc(0, 1) * s)))), th)
    dp = mp.im((1 / (pmid * (1 - pmid))) / R_of_t(z))
    print("    d/dtheta log|f(r e^{i theta})| = %s   (> 0, eq:angular-monotone)"
          % mp.nstr(dtheta, 10))
    print("    d/dp arg zeta_1(p)             = %s   (< 0, what is needed)"
          % mp.nstr(dp, 10))
    assert dtheta > 0 and dp < 0
    print("  [ok] both signs confirmed; neither quantity determines the other, the")
    print("       radius |zeta_1(p)| being a free function of p along the level curve")

    print()
    print("-" * 74)
    print("(3) local birth and death of the pair at the two endpoints")
    print("-" * 74)
    # f(t) - f(tau) = (1/2) f''(tau)(t-tau)^2 + ...,  so the two local roots are
    #     t_pm = tau pm sigma + ...,  sigma^2 = 2(c - f(tau))/f''(tau),
    # with c = 1 - 1/p increasing in p.  They are a conjugate pair (equimodular)
    # exactly when sigma^2 < 0, i.e. when (p - p_*) f''(tau) < 0.
    f2p = mp.re(mp.diff(lambda t: mp.re(f_of_t(mp.mpf(t))), tp, 2))
    f2m = mp.re(mp.diff(lambda t: mp.re(f_of_t(mp.mpf(t))), tm, 2))
    print("    f''(tau_{1,+}) = %s   (tau_{1,+} is an interior MINIMUM of f on"
          " (x_1,x_2))" % mp.nstr(f2p, 12))
    print("    f''(tau_{1,-}) = %s   (tau_{1,-} is an interior MAXIMUM of f on"
          " (-y_2,-y_1))" % mp.nstr(f2m, 12))
    assert f2p > 0, "f''(tau_{k,+}) must be positive"
    assert f2m < 0, "f''(tau_{k,-}) must be negative"
    print("    [ok] the signs eq:Cpm needs for C_{k,+}>0 and C_{k,-}>0")
    print("    => the equimodular side of p_{1,+} is p < p_{1,+}, and the")
    print("       equimodular side of p_{1,-} is p > p_{1,-}")

    # check it directly: just inside / just outside each endpoint
    eps = (pp - pm) / mp.mpf(10) ** 4
    for name, p_star, inside, k_ in (("p_{1,+}", pp, pp - eps, 1),
                                     ("p_{1,-}", pm, pm + eps, 1)):
        ts = level_roots_t((1 - inside) / inside)
        a, b = ts[k_ - 1], ts[k_]
        tie = abs(abs(a) - abs(b)) < mp.mpf("1e-18") * abs(a)
        nonreal = abs(mp.im(a)) > mp.mpf("1e-12") * abs(a)
        assert tie and nonreal, ("no conjugate pair just inside %s" % name)
        print("    just inside %s: ranks 1,2 equimodular and nonreal  (t = %s)"
              % (name, mp.nstr(a, 10)))
    for name, outside, k_ in (("p_{1,+}", pp + eps, 1), ("p_{1,-}", pm - eps, 1)):
        ts = level_roots_t((1 - outside) / outside)
        a, b = ts[k_ - 1], ts[k_]
        tie = abs(abs(a) - abs(b)) < mp.mpf("1e-18") * abs(a)
        assert not tie, ("still equimodular just outside %s" % name)
        print("    just outside %s: ranks 1,2 NOT equimodular  (|t_1|=%s |t_2|=%s)"
              % (name, mp.nstr(abs(a), 10), mp.nstr(abs(b), 10)))
    print("    [ok] each endpoint is a boundary point of Sigma_k cap (0,1) with")
    print("         the equimodular set filling exactly one side, so Sigma_k cap")
    print("         (0,1) is nonempty, has interior, and both p_{1,pm} lie in its")
    print("         relative boundary -- the three facts the printed topological")
    print("         step assumes without proof")
    assert pm < pp
    print("    [ok] the ordering p_{1,-} < p_{1,+} then FOLLOWS, the band lying to")
    print("         the left of p_{1,+} and to the right of p_{1,-}: no separate")
    print("         ordering hypothesis is needed")

    print()
    print("=" * 74)
    print("VERDICT: the referee's objection is correct and the repair is sound.")
    print("  * eq:angular-monotone is a fixed-radius statement; the derivative the")
    print("    density needs is taken along f(zeta)=1-1/p, where the radius moves.")
    print("  * zeta_k'/zeta_k = [1/(p(1-p))]/R(zeta_k) holds to 1e-10 against a")
    print("    numerical d/dp, and Im R > 0 (lem:pick-rigidity, eq:PickR -- both")
    print("    already in the paper) gives vartheta_k' < 0, hence a positive density.")
    print("=" * 74)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
