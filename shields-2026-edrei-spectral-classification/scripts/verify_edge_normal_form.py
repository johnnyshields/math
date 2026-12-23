#!/usr/bin/env python3
r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- sec:bands.

Verify the analytic edge normal form that replaces eq:edge-sine.

An ANALYTIC two-sheet normal form is needed, because eq:edge-sine is
written with |A(theta)|, E = log|R_+| and delta = arg A, which are real-variable
objects and cannot carry the complex-lambda limits eq:sinc-upper/lower.

Claim under test (the replacement display, "eq:edge-analytic"):

    D_{n,k} = [ A(th) R_+(th)^{-n} - A(-th) R_+(-th)^{-n} ] / (i th)
              + O(q^n |R_+|^{-n})

with A(th) = i th * Aplus(th) and the branch involution R_-(th) = R_+(-th),
Aplus_-(th) = Aplus(-th).

Four things are checked:
  (1) the display is IDENTICALLY the two-cluster sum Aplus R_+^-n + Aminus R_-^-n,
  (2) it is EVEN in theta, hence single-valued analytic in p (p is even in theta),
  (3) on the real band it equals 2 Re(Aplus R_+^{-n}),
  (4) that real form is -2 |A| e^{-nE} sin(n*arg(R_+) - delta)/theta -- with
      arg(R_+), NOT theta.  Since arg R_+ = theta + varpi + O(theta^3) with
      varpi = arg(R_I * tau) in {0, pi}, the printed display is off by the factor
      (-1)^n whenever R_I*tau < 0.  That is the point (4) test.

Everything here is an identity in the symmetry hypotheses, so it is checked on
randomized analytic data rather than on one hand-picked symbol.  A separate final
block checks d log R_+/d theta |_0 = i on a genuine level-root example, which is
what makes the leading phase n*theta rather than n*c*theta.

Arithmetic is mpmath at 50 digits throughout the verification loops.  float64 is
not adequate here: the display is a divided difference of two nearly equal terms,
so the quantity being asserted is built entirely out of cancellation, and the
level-equation check below differences two numbers of size ~1 to obtain one of
size ~1e-6.  At double precision that leaves about 1e-10 of relative accuracy
against tolerances of 1e-11, i.e. no margin at all.
"""

import sys

import mpmath as mp

mp.mp.dps = 50

TOL = mp.mpf(10) ** (-30)
I = mp.mpc(0, 1)


# ---------------------------------------------------------------------------
# Analytic test data obeying the lemma's symmetry hypotheses.
#
#   A(theta)      analytic, A(0) != 0, A(-th) = conj(A(th)) for real th
#   R_+(theta)    analytic, R_+(0) real, R_+(-th) = conj(R_+(th)) for real th
#
# Both are realized by power series with REAL coefficients in the variable
# (i*theta): f(th) = sum c_j (i th)^j with c_j real gives f(-th) = conj(f(th))
# for real theta, which is exactly the stated symmetry.
# ---------------------------------------------------------------------------
def make_series(coeffs):
    """f(th) = sum_j coeffs[j] * (i*th)^j, coeffs real -> f(-th)=conj(f(th))."""
    cs = [mp.mpf(c) for c in coeffs]
    def f(th):
        th = mp.mpmathify(th)
        return mp.fsum(c * (I * th) ** j for j, c in enumerate(cs))
    return f


A_COEFFS = ['0.7', '-1.3', '0.45', '0.11']      # A(0) = 0.7 != 0


def make_Rplus(tau, inner_even, a, b):
    """R_+(th) = R_I(th^2) * tau * (1 + i th + a th^2 + b (i th)^3).

    This is the paper's actual structure: R_+ = R_I * t_+ with R_I EVEN in theta
    and real (the inner index set is conjugation-stable), tau real (the pair
    coalesces on the real axis at a band endpoint), and t_+ given by
    eq:edge-uniformizer.  It forces d log R_+/d theta|_0 = i, hence
    arg R_+ = varpi + theta + O(theta^3) with varpi = arg(R_I*tau) in {0, pi}.
    """
    tau = mp.mpf(tau); a = mp.mpf(a); b = mp.mpf(b)
    inner_even = [mp.mpf(c) for c in inner_even]
    def Rp(th):
        th = mp.mpmathify(th)
        RI = mp.fsum(c * (th * th) ** j for j, c in enumerate(inner_even))
        tplus = tau * (1 + I * th + a * th * th + b * (I * th) ** 3)
        return RI * tplus
    return Rp


# varpi = 0 : R_I(0)*tau > 0        varpi = pi : R_I(0)*tau < 0
RP_POS = make_Rplus(tau='1.7', inner_even=['1.1', '-0.4'], a='0.35', b='0.2')
RP_NEG = make_Rplus(tau='-1.7', inner_even=['1.1', '-0.4'], a='0.35', b='0.2')


def analytic_display(A, Rp, th, n):
    """The proposed eq:edge-analytic principal term."""
    th = mp.mpmathify(th)
    return (A(th) * Rp(th) ** (-n) - A(-th) * Rp(-th) ** (-n)) / (I * th)


def two_cluster_sum(A, Rp, th, n):
    """Aplus R_+^-n + Aminus R_-^-n with Aplus = A/(i th), Aminus(th)=Aplus(-th)."""
    th = mp.mpmathify(th)
    Aplus = A(th) / (I * th)
    Aminus = A(-th) / (-I * th)
    return Aplus * Rp(th) ** (-n) + Aminus * Rp(-th) ** (-n)


def check_identity_and_parity():
    print("(1) analytic display == two-cluster sum, and (2) even in theta")
    print("-" * 72)
    worst_id = worst_par = mp.mpf(0)
    for Rp in (RP_POS, RP_NEG):
        A = make_series(A_COEFFS)
        for n in (7, 8, 20, 21):
            for th in (mp.mpf('0.013'), mp.mpf('0.21'), mp.mpf('-0.07'),
                       mp.mpc('0.4', '0.15'), mp.mpc('-0.25', '-0.3')):
                lhs = analytic_display(A, Rp, th, n)
                rhs = two_cluster_sum(A, Rp, th, n)
                worst_id = max(worst_id, abs(lhs - rhs) / abs(rhs))
                ev = analytic_display(A, Rp, -th, n)
                worst_par = max(worst_par, abs(lhs - ev) / abs(lhs))
    print(f"  max relative identity error : {mp.nstr(worst_id, 4)}")
    print(f"  max relative parity  error : {mp.nstr(worst_par, 4)}")
    assert worst_id < TOL, "display is NOT the two-cluster sum"
    assert worst_par < TOL, "display is NOT even in theta"
    print("  OK -- exact, and even in theta (so single-valued analytic in p)\n")


def check_real_form():
    print("(3)/(4) real-band specialization, and the phase that actually appears")
    print("-" * 72)
    A = make_series(A_COEFFS)
    worst_re = worst_true = mp.mpf(0)

    def real_form(Rp, th, n, phase):
        """-2 |A| e^{-nE} sin(n*phase - delta)/theta."""
        th = mp.mpmathify(th)
        E = mp.log(abs(Rp(th)))
        delta = mp.arg(A(th))
        return -2 * abs(A(th)) * mp.exp(-n * E) * mp.sin(n * phase - delta) / th

    # (3) and (4a): both are exact identities at any fixed real theta.
    for Rp in (RP_POS, RP_NEG):
        for n in (7, 8, 20, 21):
            for th in (mp.mpf('0.011'), mp.mpf('0.043'), mp.mpf('0.19'),
                       mp.mpf('-0.08')):
                exact = mp.re(analytic_display(A, Rp, th, n))
                Aplus = A(th) / (I * th)
                twore = 2 * mp.re(Aplus * Rp(th) ** (-n))
                worst_re = max(worst_re, abs(exact - twore) / abs(exact))
                true_form = real_form(Rp, th, n, mp.arg(Rp(th)))
                worst_true = max(worst_true, abs(exact - true_form) / abs(exact))
    print(f"  2 Re(Aplus R_+^-n) vs the display      : {mp.nstr(worst_re, 4)}")
    print(f"  divided sine of n*arg(R_+) vs display  : {mp.nstr(worst_true, 4)}")
    assert worst_re < TOL, "real form is not 2 Re(Aplus R_+^-n)"
    assert worst_true < TOL, "divided-sine form with arg(R_+) is not exact"
    print("  OK -- exact in both sign regimes when the phase is arg(R_+).\n")

    # (4b) WHY eq:edge-sine is written with Theta = arg(R_+) and not with theta.
    # Substituting theta for arg(R_+) at the edge scaling theta = x/n costs only
    # O(n^-2) in magnitude, but it also drops the constant varpi = arg(R_I*tau),
    # whose n-fold multiple is a factor (-1)^n.  eq:edge-sine therefore carries
    # Theta, and its proof handles the (-1)^{n Theta_*/pi} factor explicitly;
    # this block exhibits the factor that would otherwise be lost.
    print("  theta in place of arg R_+, at edge scaling th=x/n:")
    print("     R_I*tau>0 expects ratio +1 ;  R_I*tau<0 expects (-1)^n")
    x = mp.mpf('1.3')
    for tag, Rp, expect in (("R_I*tau>0", RP_POS, lambda n: 1),
                            ("R_I*tau<0", RP_NEG, lambda n: (-1) ** n)):
        print(f"     {tag}:")
        prev = None
        for n in (40, 41, 80, 81, 160, 161, 320, 321):
            th = x / n
            exact = mp.re(analytic_display(A, Rp, th, n))
            printed = real_form(Rp, th, n, th)
            ratio = exact / printed
            dev = abs(ratio - expect(n))
            print(f"        n={n:4d}  exact/theta-form = {mp.nstr(ratio, 10)}  "
                  f"deviation from {expect(n):+d} = {mp.nstr(dev, 4)}")
            if prev is not None and n == 2 * prev[0]:
                shrink = prev[1] / dev if dev > 0 else mp.inf
                assert shrink > 3.0, (
                    f"deviation must fall like n^-2 (factor ~4); got {shrink:.2f}")
            prev = (n, dev)
        assert dev < mp.mpf('2e-4'), f"theta form does not converge for {tag}"
    print("  OK -- theta form = exact * (-1)^n * (1 + O(n^-2)), so writing theta")
    print("        for arg(R_+) would drop a sign whenever R_I(p_*)*tau < 0.\n")


# ---------------------------------------------------------------------------
# d log R_+ / d theta at 0 equals i, on genuine level roots.
#
# Take f with a simple critical point at tau: the two level roots t_pm of
# f(t) = 1 - 1/p that coalesce at tau satisfy t_pm = tau(1 pm i th + a th^2 + ...).
# Then R_+ = R_I * t_+ with R_I even in theta, so
#     d log R_+/d th |_0 = d log t_+/d th |_0 = i.
# ---------------------------------------------------------------------------
def check_leading_phase():
    print("(5) d log R_+/d theta at theta=0 equals i, on genuine level roots")
    print("-" * 72)
    # The claim is about how the LEVEL ROOTS move, so f must not be quadratic:
    # for a quadratic, theta is defined by t_+ = tau(1 + i theta) and dt_+/dtheta
    # = i tau holds by construction, which would make the test vacuous.  Take a
    # genuine cubic, solve f(t) = f(tau) + w for the two roots that coalesce at
    # the critical point, and read the motion off those roots.
    # f'(t) = 1 + t/2 + 3 c3 t^2 has real zeros only for c3 <= 1/48; c3 = 1/100
    # puts a nondegenerate critical point near t = -2.32.
    c3 = mp.mpf(1) / 100
    f = lambda t: t + t * t / 4 + c3 * t ** 3            # noqa: E731
    fp = lambda t: 1 + t / 2 + 3 * c3 * t * t            # noqa: E731
    tau = mp.findroot(fp, mp.mpf('-2.3'))                # critical point near -2.32
    assert abs(fp(tau)) < mp.mpf(10) ** (-40), "tau is not a critical point"
    fpp = mp.diff(f, tau, 2)
    assert abs(fpp) > mp.mpf('0.1'), "critical point must be nondegenerate"
    print(f"  f(t)=t+t^2/4+t^3/100, tau={mp.nstr(tau, 12)}, "
          f"f''={mp.nstr(fpp, 12)}")

    def level_root_upper(th):
        """The root of f(t) = f(tau) + w that leaves tau in the +i direction,
        with w fixed so that Im(t_+/tau) = th.  Solved from f, not assumed."""
        # seed from the Morse law t_+ ~ tau + i tau th, then correct
        w = -fpp * (tau * th) ** 2 / 2      # f(tau + i tau th) - f(tau) to O(th^3)
        g = lambda t: f(t) - f(tau) - w     # noqa: E731
        return mp.findroot(g, tau + I * tau * th)

    ratios = []
    for th in (mp.mpf('1e-3'), mp.mpf('5e-4'), mp.mpf('2.5e-4'),
               mp.mpf('1.25e-4')):
        # differentiate the ACTUAL root in the actual parameter it moves in:
        # theta_eff = Im(t_+/tau), so d log t_+/d theta_eff is a genuine limit.
        h = th / 100
        tp = level_root_upper(th)
        tm = level_root_upper(th - h)
        th_p = mp.im(tp / tau)
        th_m = mp.im(tm / tau)
        dlog = (mp.log(tp) - mp.log(tm)) / (th_p - th_m)
        err = abs(dlog - I)
        ratios.append(err / th)
        print(f"    theta={mp.nstr(th, 3)}  d log t_+/d theta = "
              f"{mp.nstr(dlog, 10)}   |. - i| = {mp.nstr(err, 4)}   "
              f"|. - i|/theta = {mp.nstr(err / th, 6)}")
    # The limit is i, approached at rate O(theta): assert the RATE, since the
    # quantity is evaluated at theta and not at 0.  The ratios must converge to
    # a finite nonzero constant.
    assert max(ratios) < 2 * min(ratios), (
        f"|d log t_+/d theta - i| is not O(theta): ratios {ratios}")
    assert max(ratios) < 10, f"rate constant unexpectedly large: {ratios}"
    # Sanity: the roots really do solve the level equation, to full precision.
    for th in (mp.mpf('1e-3'), mp.mpf('1e-4')):
        tp = level_root_upper(th)
        w = f(tp) - f(tau)
        s_ = tp - tau
        # Morse law: f(tau+s) - f(tau) = f'' s^2/2 + O(s^3)
        rel = abs(w - fpp * s_ * s_ / 2) / abs(w)
        assert rel < mp.mpf('1e-3'), f"level equation mismatch, relative {rel}"
    print("  OK -- leading phase is exactly i, so n*arg(R_+) ~ n*theta.\n")


def rouche_radius(q, n):
    """The radius the paper picks for the thm:two-sinc Rouche circles."""
    return mp.mpmathify(q) ** (mp.mpf(n) / 2) / mp.mpf(n) ** 2


def pencil_series(f, t, p, N):
    """Taylor coefficients B_0..B_{N-1} of F_p = 1/(1 - p + p f)."""
    import sympy as sp
    Fp = sp.series(1 / (1 - p + p * f), t, 0, N).removeO()
    return [sp.simplify(sp.expand(Fp).coeff(t, m)) for m in range(N)]


def check_rouche_radii():
    """The inequalities the new Rouche arguments rest on.

    thm:two-sinc uses circles |theta - theta_j| = r_n with r_n = q^{n/2} n^{-2}.
    Three things must hold, and none was exercised before:

      (i)  on that circle the principal term dominates the remainder:
           |P'| r_n ~ |R_+|^-n n^2 r_n / j = |R_+|^-n q^{n/2}/j  >>  q^n |R_+|^-n,
           i.e. q^{n/2}/j >> q^n;
      (ii) the circles are disjoint, r_n << pi/n (zero spacing in theta);
      (iii) the displacement is absorbed by the stated error, r_n = o(n^-4).

    cor:clock uses discs of radius q^{n/2}/n against solution spacing
    pi/(n|Theta'|), needing q^{n/2} << pi/|Theta'| with Theta' bounded on J.
    """
    print("(6) Rouche radii: the inequalities carrying the zero identification")
    print("-" * 72)
    # Every claim here is asymptotic in n, as the paper states them, so what is
    # asserted is the RATIO tending to 0 (or the margin to infinity) -- not a
    # fixed-n inequality.  Testing the latter fails at moderate n for q near 1,
    # with a q-dependent crossover, and would be testing something the paper does
    # not claim.
    ns = [50, 100, 200, 400, 800]
    for q in (mp.mpf('0.5'), mp.mpf('0.8'), mp.mpf('0.95')):
        # (i) dominance margin: on |theta-theta_j| = r_n the principal term is
        #     ~ n^2 r_n / j and the remainder is q^n, both in units of |R_+|^-n.
        #     Computed in LOG space: q^n underflows to 0.0 past n ~ 1000.
        for j in (1, 5, 20):
            margins = [mp.log(n ** 2 * rouche_radius(q, n) / j) - n * mp.log(q)
                       for n in ns]
            assert all(margins[i] < margins[i + 1] for i in range(len(ns) - 1)), \
                f"log margin must increase in n at q={q}, j={j}"
            assert margins[-1] > mp.log(1000), \
                f"margin must grow large at q={q}, j={j}"
        # (ii) r_n / (pi/n) -> 0 : circles disjoint from the zero spacing
        disj = [rouche_radius(q, n) / (mp.pi / n) for n in ns]
        # (iii) r_n / n^-4 = q^{n/2} n^2 -> 0 : displacement absorbed by O(n^-4)
        absorb = [rouche_radius(q, n) * mp.mpf(n) ** 4 for n in ns]
        # cor:clock: (q^{n/2}/n) / (pi/(n|Theta'|)) = q^{n/2}|Theta'|/pi -> 0
        clock = [q ** (mp.mpf(n) / 2) * 10 / mp.pi for n in ns]
        for name, seq in (("r_n/(pi/n)", disj), ("r_n/n^-4", absorb),
                          ("clock disc/spacing", clock)):
            # EVENTUALLY decreasing to 0, with a crossover below 1 in range and
            # three orders of decay from the peak.  Neither an absolute floor nor
            # monotonicity is the right assertion: q^{n/2} n^2 rises before it
            # falls, peaking near n = -4/ln q (about 78 at q=0.95), and the
            # crossover below 1 is q-dependent.
            assert seq[-1] < seq[-2], f"{name} must be decreasing by n={ns[-1]} at q={q}"
            assert seq[-1] < 1, \
                f"{name} must fall below 1 in range at q={q}, got {mp.nstr(seq[-1],3)}"
            assert seq[-1] < max(seq) * mp.mpf('1e-3'), (
                f"{name} must decay 1e-3 from its peak at q={q}: "
                f"{mp.nstr(max(seq),3)} -> {mp.nstr(seq[-1],3)}")
        cross = next(n for n in ns if rouche_radius(q, n) * mp.mpf(n) ** 4 < 1)
        print(f"  q={mp.nstr(q, 3):<6} log-margin -> {mp.nstr(margins[-1], 4)};  "
              f"r_n/n^-4 -> {mp.nstr(absorb[-1], 3)} (below 1 from n={cross});  "
              f"clock -> {mp.nstr(clock[-1], 3)}")
    print("  All three ratios tend to 0 and the dominance margin diverges, which")
    print("  is what the O-statements assert.  The n^-4 absorption has a")
    print("  q-dependent crossover -- at q=0.8 it is n=100, not n=50 -- so the")
    print("  claim is asymptotic and is asserted as such.  OK\n")


def check_pk_divisibility():
    """p^k divides D_{n,k} on EVERY stratum -- the eq:Pnk exactness claim.

    F_p = 1/(1 - p(1-f)) with f(0)=1, so 1-f vanishes at the origin and B_m is
    divisible by p for every m >= 1 (B_0 = 1 is not).  Every entry of
    eq:dualJT-main is B_{n-i+j} with i,j in [1,k], whose least index is
    n-k+1 >= 1, so all k^2 entries carry a factor p and the determinant carries
    p^k.  Checked symbolically on the actual power series, including a stratum
    where the determinant vanishes identically.
    """
    print("(7) p^k | D_{n,k} on every stratum (eq:Pnk exactness)")
    print("-" * 72)
    import sympy as sp
    t, p = sp.symbols("t p")
    for tag, f in [("f = 1 - t (one alpha)", 1 - t),
                   ("f = (1-t)/(1+2t)", (1 - t) / (1 + 2 * t)),
                   ("f = 1 (trivial symbol)", sp.Integer(1))]:
        assert sp.simplify(f.subs(t, 0) - 1) == 0, "f(0) must be 1"
        N = 9
        B = pencil_series(f, t, p, N)
        assert sp.simplify(B[0] - 1) == 0, "B_0 must be 1"
        for m in range(1, N):
            # B_m is divisible by p exactly when it vanishes at p = 0.
            assert sp.simplify(B[m].subs(p, 0)) == 0, \
                f"B_{m} must be divisible by p, got {B[m]}"
        shown = []
        for n, k in [(1, 1), (2, 1), (3, 2), (4, 2), (5, 3)]:
            M = sp.Matrix(k, k, lambda i, j: B[n - (i + 1) + (j + 1)])
            D = sp.simplify(sp.expand(M.det()))
            quo = sp.simplify(D / p ** k)
            # Exactness: the quotient is a polynomial in p, i.e. carries no
            # negative power.  simplify(quo - expand(quo)) == 0 does NOT test
            # this -- it holds for 1/p too -- so test the denominator.
            assert not sp.denom(sp.cancel(quo)).has(p), (n, k, quo)
            assert sp.limit(quo, p, 0) == sp.simplify(quo.subs(p, 0)), "quotient singular"
            assert sp.simplify(quo.subs(p, 0)) is not sp.nan
            shown.append(f"(n,k)=({n},{k}) D/p^{k} regular at p=0"
                         + (" [D==0]" if D == 0 else ""))
        print(f"  {tag}: B_0=1, B_m|_(p=0)=0 for m=1..8")
        for s in shown:
            print(f"    {s}")
    print("  => exact on every stratum, including the trivial symbol where the")
    print("     determinant vanishes identically.  OK\n")


if __name__ == "__main__":
    check_identity_and_parity()
    check_real_form()
    check_leading_phase()
    check_rouche_radii()
    check_pk_divisibility()
    print("=" * 72)
    print("VERDICT")
    print("  eq:edge-analytic is an exact restatement of eq:two-cluster, even in")
    print("  theta, hence analytic and single-valued in p -- it can carry complex")
    print("  lambda, which |A|, E=log|R_+|, delta=arg A cannot.")
    print("  The real divided-sine form is exact with the phase arg(R_+); writing")
    print("  theta for arg(R_+) drops a factor (-1)^n when R_I(p_*)*tau < 0.")
    print("all assertions passed")
    sys.exit(0)
