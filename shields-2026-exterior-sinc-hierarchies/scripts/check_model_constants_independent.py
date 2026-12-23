"""Independent recomputation of the two worked models' published constants.

Three failing checks, each written from the paper's definitions alone rather
than from any existing script in this directory:

  (A) Neutral model f(t)=cos(2*sqrt(t)).  The closed forms C_r = pi^2 w_r^2/8
      and beta_r = 2r - 3/2 - (2r-1)H_{2r-2} are rederived from the general
      edge constant C_r = pi^2 kappa_r p_r^2 tauhat_r^2 and the general shift
      beta_r = k + tauhat f'''/(3 f'') + 2 tauhat sum 1/(eta_l - tauhat),
      with the inner poles taken as the doubled squares w_s^2, s < r.

  (B) Neutral model, finite n.  The staircase minors D_{n,k}(p) are built from
      the reciprocal pencil by recurrence, the largest parameter zero is found
      by bracketing, and the residual
          (p_r - rho_{n,1}) - C_r/(n+beta_r)^2
      is checked to decay like n^{-4} (slope of a log-log fit <= -3.5).

  (C) Bessel model a=1.  The table of p_{1,r}, C_{1,r}, beta_{1,r} for
      r=1,2,3 is recomputed, the inner poles being located by bracketing on
      (0, tauhat) and their number confirmed by the argument principle on a
      circle just inside |t| = tauhat.

Run: python3 check_model_constants_independent.py
"""

from fractions import Fraction

import mpmath as mp

mp.mp.dps = 60


# ---------------------------------------------------------------------------
# (A) neutral model closed forms
# ---------------------------------------------------------------------------

def varpi(j):
    return mp.mpf(2 * j - 1) * mp.pi / 2


def neutral_closed_forms(rmax=8):
    rows = []
    for r in range(1, rmax + 1):
        w = varpi(r)
        tau = w ** 2

        # symbol data at the selected critical point
        f = lambda t: mp.cos(2 * mp.sqrt(t))
        m = f(tau)
        p = 1 / (1 - m)
        f2 = mp.diff(f, tau, 2)
        f3 = mp.diff(f, tau, 3)
        kappa = f2 / 2
        C_general = mp.pi ** 2 * kappa * p ** 2 * tau ** 2
        C_closed = mp.pi ** 2 * tau / 8

        # general shift, inner poles = w_s^2 (s<r), each with multiplicity two
        k = 2 * r - 1
        s_sum = mp.mpf(0)
        for s in range(1, r):
            s_sum += 2 / (varpi(s) ** 2 - tau)
        beta_general = k + tau * f3 / (3 * f2) + 2 * tau * s_sum

        H = sum(mp.mpf(1) / j for j in range(1, 2 * r - 1))
        beta_closed = 2 * r - mp.mpf(3) / 2 - (2 * r - 1) * H

        rows.append((r, m, p, C_general, C_closed, beta_general, beta_closed))
    return rows


def check_A():
    print("(A) neutral model: general formulas vs published closed forms")
    print(f"{'r':>2} {'m_r':>6} {'p_r':>6} {'C_r':>14} {'|dC|':>9} "
          f"{'beta_r':>14} {'|dbeta|':>9}")
    worst = mp.mpf(0)
    for r, m, p, Cg, Cc, bg, bc in neutral_closed_forms():
        dC = abs(Cg - Cc)
        db = abs(bg - bc)
        worst = max(worst, dC, db)
        print(f"{r:>2} {mp.nstr(m, 4):>6} {mp.nstr(p, 4):>6} "
              f"{mp.nstr(Cc, 10):>14} {mp.nstr(dC, 3):>9} "
              f"{mp.nstr(bc, 10):>14} {mp.nstr(db, 3):>9}")
        assert abs(m + 1) < mp.mpf(10) ** -40, "m_r must be -1"
        assert abs(p - mp.mpf(1) / 2) < mp.mpf(10) ** -40, "p_r must be 1/2"
    assert worst < mp.mpf(10) ** -20, f"closed forms disagree, worst {worst}"
    print(f"    max discrepancy {mp.nstr(worst, 3)}  -> PASS\n")


# ---------------------------------------------------------------------------
# (B) neutral model, finite-n staircase zeros
# ---------------------------------------------------------------------------

def neutral_symbol_coeffs(nmax):
    """d_j with cos(2 sqrt t) = sum_j d_j t^j, as exact rationals."""
    d = []
    fact = 1
    for j in range(nmax + 1):
        # (-1)^j 4^j / (2j)!
        num = (-4) ** j
        den = 1
        for i in range(1, 2 * j + 1):
            den *= i
        d.append(Fraction(num, den))
    return d


def B_values(p, d, nmax):
    """B_n(p) for n=0..nmax at a fixed mpmath p, by the reciprocal recurrence."""
    dm = [mp.mpf(x.numerator) / x.denominator for x in d]
    B = [mp.mpf(1)]
    for n in range(1, nmax + 1):
        acc = mp.mpf(0)
        for i in range(1, n + 1):
            acc += dm[i] * B[n - i]
        B.append(-p * acc)
    return B


def P_nk(p, d, n, k):
    """D_{n,k}(p)/p^k at a fixed p."""
    B = B_values(p, d, n + k - 1)
    M = mp.matrix(k, k)
    for i in range(1, k + 1):
        for j in range(1, k + 1):
            M[i - 1, j - 1] = B[n - i + j]
    return mp.det(M) / p ** k


def check_B():
    print("(B) neutral model: largest staircase zero against the shifted law")
    # The k=3 minor cancels roughly (s_2 s_3 / s_1^2)^n ~ 9^n between its
    # naive term size and its true size, so the working precision has to
    # absorb about n*log10(9) digits of cancellation.
    saved, mp.mp.dps = mp.mp.dps, 260
    d = neutral_symbol_coeffs(200)
    p_r = mp.mpf(1) / 2
    for r, ns in ((1, (20, 40, 80, 160)), (2, (20, 30, 45, 70))):
        k = 2 * r - 1
        w = varpi(r)
        C = mp.pi ** 2 * w ** 2 / 8
        H = sum(mp.mpf(1) / j for j in range(1, 2 * r - 1))
        beta = 2 * r - mp.mpf(3) / 2 - (2 * r - 1) * H
        print(f"  r={r}  k={k}  C_r={mp.nstr(C, 10)}  beta_r={mp.nstr(beta, 10)}")
        logs = []
        for n in ns:
            pred = C / (n + beta) ** 2
            # bracket in the gap variable: the next zero down sits near a gap
            # of 4*pred, so [0.4, 2.2]*pred isolates the largest zero
            lo, hi = p_r - mp.mpf('2.2') * pred, p_r - mp.mpf('0.4') * pred
            f = lambda p: P_nk(p, d, n, k)
            assert f(lo) * f(hi) < 0, f"no sign change bracketing n={n}"
            rho = mp.findroot(f, (lo, hi), solver='bisect', tol=mp.mpf(10) ** -40)
            resid = (p_r - rho) - pred
            print(f"    n={n:>4}  rho={mp.nstr(rho, 14)}  "
                  f"gap={mp.nstr(p_r - rho, 10)}  pred={mp.nstr(pred, 10)}  "
                  f"resid={mp.nstr(resid, 4)}")
            logs.append((mp.log(n), mp.log(abs(resid))))
        # least-squares slope of log|resid| against log n
        xm = sum(x for x, _ in logs) / len(logs)
        ym = sum(y for _, y in logs) / len(logs)
        num = sum((x - xm) * (y - ym) for x, y in logs)
        den = sum((x - xm) ** 2 for x, _ in logs)
        slope = num / den
        print(f"    log-log slope of |resid| = {mp.nstr(slope, 6)}")
        assert slope < -3.5, f"residual decays slower than n^-3.5 (r={r})"
    mp.mp.dps = saved
    print("    -> PASS\n")


# ---------------------------------------------------------------------------
# (C) Bessel model a=1
# ---------------------------------------------------------------------------

def phi1(t):
    return mp.besselj(0, 2 * mp.sqrt(t))


def bessel_table():
    published = {
        1: ('0.712881', '3.70743', '0.333333'),
        2: ('0.800189', '20.4155', '-2.41614'),
        3: ('0.835795', '45.9321', '-6.45861'),
    }
    a = mp.mpf(1)
    print("(C) Bessel model a=1: recomputed table")
    print(f"{'r':>2} {'p_1r':>12} {'C_1r':>12} {'beta_1r':>12} "
          f"{'inner (arg.pr.)':>16}")
    for r in (1, 2, 3):
        # tauhat = j_{a,2r-1}^2 / 4 with a=1, i.e. zeros of J_1
        j = mp.besseljzero(1, 2 * r - 1)
        tau = j ** 2 / 4
        m = phi1(tau)
        p = 1 / (1 - m)
        C = mp.pi ** 2 / 2 * p ** 2 * (-m) * tau

        # inner poles: solutions of phi1(t) = m of modulus below tau
        roots = []
        N = 4000
        grid = [tau * mp.mpf(i) / N for i in range(1, N)]
        g = lambda t: phi1(t) - m
        prev_t, prev_v = grid[0], g(grid[0])
        for t in grid[1:]:
            v = g(t)
            if prev_v == 0:
                roots.append(prev_t)
            elif prev_v * v < 0:
                roots.append(mp.findroot(g, (prev_t, t), solver='bisect',
                                         tol=mp.mpf(10) ** -45))
            prev_t, prev_v = t, v

        # argument principle on |t| = tau*(1-1e-4)
        R = tau * (1 - mp.mpf('1e-4'))
        def integrand(th):
            z = R * mp.expj(th)
            return mp.diff(g, z) / g(z) * mp.j * z
        cnt = mp.quad(integrand, [0, mp.pi / 2, mp.pi,
                                  3 * mp.pi / 2, 2 * mp.pi]) / (2 * mp.pi * mp.j)

        beta = (2 * r - 1) - (a + 1) / 3 + 2 * tau * sum(1 / (e - tau) for e in roots)

        pp, pC, pb = published[r]
        print(f"{r:>2} {mp.nstr(p, 8):>12} {mp.nstr(C, 8):>12} "
              f"{mp.nstr(beta, 8):>12} "
              f"{len(roots)} real / {mp.nstr(mp.re(cnt), 6)}")
        assert abs(mp.re(cnt) - (2 * r - 2)) < mp.mpf('1e-6'), \
            f"argument principle: expected {2*r-2} inner solutions, got {cnt}"
        assert len(roots) == 2 * r - 2, \
            f"real search found {len(roots)} inner poles, expected {2*r-2}"
        for val, target, name in ((p, pp, 'p'), (C, pC, 'C'), (beta, pb, 'beta')):
            tgt = mp.mpf(target)
            # published to six significant figures
            assert abs(val - tgt) <= abs(tgt) * mp.mpf('5e-6') + mp.mpf('5e-7'), \
                f"r={r} {name}: recomputed {mp.nstr(val, 10)} vs printed {target}"
    # beta_{1,1} = 1/3 exactly
    j = mp.besseljzero(1, 1)
    tau = j ** 2 / 4
    b1 = mp.mpf(1) - (mp.mpf(1) + 1) / 3
    assert abs(b1 - mp.mpf(1) / 3) < mp.mpf(10) ** -40
    print("    -> PASS\n")


if __name__ == '__main__':
    check_A()
    check_B()
    bessel_table()
    print("ALL PASS")
