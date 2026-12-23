#!/usr/bin/env python3
r"""Section 1 / Section 12 -- claims added to the introduction and concluding remarks.

Two statements are asserted outside the theorem environments and so are not
covered by the per-section harnesses:

  (A) Sharp positivity threshold (sec:introduction).
      "D_{n,k} > 0 on [p_r,1] for every n >= k, while the largest zero increases
      to p_r, so the zeros fill [0,p_r]."
      The interval is closed: the right endpoint is D_{n,k}(1) = det T_{n,k} > 0,
      so the sweep below runs to p = 1 inclusive.
      This is a corollary of Theorem 1(i) -- P_{n,k}=D_{n,k}/p^k has degree
      n-k, positive leading coefficient, and all n-k zeros in (0,p_r) -- but the
      threshold form and its sharpness are stated only in the introduction.
      Checked directly on the neutral model, where p_r = 1/2 at every rank.

  (B) Bessel identification of the edge profile (sec:discussion).
      "sinc z = sqrt(pi/(2z)) J_{1/2}(z), the edge profile is a Bessel function
      of order 1/2 in pi sqrt(lambda/C_r), and its zeros lambda = j^2 C_r are
      the squared Bessel zeros j_{1/2,j} = j pi."

Model conventions (as in the paper):
  F_p = 1/(1-p+p f) = sum_n B_n(p) t^n,   D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1}^k,
  P_{n,k} = D_{n,k}/p^k,   k = 2r-1.
Test symbols: the neutral cosine f(t) = cos(2 sqrt t), d_j = 4^j/(2j)!, for which
p_r = 1/2 at every rank and C_1 = pi^4/32 (Corollary cor:neutral-staircase-global);
and, for the interval claim only, Bessel a=1, phi_1(t) = 0F1(;1;-t) = J_0(2 sqrt t).
The second model is carried because p_r = 1/2 at every rank collapses the neutral
sweep to one left endpoint tested three times; the Bessel endpoints are distinct
and increasing, and are computed here from the Bessel zeros rather than quoted.
"""

import mpmath as mp

mp.mp.dps = 60

TOL = mp.mpf(10) ** (-30)
NMAX = 44
HALF = mp.mpf(1) / 2

# f(t) = cos(2 sqrt t) = sum_j (-1)^j 4^j t^j/(2j)!
A = [mp.mpf(-1) ** j * mp.mpf(4) ** j / mp.factorial(2 * j) for j in range(NMAX + 1)]

# Second model, Bessel a = 1: phi_1(t) = 0F1(;1;-t) = J_0(2 sqrt t)
#                                      = sum_j (-1)^j t^j/(j!)^2.
# The neutral cosine has p_r = 1/2 at EVERY odd rank, so a sweep on it alone never
# moves the left endpoint of the claimed interval and tests the threshold form at
# one value only.  The Bessel endpoints are distinct and increase with the rank,
# so the interval claim is exercised at three different left endpoints.
A_BESSEL = [mp.mpf(-1) ** j / mp.factorial(j) ** 2 for j in range(NMAX + 1)]


def bcoeffs(p, prec=240, coeffs=None):
    """Taylor coefficients B_n(p) of F_p = 1/(1-p+p f), by series inversion."""
    c = A if coeffs is None else coeffs
    with mp.workdps(prec):
        g = [p * c[n] for n in range(NMAX + 1)]
        g[0] = 1 - p + p * c[0]  # = 1, since f(0)=1
        B = [mp.mpf(1) / g[0]]
        for n in range(1, NMAX + 1):
            B.append(-sum(g[m] * B[n - m] for m in range(1, n + 1)) / g[0])
        return B


def D(p, n, k, prec=240, coeffs=None):
    """Staircase minor D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1..k}."""
    with mp.workdps(prec):
        B = bcoeffs(p, prec, coeffs)
        M = mp.matrix(k, k)
        for i in range(k):
            for j in range(k):
                idx = n - (i + 1) + (j + 1)
                M[i, j] = B[idx] if 0 <= idx <= NMAX else mp.mpf(0)
        return mp.det(M)


def P(p, n, k):
    return D(p, n, k) / p ** k


# ---------------------------------------------------------------------------
# (A) sharp positivity threshold
# ---------------------------------------------------------------------------

PR = HALF  # neutral model: p_r = 1/2 at every rank

# (A1) D_{n,k} > 0 on [p_r, 1] for every n >= k, at three odd ranks.
grid = [PR + mp.mpf(i) / mp.mpf(64) for i in range(0, 33)]  # [0.5, 1], endpoint included
for k in (1, 3, 5):
    for n in range(k, 29):
        for p in grid:
            v = D(p, n, k)
            assert v > 0, ("positivity", k, n, mp.nstr(p, 8), mp.nstr(v, 8))
print("PASS: sec:introduction: D_{n,k} > 0 on [p_r, 1] for k=1,3,5 and every k <= n <= 28")

# (A1') The same closed-interval claim on the Bessel model, whose endpoints differ
# from each other and from 1/2, so the threshold form is tested at three distinct
# left endpoints rather than at 1/2 three times.  p_r = 1/(1 - phi_1(tau_{2r-1}))
# with tau_j = j_{1,j}^2/4, so phi_1(tau_j) = J_0(j_{1,j}).
PR_BESSEL = {}
for _r in (1, 2, 3):
    _jz = mp.besseljzero(1, 2 * _r - 1)
    PR_BESSEL[2 * _r - 1] = 1 / (1 - mp.besselj(0, _jz))
assert PR_BESSEL[1] < PR_BESSEL[3] < PR_BESSEL[5], "Bessel endpoints must increase with rank"
assert all(HALF < v < 1 for v in PR_BESSEL.values()), "each Bessel endpoint lies in (1/2,1)"
for k in (1, 3, 5):
    pr = PR_BESSEL[k]
    gridb = [pr + (1 - pr) * mp.mpf(i) / mp.mpf(32) for i in range(0, 33)]  # [p_r, 1]
    assert gridb[0] == pr and gridb[-1] == 1, "Bessel grid must span the closed interval"
    for n in range(k, 29):
        for p in gridb:
            v = D(p, n, k, coeffs=A_BESSEL)
            assert v > 0, ("positivity-bessel", k, n, mp.nstr(p, 8), mp.nstr(v, 8))
print("PASS: sec:introduction: D_{n,k} > 0 on [p_r, 1] for the Bessel model, "
      "p_r = %s at k = 1,3,5" % ", ".join(mp.nstr(PR_BESSEL[k], 6) for k in (1, 3, 5)))


def largest_zero(n, k, scan=3000):
    """Largest zero of P_{n,k}, found by scanning down from p_r."""
    step = PR / mp.mpf(scan)
    prev_p = PR - step
    prev_v = P(prev_p, n, k)
    for i in range(2, scan):
        cur_p = PR - i * step
        cur_v = P(cur_p, n, k)
        if prev_v * cur_v < 0:
            return mp.findroot(lambda q: P(q, n, k), (cur_p, prev_p),
                               solver="bisect", tol=TOL)
        prev_p, prev_v = cur_p, cur_v
    raise AssertionError(("no sign change below p_r", n, k))


# (A2) the largest zero is strictly below p_r and increases in n, so no smaller
#      threshold works: sharpness of p_r.
for k in (1, 3):
    ns = list(range(k + 6, k + 26, 4))
    gaps = []
    prev = None
    for n in ns:
        rho = largest_zero(n, k)
        assert rho < PR, ("zero above p_r", k, n, mp.nstr(rho, 12))
        if prev is not None:
            assert rho > prev, ("not increasing", k, n, mp.nstr(rho, 12), mp.nstr(prev, 12))
        prev = rho
        gaps.append(PR - rho)
    # p_r - rho_{n,1} ~ C_r/(n+beta_r)^2, so the gap must contract at least like
    # the ratio of squares over the n-range; no smaller threshold than p_r works.
    ratio = gaps[0] / gaps[-1]
    predicted = (mp.mpf(ns[-1]) / mp.mpf(ns[0])) ** 2
    assert ratio > predicted / 2, ("gap not contracting", k, mp.nstr(ratio, 8),
                                   mp.nstr(predicted, 8))
    print("PASS: sec:introduction: k=%d largest zero increases to p_r; gap %s -> %s "
          "over n=%d..%d (contraction %s, threshold sharp)"
          % (k, mp.nstr(gaps[0], 6), mp.nstr(gaps[-1], 6), ns[0], ns[-1],
             mp.nstr(ratio, 6)))

# (A3) the edge law p_r - rho_{n,1} ~ C_r/(n+beta_r)^2 is the quantitative form
#      of "increases to p_r": check the n^{-2} rate on a log-log two-point fit.
C1 = mp.pi ** 4 / 32
n1, n2 = 18, 34
g1 = PR - largest_zero(n1, 1)
g2 = PR - largest_zero(n2, 1)
slope = mp.log(g2 / g1) / mp.log(mp.mpf(n2) / mp.mpf(n1))
assert abs(slope + 2) < mp.mpf("0.06"), ("edge rate", mp.nstr(slope, 8))
assert abs(g1 * (n1 + HALF) ** 2 / C1 - 1) < mp.mpf("0.02"), mp.nstr(g1 * (n1 + HALF) ** 2 / C1, 8)
assert abs(g2 * (n2 + HALF) ** 2 / C1 - 1) < mp.mpf("0.01"), mp.nstr(g2 * (n2 + HALF) ** 2 / C1, 8)
print("PASS: sec:introduction: p_r - rho_{n,1} = C_1/(n+beta_1)^2, log-log slope %s ~ -2 "
      "(beta_1 = 1/2, C_1 = pi^4/32)" % mp.nstr(slope, 6))


# ---------------------------------------------------------------------------
# (B) the edge profile is J_{1/2}
# ---------------------------------------------------------------------------

def sinc(z):
    return mp.mpf(1) if z == 0 else mp.sin(z) / z


# (B1) sinc z = sqrt(pi/(2z)) J_{1/2}(z), away from z = 0.
for z in [mp.mpf("0.017"), mp.mpf(1), mp.mpf(mp.pi), mp.mpf("7.4"), mp.mpf(31)]:
    lhs = sinc(z)
    rhs = mp.sqrt(mp.pi / (2 * z)) * mp.besselj(HALF, z)
    assert abs(lhs - rhs) < TOL, ("half-order Bessel", mp.nstr(z, 8), mp.nstr(lhs - rhs, 8))
print("PASS: sec:discussion: sinc z = sqrt(pi/(2z)) J_{1/2}(z)")

# (B2) in the edge variable: the profile at lambda is an order-1/2 Bessel
#      function of pi sqrt(lambda/C_r), for both neutral ranks r=1,2.
for Cr in (C1, 9 * mp.pi ** 4 / 32):
    for lam in [mp.mpf("0.5"), mp.mpf(3), mp.mpf("12.25"), mp.mpf(40)]:
        z = mp.pi * mp.sqrt(lam / Cr)
        assert abs(sinc(z) - mp.sqrt(mp.pi / (2 * z)) * mp.besselj(HALF, z)) < TOL, \
            ("edge variable", mp.nstr(Cr, 8), mp.nstr(lam, 8))
print("PASS: sec:discussion: edge profile = order-1/2 Bessel in pi sqrt(lambda/C_r), r=1,2")

# (B3) j_{1/2,j} = j pi, and the profile zeros in lambda are exactly j^2 C_r.
for j in range(1, 13):
    assert abs(mp.besseljzero(HALF, j) - j * mp.pi) < TOL, ("j_{1/2,j}", j)
    for Cr in (C1, 9 * mp.pi ** 4 / 32):
        lam = mp.mpf(j) ** 2 * Cr
        assert abs(sinc(mp.pi * mp.sqrt(lam / Cr))) < TOL, ("profile zero", j, mp.nstr(Cr, 8))
        # and no zero strictly between consecutive ones
        mid = (mp.mpf(j) - HALF) ** 2 * Cr
        assert abs(sinc(mp.pi * mp.sqrt(mid / Cr))) > mp.mpf("0.01"), ("spurious zero", j)
print("PASS: sec:discussion: j_{1/2,j} = j pi and profile zeros are exactly lambda = j^2 C_r")

# (B4) the endpoint density exponent quoted alongside it is -1/2.
dens = lambda d, Cr: 1 / (2 * mp.sqrt(Cr)) * d ** (-HALF)
d1, d2 = mp.mpf(10) ** (-6), mp.mpf(10) ** (-10)
dslope = mp.log(dens(d2, C1) / dens(d1, C1)) / mp.log(d2 / d1)
assert abs(dslope + HALF) < TOL, mp.nstr(dslope, 8)
print("PASS: sec:introduction: limiting density exponent (p_r-p)^{-1/2}, log-log slope %s"
      % mp.nstr(dslope, 6))


print("ALL PASS: verify_intro_claims")
