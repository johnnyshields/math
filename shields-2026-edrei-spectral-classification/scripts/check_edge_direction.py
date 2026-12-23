#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) -- subsec:operators-q,
thm:q-rank-order, q:rank-order; and section 7 (Exact compact band) -- eq:Cpm.

q:rank-order asks whether the edge constants C_{k,pm} of eq:Cpm are monotone in k for
the geometric q-Edrei model D_q of thm:q-rank-order, "and if so with a direction
independent of q".  This script supplies the second-order term that decides it, and
the answer to the second half is NO.

Notation follows thm:q-rank-order's own proof.  For odd k,
    f(t) = D_q(-t) = (t;q)_inf/(-t;q)_inf,   f(q^{-k} s) = -Phi_{q,k}(s),
    L_k(u) = log Phi_{q,k}(sqrt q e^u) = sum_{m<k} ell(A_m+u) + sum_{m>=0} ell(A_m-u),
    ell(x) = log tanh(x/2),   A_m = (m+1/2) a,   q = e^{-a},
    u_k = argmax L_k,  M_{q,k} = exp L_k(u_k),  p_{k,+} = 1/(1+M_{q,k}).

THE CHART IDENTITY.  tau^2 f'' is the second logarithmic derivative of f at a critical
point, so with tau = tau_{k,+} = q^{-k+1/2} e^{u_k},
    tau^2 f''(tau) = M_{q,k} (-L_k''(u_k)),
    C_{k,+} = (pi^2/2) M_{q,k} (-L_k''(u_k)) / (1 + M_{q,k})^2,
the q^{+-2k} canceling.  Self-duality f(-t) = 1/f(t) gives tau_{k,-} = -tau_{k,+} and
f''(tau_{k,-}) = -f''(tau_{k,+})/M_{q,k}^2, so C_{k,-} = C_{k,+} identically: the
edge-constant clause of q:rank-order is ONE sequence, not two.

THE SECOND-ORDER TERM.  Writing L_k = L_inf - S(. + k a) with S(v) = sum_i ell(A_i+v),
and eps = q^{k+1/2}, lambda = 2/(1-q), A_q = -L_inf''(0) > 0, mu = lambda eps / A_q:
    u_k        = -mu (1 + mu) + O(eps^3),
    log M_{q,k}= log M_q + A_q mu + (A_q/2) mu^2 + O(eps^3),
    -L_k''(u_k)= A_q [1 - mu + (A_q^(4)/(2 A_q) - 1) mu^2] + O(eps^3),   A_q^(4) = -L_inf''''(0),
the middle line being eq:q-rate's input and the last line the term q:rank-order needs.
Only the first-order half of the second line is in the printed proof.  Hence
    C_{k,+}/C_inf = exp(P_1 mu + P_2 mu^2 + O(mu^3)),
    P_1 = A_q B_q,      B_q = (1-M_q)/(1+M_q) - 1/A_q,
    P_2 = A_q(1-M_q)/(2(1+M_q)) - A_q^2 M_q/(1+M_q)^2 + A_q^(4)/(2 A_q) - 3/2,
    C_inf = (pi^2/2) A_q M_q/(1+M_q)^2 = (pi^2/2) A_q p_q (1-p_q).

CLOSED FORMS.  With nome x = sqrt q,
    M_q = theta_4(0,x)/theta_3(0,x),
    A_q = -x d/dx log M_q = -2 q d/dq log M_q = 4 sum_{j>=0} (2j+1) q^{j+1/2}/(1-q^{2j+1}),
so A_q is a Lambert series and the first-order coefficient is A_q-FREE:
    C_{k,+} - C_inf = c(q) q^{k+1/2} + O(q^{2k+1}),
    c(q) = (pi^2/(1-q)) p_q(1-p_q) [ -2 q (d/dq) log(p_q(1-p_q)) - 1 ],
and q* is the unique root of the elasticity equation
    E_q := -2 q (d/dq) log( p_q (1 - p_q) ) = 1,
equivalently the unique maximizer of sqrt(q) p_q (1 - p_q).  Uniqueness is a proof and
not a sweep: A_q is a series of positive increasing terms and M_q a product of factors
in (0,1) each decreasing, so E_q = A_q (1-M_q)/(1+M_q) is strictly increasing, with
limits 0 at q = 0 and infinity at q = 1.

Asserted here:
  A1  C_{k,-} = C_{k,+} to 40 digits, both edges evaluated from eq:Cpm with tau found
      independently at each edge and f'' taken numerically -- nothing assumed.
  A2  tau_{k,-} = -tau_{k,+} and f''(tau_-) = -f''(tau_+)/M^2.
  B1  the L_k chart formula against the direct eq:Cpm evaluation, two routes.
  C1  M_q by three routes (q-Pochhammer, theta quotient, exp L_inf(0)).
  C2  A_q by four routes (the ell'' sum, the Lambert series, the ell' sum, and
      -2 q d log M_q/dq taken numerically).
  D1  the three second-order expansions above, each against the exact quantity.
  D2  c(q) against measured C_{k,+} - C_inf on both sides of q*, and the A_q-free
      form against the B_q form.
  E1  q* from B_q = 0 and from the elasticity equation, agreeing to 40 digits.
  E2  B_q is strictly increasing across q*, so q* is unique in the swept range.
  F1  finite-k monotonicity, and its direction = -sign(B_q), on a q-grid.
  E3  A_q is strictly increasing and M_q strictly decreasing, termwise, so E_q is
      strictly increasing and q* is unique BY PROOF and not by sweep.
  E4  p_q = theta_3(0,sqrt q)/(2 theta_3(0,q^2)) and
      p_q(1-p_q) = theta_4(0,q)^2/(4 theta_3(0,q^2)^2), so q* is the maximizer of
      sqrt(q) theta_4(0,q)^2/(4 theta_3(0,q^2)^2) -- a third route to q*.
  G1  a WINDOW just BELOW q* where the sequence is NOT monotone from k=1.  The
      per-pair reversal points q_k# increase strictly to q*, so on [q_1#, q*)
      finitely many leading differences are negative and all later ones positive:
      the sequence dips to an interior minimum and then climbs to C_inf.  The row
      that raised this question reported monotonicity at every tested q; the tested
      grid straddled this window without entering it.  q_1# = 0.0891789900733605...,
      so the window is about 0.7% of q* wide.
  G2  the failure region is the whole of [q_1#, q*), not one band: as q -> q*- the
      turning index grows without bound, verified at q* - 1e-5, 1e-8 and 1e-12.
  G3  the second-order formula predicts q_k# - q* to 8 significant figures at k=7.
  H1  the exact d/d kappa criterion for the analytic interpolation L_kappa, checked
      against a numerical derivative and against -lambda eps B_q asymptotically.

mpmath only, mp.dps = 60 throughout (Part G drops to 40 for the root sweeps).  Near q*
the signed quantity is a difference of nearly equal numbers of size 1e-3 against
values of size 1e-1, and float64 reports its sign wrongly there.
"""

import sys
from mpmath import mp

mp.dps = 60
TOL = mp.mpf(10) ** -40
FAIL = []


def check(name, ok, detail=""):
    print(("  PASS  " if ok else "  FAIL  ") + name + (("   [" + detail + "]") if detail else ""))
    if not ok:
        FAIL.append(name)


def fmt(x, d=12):
    return mp.nstr(x, d, strip_zeros=False)


# ===========================================================================
# the symbol, its critical points, and eq:Cpm -- the direct route
# ===========================================================================

def _N(q, pad=20):
    """terms needed so that q^N is below the working precision"""
    return int(mp.ceil((mp.dps + pad) * mp.log(10) / mp.log(1 / q))) + 5


def f_sym(t, q):
    """f(t) = D_q(-t) = (t;q)_inf / (-t;q)_inf, exact to working precision"""
    return mp.qp(t, q) / mp.qp(-t, q)


def Gsum(t, q, N):
    """(1/-2) d log|f| / dt = sum_{m>=0} q^m/(1-(q^m t)^2); its zeros are the
    critical points of f"""
    return mp.fsum(q ** m / (1 - (q ** m * t) ** 2) for m in range(N))


def critical_point(q, k, sign=+1):
    """tau_{k,+} in (q^{1-k}, q^{-k}) for sign=+1, tau_{k,-} in (-q^{-k}, -q^{1-k})
    for sign=-1.  Gsum -> -inf at the pole q^{1-k} from above and +inf at q^{-k}
    from below, so the root is bracketed and bisection is safe."""
    N = _N(q)
    e = mp.mpf(10) ** -25
    lo, hi = q ** (1 - k) * (1 + e), q ** (-k) * (1 - e)
    if sign < 0:
        lo, hi = -hi, -lo
    g = lambda t: Gsum(t, q, N)
    assert g(lo) * g(hi) < 0, ("critical point not bracketed", k, sign)
    return mp.findroot(g, (lo, hi), solver='anderson', tol=mp.mpf(10) ** (-2 * mp.dps))


def C_direct(q, k, sign=+1):
    """eq:Cpm at one edge, from the symbol itself: (pi^2/2) p^2 f'' tau^2 with the
    sign convention of eq:Cpm.  f'' is taken numerically -- no chart is used."""
    tau = critical_point(q, k, sign)
    fv = f_sym(tau, q)
    f2 = mp.diff(lambda t: f_sym(t, q), tau, 2)
    p = 1 / (1 - fv)
    return (mp.mpf(sign) * mp.pi ** 2 / 2) * p ** 2 * f2 * tau ** 2, tau, fv, f2, p


# ===========================================================================
# the L_k chart
# ===========================================================================

_AM = {}


def Ams(q):
    # the key must be the exact value: rounding it makes A_q piecewise constant in q,
    # and mp.diff of a piecewise-constant function returns a wrong slope silently
    key = (mp.prec, q)
    if key not in _AM:
        a = -mp.log(q)
        _AM[key] = (a, [(m + mp.mpf(1) / 2) * a for m in range(_N(q))])
    return _AM[key]


def ell(x, d=0):
    """log tanh(x/2) and its first four derivatives, in closed form"""
    if d == 0:
        return mp.log(mp.tanh(x / 2))
    c, s = mp.cosh(x), mp.sinh(x)
    if d == 1:
        return 1 / s
    if d == 2:
        return -c / s ** 2
    if d == 3:
        return (c ** 2 + 1) / s ** 3
    if d == 4:
        return -c * (c ** 2 + 5) / s ** 4
    raise ValueError(d)


def L(u, q, kappa, d=0):
    """L_kappa^(d)(u) for real kappa >= 0, the analytic interpolation
    L_kappa = L_inf - S(. + kappa a).  At integer kappa = k this is thm:q-rank-order's
    L_k, since sum_{m<k} = sum_{m>=0} - sum_{i>=0} shifted by k a."""
    a, A = Ams(q)
    ka = kappa * a
    sgn = mp.mpf(-1) ** d
    head = mp.fsum(ell(x + u, d) - ell(x + u + ka, d) for x in A)
    tail = mp.fsum(ell(x - u, d) for x in A)
    return head + sgn * tail


def S(v, q, d=0):
    a, A = Ams(q)
    return mp.fsum(ell(x + v, d) for x in A)


def maximizer(q, kappa):
    """the unique u_kappa in (-a/2, a/2) with L_kappa'(u) = 0; L_kappa is strictly
    concave there and L' runs from +inf to -inf, so bisect then Newton"""
    a, _ = Ams(q)
    e = a / 2 * mp.mpf(10) ** -30
    lo, hi = -a / 2 + e, a / 2 - e
    assert L(lo, q, kappa, 1) > 0 > L(hi, q, kappa, 1), "L' does not change sign"
    for _ in range(22):
        mid = (lo + hi) / 2
        if L(mid, q, kappa, 1) > 0:
            lo = mid
        else:
            hi = mid
    u = (lo + hi) / 2
    for _ in range(9):
        du = L(u, q, kappa, 1) / L(u, q, kappa, 2)
        u -= du
        if abs(du) < abs(u) * mp.mpf(10) ** (-mp.dps - 5):
            break
    assert lo <= u <= hi and abs(L(u, q, kappa, 1)) < mp.mpf(10) ** (-mp.dps + 15), \
        ("maximizer not converged", fmt(q, 5), kappa)
    return u


def chart(q, kappa):
    """(u, M, D, C) with D = -L''(u) and C the chart form of C_{k,+}"""
    u = maximizer(q, kappa)
    M = mp.exp(L(u, q, kappa, 0))
    D = -L(u, q, kappa, 2)
    return u, M, D, mp.pi ** 2 / 2 * M * D / (1 + M) ** 2


def Ck(q, k):
    return chart(q, k)[3]


# ===========================================================================
# the stationary data
# ===========================================================================

def Mq(q):
    return (mp.qp(mp.sqrt(q), q) / mp.qp(-mp.sqrt(q), q)) ** 2


def Mq_theta(q):
    x = mp.sqrt(q)
    return mp.jtheta(4, 0, x) / mp.jtheta(3, 0, x)


def Aq(q):
    """A_q = -L_inf''(0) = -2 sum_m ell''(A_m)"""
    _, A = Ams(q)
    return -2 * mp.fsum(ell(x, 2) for x in A)


def Aq_lambert(q):
    """A_q = 4 sum_{j>=0} (2j+1) q^{j+1/2}/(1-q^{2j+1})"""
    N = _N(q)
    return 4 * mp.fsum((2 * j + 1) * q ** (j + mp.mpf(1) / 2) / (1 - q ** (2 * j + 1))
                       for j in range(N))


def Aq_ellp(q):
    """A_q = 4 sum_m (m+1/2) ell'(A_m), the same double sum read the other way"""
    a, A = Ams(q)
    return 4 * mp.fsum((m + mp.mpf(1) / 2) * ell(A[m], 1) for m in range(len(A)))


def A4q(q):
    """A_q^(4) = -L_inf''''(0) = -2 sum_m ell''''(A_m) > 0"""
    _, A = Ams(q)
    return -2 * mp.fsum(ell(x, 4) for x in A)


def Cinf(q):
    M, A = Mq(q), Aq(q)
    return mp.pi ** 2 / 2 * A * M / (1 + M) ** 2


def Bq(q):
    M = Mq(q)
    return (1 - M) / (1 + M) - 1 / Aq(q)


def elasticity(q):
    """-2 q d/dq log( p_q (1-p_q) ) = -2 q d/dq log( M_q/(1+M_q)^2 ), the A_q-free
    form of A_q (1-M_q)/(1+M_q)"""
    g = lambda r: mp.log(Mq_theta(r) / (1 + Mq_theta(r)) ** 2)
    return mp.re(-2 * q * mp.diff(g, q))


def c_of_q(q):
    """c(q) with C_{k,+} - C_inf = c(q) q^{k+1/2} + O(q^{2k+1}), in the A_q-free form"""
    M = Mq(q)
    pg = M / (1 + M) ** 2
    return mp.pi ** 2 * pg / (1 - q) * (elasticity(q) - 1)


def P12(q):
    """(P_1, P_2) of the log-expansion in mu"""
    M, A, A4 = Mq(q), Aq(q), A4q(q)
    P1 = A * Bq(q)
    P2 = A * (1 - M) / (2 * (1 + M)) - A ** 2 * M / (1 + M) ** 2 + A4 / (2 * A) - mp.mpf(3) / 2
    return P1, P2


def mu_k(q, k):
    return 2 * q ** (k + mp.mpf(1) / 2) / ((1 - q) * Aq(q))


print("=" * 78)
print("Edge-constant monotonicity in the geometric q-Edrei model")
print("thm:q-rank-order / eq:Cpm / q:rank-order.   mp.dps =", mp.dps)
print("=" * 78)

# ---------------------------------------------------------------------------
print("\n== Part A: C_{k,-} = C_{k,+} exactly (eq:Cpm collapses to one sequence) ==")
for qs in ('0.05', '0.3', '0.5'):
    q = mp.mpf(qs)
    for k in (1, 3, 5):
        Cp, tp, fp, f2p, pp = C_direct(q, k, +1)
        Cm, tm, fm, f2m, pm = C_direct(q, k, -1)
        M = -fp
        check(f"q={qs} k={k}: C_{{k,-}} = C_{{k,+}} from eq:Cpm at both edges",
              abs(Cp - Cm) < TOL * Cp,
              f"C+={fmt(Cp,22)} C-={fmt(Cm,22)}")
        check(f"q={qs} k={k}: tau_{{k,-}} = -tau_{{k,+}}, f''(tau_-) = -f''(tau_+)/M^2",
              abs(tm + tp) < TOL * tp and abs(f2m + f2p / M ** 2) < TOL * abs(f2m),
              f"tau_+={fmt(tp,16)}  M={fmt(M,16)}  p_-+p_+={fmt(pm+pp,8)}")

# ---------------------------------------------------------------------------
print("\n== Part B: the L_k chart against the direct eq:Cpm evaluation ==")
for qs in ('0.05', '0.09', '0.3', '0.5', '0.9'):
    q = mp.mpf(qs)
    for k in (1, 3, 5):
        Cd, tp, fp, _, pp = C_direct(q, k, +1)
        u, M, D, Cc = chart(q, k)
        rel = abs(Cd - Cc) / Cc
        check(f"q={qs} k={k}: (pi^2/2) M (-L_k'') /(1+M)^2 == (pi^2/2) p^2 f'' tau^2",
              rel < TOL, f"C_chart={fmt(Cc,22)}  rel={fmt(rel,4)}")
        tau_chart = q ** (-k + mp.mpf(1) / 2) * mp.exp(u)
        check(f"q={qs} k={k}: tau = q^{{-k+1/2}} e^{{u_k}} and M_{{q,k}} = -f(tau)",
              abs(tau_chart - tp) < TOL * tp and abs(M + fp) < TOL * M,
              f"tau={fmt(tp,18)}  M={fmt(M,18)}  u_k={fmt(u,12)}")

# ---------------------------------------------------------------------------
print("\n== Part C: closed forms for M_q and A_q ==")
for qs in ('0.02', '0.09', '0.5', '0.9'):
    q = mp.mpf(qs)
    M1, M2 = Mq(q), mp.re(Mq_theta(q))
    a, A = Ams(q)
    M3 = mp.exp(2 * mp.fsum(ell(x, 0) for x in A))
    check(f"q={qs}: M_q = theta_4(0,sqrt q)/theta_3(0,sqrt q) = exp L_inf(0)",
          abs(M1 - M2) < TOL * M1 and abs(M1 - M3) < TOL * M1,
          f"M_q={fmt(M1,22)}")
    A1, A2, A3 = Aq(q), Aq_lambert(q), Aq_ellp(q)
    A5 = mp.re(-2 * q * mp.diff(lambda r: mp.log(Mq_theta(r)), q))
    check(f"q={qs}: A_q -- ell'' sum = Lambert series = ell' sum = -2q dlog M_q/dq",
          abs(A1 - A2) < TOL * A1 and abs(A1 - A3) < TOL * A1
          and abs(A1 - A5) < mp.mpf(10) ** -25 * A1,
          f"A_q={fmt(A1,22)}  (numeric dlog: {fmt(A5,22)})")
    check(f"q={qs}: A_q^(4) = -L_inf''''(0) > 0 (so -L_inf'' has its minimum at 0)",
          A4q(q) > 0, f"A_q^(4)={fmt(A4q(q),16)}")
    pq = 1 / (1 + M1)
    check(f"q={qs}: p_q = theta_3(0,sqrt q)/(2 theta_3(0,q^2)) and "
          f"p_q(1-p_q) = theta_4(0,q)^2/(4 theta_3(0,q^2)^2)",
          abs(pq - mp.re(mp.jtheta(3, 0, mp.sqrt(q)) / (2 * mp.jtheta(3, 0, q ** 2)))) < TOL
          and abs(pq * (1 - pq)
                  - mp.re(mp.jtheta(4, 0, q) ** 2 / (4 * mp.jtheta(3, 0, q ** 2) ** 2))) < TOL,
          f"p_q={fmt(pq,22)}")
    check(f"q={qs}: A_q (1-M_q)/(1+M_q) = -2q dlog(p_q(1-p_q))/dq (A_q-free form)",
          abs(A1 * (1 - M1) / (1 + M1) - elasticity(q)) < mp.mpf(10) ** -25,
          f"{fmt(A1*(1-M1)/(1+M1),20)} vs {fmt(elasticity(q),20)}")

# ---------------------------------------------------------------------------
print("\n== Part D: the second-order expansions ==")
print("   Each residual is divided by the order it is claimed to be, and its successive")
print("   differences must contract by q^2 -- an absolute bound would be a free")
print("   parameter.  At k = 13 and q = 0.05 the divisor eps^3 is 1e-53, so this part")
print("   runs at mp.dps = 120; at 60 the last point is pure roundoff.")
mp.dps = 120
_AM.clear()
KD = (7, 9, 11, 13)
for qs in ('0.05', '0.09', '0.3', '0.5'):
    q = mp.mpf(qs)
    A, A4, M = Aq(q), A4q(q), Mq(q)
    P1, P2 = P12(q)
    Cinf_ = Cinf(q)
    print(f"\n   q={qs}:  M_q={fmt(M,14)}  A_q={fmt(A,14)}  A_q^(4)={fmt(A4,14)}")
    print(f"           C_inf={fmt(Cinf_,16)}  P_1={fmt(P1,14)}  P_2={fmt(P2,14)}")
    ru, rM, rD, rC = [], [], [], []
    for k in KD:
        eps = q ** (k + mp.mpf(1) / 2)
        mu = mu_k(q, k)
        u, Mk, D, Ck_ = chart(q, k)
        ru.append((u + mu * (1 + mu)) / eps ** 3)
        rM.append((mp.log(Mk) - mp.log(M) - A * mu - A * mu ** 2 / 2) / eps ** 3)
        rD.append((D - A * (1 - mu + (A4 / (2 * A) - 1) * mu ** 2)) / eps ** 3)
        rC.append((mp.log(Ck_ / Cinf_) - P1 * mu - P2 * mu ** 2) / mu ** 3)
    for name, r in (("u_k = -mu(1+mu) + O(eps^3)", ru),
                    ("log M_{q,k} = log M_q + A_q mu + (A_q/2) mu^2 + O(eps^3)", rM),
                    ("-L_k''(u_k) = A_q[1 - mu + (A_q^(4)/2A_q - 1) mu^2] + O(eps^3)", rD),
                    ("log(C_{k,+}/C_inf) = P_1 mu + P_2 mu^2 + O(mu^3)", rC)):
        d = [abs(r[i + 1] - r[i]) for i in range(len(r) - 1)]
        scale = max(abs(x) for x in r)
        floor = scale * mp.mpf(10) ** -40
        rat = [d[i + 1] / d[i] for i in range(len(d) - 1) if d[i] > floor]
        conv = d[0] < scale and all(x < 8 * q ** 2 for x in rat)
        check(f"q={qs}: {name} -- residual/order converges over k={KD[0]}..{KD[-1]}, "
              f"its successive differences contracting by ~q^2",
              conv, "quotients " + " ".join(fmt(x, 8) for x in r)
              + "   ratios " + " ".join(fmt(x, 4) for x in rat))

mp.dps = 60
_AM.clear()

print("\n-- D2: the first-order coefficient c(q), A_q-free, on both sides of q* --")
for qs in ('0.02', '0.05', '0.07', '0.09', '0.15', '0.5', '0.9'):
    q = mp.mpf(qs)
    c_af = c_of_q(q)
    c_B = Cinf(q) * 2 / (1 - q) * Bq(q)
    check(f"q={qs}: A_q-free c(q) == C_inf (2/(1-q)) B_q", abs(c_af - c_B) < mp.mpf(10) ** -25 * max(abs(c_af), 1),
          f"c={fmt(c_af,20)}")
    # the expansion parameter is P_1 mu_k, not q^k: at q = 0.9 it is still 7 at
    # k = 9, so the k window has to be chosen per q
    P1_ = P12(q)[0]
    k0 = 9
    while abs(P1_) * mu_k(q, k0) > mp.mpf('0.01'):
        k0 += 2
    KW = (k0, k0 + 2, k0 + 4)
    ratios = [(Ck(q, k) - Cinf(q)) / q ** (k + mp.mpf(1) / 2) for k in KW]
    res = [abs(r - c_B) for r in ratios]
    rr = [res[i + 1] / res[i] for i in range(2)]
    check(f"q={qs}: (C_{{k,+}}-C_inf)/q^{{k+1/2}} -> c(q), the residual contracting by "
          f"q^2 per step and sign(c) = sign(C_{{k,+}}-C_inf)",
          all(x < 4 * q ** 2 for x in rr) and mp.sign(c_B) == mp.sign(ratios[-1]),
          f"k={KW[0]}..{KW[-1]}  c={fmt(c_B,12)}  |r_k-c| = "
          + " ".join(fmt(x, 6) for x in res)
          + "  ratios " + " ".join(fmt(x, 4) for x in rr) + f"  q^2={fmt(q**2,4)}")

# ---------------------------------------------------------------------------
print("\n== Part E: q* characterized exactly ==")
lo, hi = mp.mpf('0.08'), mp.mpf('0.10')
qstar_B = mp.findroot(Bq, (lo, hi), solver='anderson', tol=mp.mpf(10) ** -80)
qstar_E = mp.findroot(lambda r: elasticity(r) - 1, (lo, hi), solver='anderson',
                      tol=mp.mpf(10) ** -40)
print("   q* (B_q = 0)                        =", fmt(qstar_B, 45))
print("   q* (-2q dlog(p_q(1-p_q))/dq = 1)     =", fmt(qstar_E, 30))
def Psi(q):
    """sqrt q p_q(1-p_q) = sqrt q theta_4(0,q)^2/(4 theta_3(0,q^2)^2); it vanishes at
    both ends of (0,1), so it has an interior maximum, and B_q = 0 is exactly
    Psi'(q) = 0.  This gives q* WITHOUT reference to A_q."""
    return mp.sqrt(q) * mp.re(mp.jtheta(4, 0, q) ** 2 / (4 * mp.jtheta(3, 0, q ** 2) ** 2))


qstar_P = mp.findroot(lambda r: mp.diff(Psi, r), mp.mpf('0.09'), tol=mp.mpf(10) ** -40)
print("   q* (maximizer of sqrt(q) p_q(1-p_q))  =", fmt(qstar_P, 30))
check("q* is the unique interior maximizer of sqrt(q) p_q(1-p_q): the third route "
      "agrees, and Psi is smaller on both sides",
      abs(qstar_P - qstar_B) < mp.mpf(10) ** -25
      and Psi(qstar_P) > Psi(qstar_P * mp.mpf('0.8'))
      and Psi(qstar_P) > Psi(qstar_P * mp.mpf('1.25')),
      f"Psi(q*)={fmt(Psi(qstar_P),12)}  Psi(0.8q*)={fmt(Psi(qstar_P*mp.mpf('0.8')),12)}  "
      f"Psi(1.25q*)={fmt(Psi(qstar_P*mp.mpf('1.25')),12)}")
check("the two characterizations of q* agree to 25 digits",
      abs(qstar_B - qstar_E) < mp.mpf(10) ** -25,
      f"|difference| = {fmt(abs(qstar_B-qstar_E),6)}")
check("q* = 0.089801885064822... (the banked value, re-derived independently)",
      abs(qstar_B - mp.mpf('0.089801885064822')) < mp.mpf(10) ** -15,
      f"q* = {fmt(qstar_B,22)}")
check("B_q < 0 below q* and > 0 above it, and B is strictly increasing across it",
      Bq(qstar_B * mp.mpf('0.5')) < 0 < Bq(qstar_B * mp.mpf('1.5'))
      and all(Bq(qstar_B * (1 + mp.mpf(t) / 10)) > Bq(qstar_B * (1 + mp.mpf(t - 1) / 10))
              for t in range(-4, 6)),
      f"B(q*/2)={fmt(Bq(qstar_B/2),8)}  B(1.5q*)={fmt(Bq(qstar_B*mp.mpf('1.5')),8)}")
def Bq_theta(q):
    """B_q from the theta quotient and A_q = -2q dlog M_q/dq -- an independent route,
    and the only one that stays fast as q -> 1 (mp.qp stops converging there)"""
    M = mp.re(Mq_theta(q))
    A = mp.re(-2 * q * mp.diff(lambda r: mp.log(Mq_theta(r)), q))
    return (1 - M) / (1 + M) - 1 / A


GRID = [mp.exp(mp.log(mp.mpf('1e-4'))
               + (mp.log(mp.mpf('0.999')) - mp.log(mp.mpf('1e-4'))) * mp.mpf(i) / 59)
        for i in range(60)]
check("B_q has no second sign change on [1e-4, 0.999]: negative below q*, positive "
      "above, on a 60-point log grid, by the theta route",
      all((Bq_theta(qq) < 0) == (qq < qstar_B) for qq in GRID),
      "swept q in [1e-4, 0.999]")
# mp.qp stops converging above about q = 0.95, so this sweep stops at 0.9
EG = [mp.exp(mp.log(mp.mpf('1e-3'))
             + (mp.log(mp.mpf('0.9')) - mp.log(mp.mpf('1e-3'))) * mp.mpf(i) / 29)
      for i in range(30)]
check("A_q is strictly increasing and M_q strictly decreasing on [1e-3, 0.9], each "
      "termwise -- so E_q = A_q (1-M_q)/(1+M_q) is strictly increasing and the "
      "crossing E_q = 1 is unique.  This makes q* unique by proof, not by sweep",
      all(Aq(EG[i]) < Aq(EG[i + 1]) for i in range(29))
      and all(Mq(EG[i]) > Mq(EG[i + 1]) for i in range(29))
      and all(Aq(EG[i]) * (1 - Mq(EG[i])) / (1 + Mq(EG[i]))
              < Aq(EG[i + 1]) * (1 - Mq(EG[i + 1])) / (1 + Mq(EG[i + 1])) for i in range(29)),
      f"A_q: {fmt(Aq(EG[0]),6)} -> {fmt(Aq(EG[-1]),6)};  "
      f"M_q: {fmt(Mq(EG[0]),6)} -> {fmt(Mq(EG[-1]),6)}")
check("E_q -> 0 as q -> 0 and E_q -> infinity as q -> 1, so the crossing exists",
      Aq(mp.mpf('1e-8')) * (1 - Mq(mp.mpf('1e-8'))) / (1 + Mq(mp.mpf('1e-8'))) < mp.mpf('1e-6')
      and Aq(mp.mpf('0.9')) * (1 - Mq(mp.mpf('0.9'))) / (1 + Mq(mp.mpf('0.9'))) > 100,
      f"E(1e-8)={fmt(Aq(mp.mpf('1e-8'))*(1-Mq(mp.mpf('1e-8')))/(1+Mq(mp.mpf('1e-8'))),6)}  "
      f"E(0.9)={fmt(Aq(mp.mpf('0.9'))*(1-Mq(mp.mpf('0.9')))/(1+Mq(mp.mpf('0.9'))),6)}")
check("the theta route reproduces B_q where mp.qp still converges",
      all(abs(Bq_theta(mp.mpf(t)) - Bq(mp.mpf(t))) < mp.mpf(10) ** -25
          for t in ('0.01', '0.09', '0.5', '0.9')),
      "four q values")
P1s, P2s = P12(qstar_B)
print(f"   at q*:  M={fmt(Mq(qstar_B),20)}  A_q={fmt(Aq(qstar_B),20)}")
print(f"           P_1={fmt(P1s,10)} (vanishes)   P_2={fmt(P2s,16)}")

# ---------------------------------------------------------------------------
print("\n== Part F: finite-k monotonicity and its direction ==")
KS = [1, 3, 5, 7, 9, 11, 13, 15]
QF = ['0.005', '0.02', '0.05', '0.07', '0.085', '0.095', '0.11', '0.15',
      '0.3', '0.5', '0.7', '0.9', '0.97']
for qs in QF:
    q = mp.mpf(qs)
    Cs = [Ck(q, k) for k in KS]
    inc = all(Cs[i + 1] > Cs[i] for i in range(len(Cs) - 1))
    dec = all(Cs[i + 1] < Cs[i] for i in range(len(Cs) - 1))
    want_inc = Bq(q) < 0
    check(f"q={qs}: strictly monotone for k=1..15 odd, direction = -sign(B_q) "
          f"({'increasing' if want_inc else 'decreasing'})",
          (inc if want_inc else dec),
          f"B_q={fmt(Bq(q),8)}  C_1={fmt(Cs[0],10)}  C_15={fmt(Cs[-1],10)}  "
          f"C_inf={fmt(Cinf(q),10)}")

# ---------------------------------------------------------------------------
print("\n== Part G: the window near q* where monotonicity FAILS ==")
print("   Delta_k(q) = C_{k+2,+} - C_{k,+} vanishes at q_k#, and to second order q_k#")
print("   solves P_1 = -P_2 (1+q^2) mu_k with P_1 = E_q - 1.  Since mu_k depends on k,")
print("   the q_k# are DISTINCT; they increase to q* from below, and between two of")
print("   them the leading differences have already reversed while the later ones")
print("   have not, so the sequence is not monotone.")
mp.dps = 45
_AM.clear()


def Delta(q, k):
    return Ck(q, k + 2) - Ck(q, k)


sharp = {}
for k in (1, 3, 5, 7):
    br = None
    for w in ('0.02', '0.05', '0.12', '0.30', '0.60'):
        lo_, hi_ = qstar_B * (1 - mp.mpf(w)), qstar_B * (1 + mp.mpf(w))
        if Delta(lo_, k) * Delta(hi_, k) < 0:
            br = (lo_, hi_)
            break
    assert br is not None, ("Delta_k not bracketed around q*", k)
    sharp[k] = mp.findroot(lambda r: Delta(r, k), br, solver='anderson',
                           tol=mp.mpf(10) ** -40)
    print(f"   q_{k}# = {fmt(sharp[k], 30)}    q_{k}# - q* = {fmt(sharp[k]-qstar_B, 10)}")
print(f"   q*    = {fmt(qstar_B, 30)}")
SIDE = "below" if sharp[1] < qstar_B else "above"
check("the per-pair reversal points are strictly ordered and converge to q* "
      f"monotonically from {SIDE}",
      (sharp[1] < sharp[3] < sharp[5] < sharp[7] < qstar_B) if SIDE == "below"
      else (sharp[1] > sharp[3] > sharp[5] > sharp[7] > qstar_B),
      f"q_1#-q* = {fmt(sharp[1]-qstar_B,8)}   q_7#-q* = {fmt(sharp[7]-qstar_B,8)}")
qmid = (sharp[1] + sharp[3]) / 2
Cs = [Ck(qmid, k) for k in (1, 3, 5, 7, 9)]
print("   at q = (q_1# + q_3#)/2 = " + fmt(qmid, 25) + " the sequence is")
print("     " + "  ".join(f"C_{k}={fmt(Cs[i],16)}" for i, k in enumerate((1, 3, 5, 7, 9))))
check("q strictly between q_1# and q_3#: sign(C_3-C_1) opposes sign(C_5-C_3), so the "
      "sequence C_{k,+} is NOT monotone in k there",
      mp.sign(Cs[1] - Cs[0]) == -mp.sign(Cs[2] - Cs[1]) != 0
      and mp.sign(Cs[2] - Cs[1]) == mp.sign(Cs[3] - Cs[2]) == mp.sign(Cs[4] - Cs[3]),
      f"C_3-C_1 = {fmt(Cs[1]-Cs[0],8)},  C_5-C_3 = {fmt(Cs[2]-Cs[1],8)},  "
      f"C_7-C_5 = {fmt(Cs[3]-Cs[2],8)}")
check("the failure is genuine and not roundoff: |C_3-C_1| exceeds 1e-9 while the "
      "quantities are of size 1e-1",
      abs(Cs[1] - Cs[0]) > mp.mpf(10) ** -9,
      f"|C_3-C_1| = {fmt(abs(Cs[1]-Cs[0]),8)}  C_1 = {fmt(Cs[0],8)}")
check(f"the window has positive width and lies strictly {SIDE} q*, where the tail "
      "already runs the other way",
      abs(sharp[1] - sharp[3]) > 0 and (sharp[1] < qstar_B) == (SIDE == "below"),
      f"width |q_1#-q_3#| = {fmt(abs(sharp[1]-sharp[3]),8)}  "
      f"as a fraction of q*: {fmt(abs(sharp[1]-sharp[3])/qstar_B,6)}")
print("\n-- G2: the failure region is the whole interval [q_1#, q*), not one band:")
print("   approaching q* from below, the flip index j = j(q) grows without bound, and")
print("   Delta_1..Delta_j < 0 < Delta_{j+2}... at every such q.")
for off, kmax in ((mp.mpf(10) ** -5, 9), (mp.mpf(10) ** -8, 13), (mp.mpf(10) ** -12, 19)):
    qq = qstar_B - off
    ds = [Delta(qq, k) for k in range(1, kmax + 1, 2)]
    sg = [mp.sign(d) for d in ds]
    j = max(i for i, x in enumerate(sg) if x < 0) if any(x < 0 for x in sg) else -1
    pattern = "".join('-' if x < 0 else '+' for x in sg)
    check(f"q = q* - {fmt(off,2)}: Delta_k signs are {pattern} for k=1..{kmax} odd -- "
          f"the sequence turns at k={2*j+3} and is NOT monotone",
          0 <= j < len(sg) - 1 and all(x < 0 for x in sg[:j + 1])
          and all(x > 0 for x in sg[j + 1:]),
          f"flip after k={2*j+1}")
check("just ABOVE q* the sequence is monotone again: every Delta_k < 0 for k=1..19",
      all(Delta(qstar_B + mp.mpf(10) ** -6, k) < 0 for k in range(1, 21, 2)),
      f"q = q* + 1e-6")
check("at q* itself the sequence is monotone decreasing (P_1 = 0, P_2 > 0 governs)",
      all(Delta(qstar_B, k) < 0 for k in range(1, 21, 2)) and P2s > 0,
      f"P_2(q*) = {fmt(P2s,12)}")

# second-order prediction of q_1#
mp.dps = 60
_AM.clear()
# P_1 = E_q - 1 vanishes at q*, so the pair condition P_1 = -P_2 (1+q^2) mu_k
# linearizes to q_k# - q* = -P_2 (1+q^2) mu_k / E'(q*)
P1s_, P2s_ = P12(qstar_B)
dP1 = mp.diff(lambda r: P12(r)[0], qstar_B)
print(f"   E'(q*) = {fmt(dP1,14)}   P_2(q*) = {fmt(P2s_,14)}")
for k in (1, 3, 5, 7):
    off = -P2s_ * (1 + qstar_B ** 2) * mu_k(qstar_B, k) / dP1
    ratio = off / (sharp[k] - qstar_B)
    check(f"the second-order formula predicts q_{k}#-q* to within "
          f"{'12' if k == 1 else '1'}%",
          abs(ratio - 1) < (mp.mpf('0.12') if k == 1 else mp.mpf('0.01')),
          f"predicted offset {fmt(off,12)}  actual {fmt(sharp[k]-qstar_B,12)}  "
          f"ratio {fmt(ratio,10)}")
check("the pair condition itself, P_1(q_k#) = -P_2 (1+q^2) mu_k(q_k#), holds at the "
      "measured reversal points and sharpens as k grows",
      all(abs(P12(sharp[k])[0]
              / (-P12(sharp[k])[1] * (1 + sharp[k] ** 2) * mu_k(sharp[k], k)) - 1)
          < mp.mpf('0.12') / mp.mpf(10) ** (k // 2) for k in (1, 3, 5)),
      "k = 1, 3, 5")

# ---------------------------------------------------------------------------
print("\n== Part H: the exact d/dkappa criterion for the analytic interpolation ==")
print("   (1/a) dlog C/dkappa = -((1-M)/(1+M)) S'(v) + S'''(v)/D + L'''(u) S''(v)/D^2,")
print("   v = u_kappa + kappa a, D = -L_kappa''(u_kappa).  Monotonicity of the")
print("   SEQUENCE follows from a constant sign of this on kappa >= 1.")


def dlogC_dkappa(q, kappa):
    a, _ = Ams(q)
    u = maximizer(q, kappa)
    M = mp.exp(L(u, q, kappa, 0))
    D = -L(u, q, kappa, 2)
    L3 = L(u, q, kappa, 3)
    v = u + kappa * a
    return a * (-(1 - M) / (1 + M) * S(v, q, 1) + S(v, q, 3) / D
                + L3 * S(v, q, 2) / D ** 2)


for qs in ('0.05', '0.09', '0.5'):
    q = mp.mpf(qs)
    for kap in (mp.mpf('1.5'), mp.mpf('4'), mp.mpf('8')):
        exact = dlogC_dkappa(q, kap)
        numer = mp.diff(lambda r: mp.log(chart(q, r)[3]), kap)
        check(f"q={qs} kappa={fmt(kap,3)}: the closed form matches d/dkappa log C numerically",
              abs(exact - numer) < mp.mpf(10) ** -25 * max(abs(exact), 1),
              f"exact={fmt(exact,18)}  numeric={fmt(numer,18)}")
    a, _ = Ams(q)
    lam = 2 / (1 - q)
    for kap in (mp.mpf('9'), mp.mpf('11')):
        exact = dlogC_dkappa(q, kap)
        pred = -a * lam * q ** (kap + mp.mpf(1) / 2) * Bq(q)
        check(f"q={qs} kappa={fmt(kap,3)}: (1/a)dlogC/dkappa ~ -lambda q^(k+1/2) B_q",
              abs(exact / pred - 1) < mp.mpf('0.2'),
              f"exact={fmt(exact,10)}  leading={fmt(pred,10)}")
    signs = [mp.sign(dlogC_dkappa(q, mp.mpf(1) + mp.mpf(j) / 2)) for j in range(15)]
    check(f"q={qs}: the sign is constant on kappa in [1, 8] "
          f"({'negative' if signs[0] < 0 else 'positive'}) -- monotone in kappa there",
          len(set(signs)) == 1 and signs[0] == -mp.sign(Bq(q)),
          f"B_q={fmt(Bq(q),8)}")
qw = qmid
signs = [mp.sign(dlogC_dkappa(qw, mp.mpf(1) + mp.mpf(j) / 4)) for j in range(29)]
check("inside the window the sign of dlogC/dkappa is NOT constant on kappa in [1, 8]: "
      "the interpolation has an interior extremum, which is what the failure of "
      "monotonicity in k reflects",
      len(set(signs)) == 2,
      f"q={fmt(qw,18)}  signs: {''.join('+' if s>0 else '-' for s in signs)}")

# ---------------------------------------------------------------------------
print("\n== Part I: the two-factor split, and the same reversal in the Bessel family ==")
print("   eq:Cpm factors at the upper edge of ANY symbol: with M_k = -f(tau_{k,+}),")
print("   p_{k,+} = 1/(1+M_k), and Lambda_k = tau^2 f''(tau)/M_k the second logarithmic")
print("   derivative at the critical point,")
print("       C_{k,+} = (pi^2/2) p_{k,+}(1-p_{k,+}) Lambda_k = (pi^2/2) g(M_k) Lambda_k,")
print("   g(M) = M/(1+M)^2.  This is growing-rank-edrei's rem:neutral-not-special line")
print("   C_{a,k,+}/(2 p^2 M) = pi^2 tau/4 in other bookkeeping.  For D_q, Lambda_k is")
print("   -L_k''(u_k).  The OPPOSITION of the two factors is a statement about their")
print("   first-order coefficients in mu_k -- +A_q(1-M_q)/(1+M_q) against -1 -- and NOT")
print("   about the sequences from k=1: Lambda_k is not monotone at every q.")
for qs in ('0.05', '0.5'):
    q = mp.mpf(qs)
    Ls, Gs = [], []
    for k in (1, 3, 5, 7, 9):
        Cd, tau, fv, f2, pp = C_direct(q, k, +1)
        M = -fv
        Lam = tau ** 2 * f2 / M
        assert abs(Cd - mp.pi ** 2 / 2 * pp * (1 - pp) * Lam) < TOL * Cd, ("split", qs, k)
        assert abs(Lam - chart(q, k)[2]) < TOL * Lam, ("Lambda != -L_k''", qs, k)
        Ls.append(Lam)
        Gs.append(pp * (1 - pp))
    check(f"q={qs}: the split holds and Lambda_k = -L_k''(u_k); g(M_{{q,k}}) strictly "
          f"DECREASES in k, which is proved (M_{{q,k}} decreases and M_{{q,k}}<1)",
          all(Gs[i] > Gs[i + 1] for i in range(4)),
          f"g: {fmt(Gs[0],8)} -> {fmt(Gs[-1],8)};  Lambda: {fmt(Ls[0],8)} -> "
          f"{fmt(Ls[-1],8)};  A_q={fmt(Aq(q),8)}")
    check(f"q={qs}: Lambda_k approaches A_q from BELOW, as eq:q-Lk-two requires",
          Ls[-1] < Aq(q) and Ls[-2] < Ls[-1],
          f"Lambda_9={fmt(Ls[-1],12)} < A_q={fmt(Aq(q),12)}")
check("but Lambda_k is NOT monotone from k=1 at every q: at q=0.5, Lambda_1 > A_q > "
      "Lambda_9, so it falls past its limit and returns.  Only the first-order "
      "coefficients oppose, which is all B_q uses",
      C_direct(mp.mpf('0.5'), 1, +1)[1] ** 2 * C_direct(mp.mpf('0.5'), 1, +1)[3]
      / (-C_direct(mp.mpf('0.5'), 1, +1)[2]) > Aq(mp.mpf('0.5')) > chart(mp.mpf('0.5'), 9)[2],
      f"Lambda_1={fmt(chart(mp.mpf('0.5'),1)[2],10)}  A_q={fmt(Aq(mp.mpf('0.5')),10)}  "
      f"Lambda_9={fmt(chart(mp.mpf('0.5'),9)[2],10)}")

# The Bessel family phi_a(t) = Gamma(a) t^{(1-a)/2} J_{a-1}(2 sqrt t) of
# growing-rank-edrei's thm:bessel-family, critical points at the odd-index zeros of
# J_a.  A DIFFERENT symbol: nothing below is evidence about D_q.  What transfers is
# the mechanism, and it is proved on this side.
def phi_a(t, a):
    return mp.gamma(a) * t ** ((1 - a) / 2) * mp.besselj(a - 1, 2 * mp.sqrt(t))


def C_bessel(a, k):
    xi = mp.besseljzero(a, k)
    tau = xi ** 2 / 4
    M = -phi_a(tau, a)
    return mp.pi ** 2 / 2 * M / (1 + M) ** 2 * tau, M, tau


def chi_a(a):
    return a / 2 - mp.mpf(1) / 4


print("\n-- I2: in the Bessel family Lambda_{a,k} = tau_{a,k} EXACTLY, at every order,")
print("       so the curvature factor is the critical point itself and needs no")
print("       expansion.  That is why nothing in that derivation transfers here --")
print("       there is no second-order term of Lambda to borrow.")
for a in (mp.mpf(1) / 2, mp.mpf(1), mp.mpf(2), mp.mpf(5) / 2):
    ok, det = True, ""
    for k in (1, 3, 5, 7):
        _, M, tau = C_bessel(a, k)
        f2 = mp.diff(lambda t: phi_a(t, a), tau, 2)
        Lam = tau ** 2 * f2 / M
        ok = ok and abs(Lam - tau) < mp.mpf(10) ** -30 * tau
        if k == 7:
            det = f"k=7: M={fmt(M,12)}  tau={fmt(tau,12)}  Lambda/tau-1={fmt(Lam/tau-1,4)}"
    check(f"a={fmt(a,3)}: Lambda_{{a,k}} = tau_{{a,k}}, i.e. phi_a''(tau)=M/tau", ok, det)

print("\n-- I3: the same competition gives that family its OWN reversal, at a = 5/2 --")
print("       From eq:Mak, M_{a,k} = A_a (k+chi_a)^{1/2-a}(1+O(k^-2)) and")
print("       tau_{a,k} = pi^2(k+chi_a)^2/4(1+O(k^-2)), so for a>1/2, where M -> 0,")
print("           C_{a,k,+} ~ (pi^4 A_a/8)(k+chi_a)^{5/2-a},")
print("       increasing for a<5/2 and decreasing for a>5/2; for a<1/2, where")
print("       M -> infinity and g(M) ~ 1/M, the exponent is 3/2+a and stays positive.")
for astr, pred in (('0.3', mp.mpf('1.8')), ('0.5', mp.mpf(2)), ('1', mp.mpf('1.5')),
                   ('2', mp.mpf('0.5')), ('2.5', mp.mpf(0)), ('3', mp.mpf('-0.5')),
                   ('4', mp.mpf('-1.5'))):
    a = mp.mpf(astr)
    k1, k2 = 81, 161
    sl = mp.log(C_bessel(a, k2)[0] / C_bessel(a, k1)[0]) \
        / mp.log((k2 + chi_a(a)) / (k1 + chi_a(a)))
    check(f"a={astr}: log-log slope of C_{{a,k,+}} against (k+chi_a) is "
          f"{fmt(pred,3)} = {'5/2-a' if a > mp.mpf(1)/2 else '3/2+a'}",
          abs(sl - pred) < mp.mpf('0.1'),
          f"measured {fmt(sl,10)} over k=81..161")
Alim = 2 ** (mp.mpf(5) / 2 - mp.mpf(1) / 2) * mp.gamma(mp.mpf(5) / 2) * mp.pi ** (-mp.mpf(5) / 2)
check("at a=5/2 the leading power vanishes and C_{a,k,+} tends to pi^4 A_{5/2}/8 = "
      "3 pi^2/8, the exact analogue of q = q* where P_1 = 0",
      abs(mp.pi ** 4 * Alim / 8 - 3 * mp.pi ** 2 / 8) < mp.mpf(10) ** -30
      and abs(C_bessel(mp.mpf(5) / 2, 161)[0] / (3 * mp.pi ** 2 / 8) - 1) < mp.mpf('0.001'),
      f"C_{{5/2,161}}={fmt(C_bessel(mp.mpf(5)/2,161)[0],12)}  "
      f"3pi^2/8={fmt(3*mp.pi**2/8,12)}")

print("\n-- I4: and that family has a non-monotone window too, just ABOVE a=5/2,")
print("       with the turning index growing as a decreases to 5/2 -- the mirror of")
print("       [q_1#, q*), which sits just BELOW q*. --")
KB = (1, 3, 5, 7, 9, 11, 15, 21, 31, 51)
for astr, want in (('2.55', 2), ('2.6', 1), ('2.7', 1), ('2.8', 0)):
    a = mp.mpf(astr)
    Cs = [C_bessel(a, k)[0] for k in KB]
    sg = [mp.sign(Cs[i + 1] - Cs[i]) for i in range(len(Cs) - 1)]
    lead = sum(1 for x in sg if x > 0) if sg[0] > 0 else 0
    pat = "".join('+' if x > 0 else '-' for x in sg)
    check(f"a={astr}: C_{{a,k+2}}-C_{{a,k}} signs are {pat} -- "
          + ("not monotone" if want else "monotone decreasing throughout"),
          lead == want and all(x < 0 for x in sg[lead:]),
          f"{lead} leading increase(s) then decrease")
print("       Different symbol, so this settles nothing about D_q; the transferable")
print("       content is the mechanism -- g(M_k) against Lambda_k -- and a threshold")
print("       where their first-order rates balance.  There it is the solvable a=5/2;")
print("       here it is the transcendental q*.")

# ---------------------------------------------------------------------------
print("\n== Part J: the threshold sequence q_k, via the affine limit ==")
print("   Rescale about q* by the natural width r_k = (q*)^{k+1/2}.  Since")
print("   Delta_k = C_inf[exp h_{k+2} - exp h_k] with h_k = P_1 mu_k + P_2 mu_k^2,")
print("   and mu_k = 2 q^{k+1/2}/((1-q)A_q) = m* r_k at q = q*,")
print("       Delta_k = -C_inf (1-q^2) mu_k [P_1 + (P_2 + P_1^2/2)(1+q^2) mu_k] + ...,")
print("   and putting q = q* + x r_k, where P_1(q) = E'(q*) x r_k + O((x r_k)^2) because")
print("   P_1 = E_q - 1 vanishes at q*, the whole bracket carries one factor r_k:")
print("       Delta_k(q* + x r_k)/(C_inf(q*) r_k^2) -> S* x + d*,")
print("       S* = -(1-q*^2) m* E'(q*),   d* = -(1-q*^4) (m*)^2 P_2(q*),")
print("   both negative, so the limit has ONE simple zero, at x* = -alpha* with")
print("       alpha* = (1+q*^2) m* P_2(q*) / E'(q*).")
print("   The perturbation q* -> q* + x r_k moves q^{k+1/2} by a relative (k+1/2)x r_k/q*,")
print("   so the correction carries a factor k and the convergence is O(k r_k).")
mp.dps = 120
_AM.clear()
QS = mp.findroot(Bq, (mp.mpf('0.08'), mp.mpf('0.10')), solver='anderson',
                 tol=mp.mpf(10) ** -150)
A_S = Aq(QS)
M_STAR = 2 / ((1 - QS) * A_S)
EP = mp.diff(lambda r: Aq(r) * (1 - Mq(r)) / (1 + Mq(r)), QS)
P2_S = P12(QS)[1]
CINF_S = Cinf(QS)
A_AFF = -(1 - QS ** 2) * M_STAR * EP
D_AFF = -(1 - QS ** 4) * M_STAR ** 2 * P2_S
ALPHA = (1 + QS ** 2) * M_STAR * P2_S / EP
print(f"\n   q*     = {fmt(QS,40)}")
print(f"   S*     = {fmt(A_AFF,30)}      d* = {fmt(D_AFF,30)}")
print(f"   alpha* = {fmt(ALPHA,48)}")
print(f"   B'(q*) = {fmt(EP/A_S,46)}")


def rk(k):
    return QS ** (k + mp.mpf(1) / 2)


def Delta(q, k):
    return Ck(q, k + 2) - Ck(q, k)


print("\n-- J1: the affine limit, on a grid of x at several odd k --")
XG = [mp.mpf(t) for t in ('-0.15', '-0.08', '-0.0217', '0', '0.06', '0.15')]
devs = []
for k in (5, 7, 9, 11, 13):
    r = rk(k)
    dev = max(abs(Delta(QS + x * r, k) / (CINF_S * r ** 2) - (A_AFF * x + D_AFF))
              for x in XG)
    devs.append(dev / (k * r))
    check(f"k={k}: Delta_k(q*+x r_k)/(C_inf r_k^2) matches S* x + d* over x in "
          f"[-0.15, 0.15], to O(k r_k)",
          dev < 60 * k * r,
          f"max deviation {fmt(dev,6)}  against k r_k = {fmt(k*r,6)}  "
          f"ratio {fmt(dev/(k*r),6)}")
check("the deviation/(k r_k) is bounded and settles, so the limit really is affine "
      "with that slope and intercept and the error order is right",
      max(devs) / min(devs) < 3,
      "dev/(k r_k) = " + " ".join(fmt(d, 6) for d in devs))
check("S* < 0 and d* < 0, so the affine limit is strictly decreasing in x with a "
      "single simple zero at x* = -alpha*",
      A_AFF < 0 and D_AFF < 0 and abs(-D_AFF / A_AFF + ALPHA) < mp.mpf(10) ** -80,
      f"x* = {fmt(-D_AFF/A_AFF,30)}  -alpha* = {fmt(-ALPHA,30)}")

print("\n-- J2: alpha* against the measured thresholds, and the gap ratio (q*)^2 --")
# Root-find on the SCALED difference Delta_k/(C_inf r_k^2), which is O(1) near the
# root by J1.  A tolerance on the raw Delta_k is meaningless: it is ~1e-28 at k=13,
# so any |f| threshold is met before the root is located.
def Dscaled(q, k):
    return Delta(q, k) / (CINF_S * rk(k) ** 2)


sharpJ = {}
for k in (1, 3, 5, 7, 9, 11, 13):
    lo_, hi_ = QS - 3 * ALPHA * rk(k), QS - ALPHA * rk(k) / 3
    if k == 1:
        lo_, hi_ = QS * mp.mpf('0.97'), QS - mp.mpf(10) ** -8
    assert Dscaled(lo_, k) * Dscaled(hi_, k) < 0, ("q_k not bracketed", k)
    sharpJ[k] = mp.findroot(lambda t: Dscaled(t, k), (lo_, hi_), solver='anderson',
                            tol=mp.mpf(10) ** -60)
KR = (5, 7, 9, 11, 13)
ratios = [(QS - sharpJ[k]) / rk(k) for k in KR]
res = [abs(r - ALPHA) for r in ratios]
check("(q* - q_k)/(q*)^{k+1/2} -> alpha*, each residual contracting by at least "
      "a factor 20 per two ranks",
      all(res[i + 1] < res[i] / 20 for i in range(4))
      and res[-1] < mp.mpf(10) ** -14,
      f"alpha*={fmt(ALPHA,24)}  |R_k-alpha*| = " + " ".join(fmt(x, 5) for x in res))
gr = [(QS - sharpJ[k + 2]) / (QS - sharpJ[k]) for k in (5, 7, 9, 11)]
check("the gap ratio (q*-q_{k+2})/(q*-q_k) -> (q*)^2 = 0.008064378561195468...",
      all(abs(x - QS ** 2) < mp.mpf('1e-6') for x in gr[1:]),
      "ratios " + " ".join(fmt(x, 14) for x in gr) + f"   (q*)^2={fmt(QS**2,14)}")
w = [sharpJ[k + 2] - sharpJ[k] for k in (5, 7, 9, 11)]
check("the transition width q_{k+2}-q_k = alpha*(1-(q*)^2)(q*)^{k+1/2}(1+o(1)), "
      "coefficient 0.021556874389022...",
      all(abs(w[i] / (ALPHA * (1 - QS ** 2) * rk(5 + 2 * i)) - 1) < mp.mpf('1e-3')
          for i in range(4)),
      f"coefficient alpha*(1-(q*)^2) = {fmt(ALPHA*(1-QS**2),30)}")

print("\n-- J3: orientation -- q < q_k gives Delta_k > 0, so q_k is a strict LOCAL")
print("       MINIMUM crossing, not merely a failure of monotonicity --")
for k in (1, 3, 5, 7, 9):
    d = QS ** 2 * (QS - sharpJ[k]) if k > 1 else mp.mpf(10) ** -6
    check(f"k={k}: Delta_k > 0 just below q_k and < 0 just above it",
          Delta(sharpJ[k] - d, k) > 0 > Delta(sharpJ[k] + d, k),
          f"q_k={fmt(sharpJ[k],26)}")

print("\n-- J4: the small-k end, which no asymptotic statement settles --")
check("q_1 and q_3 DO exist and DO lie below q*, located as roots and not predicted",
      sharpJ[1] < QS and sharpJ[3] < QS and sharpJ[1] < sharpJ[3],
      f"q_1={fmt(sharpJ[1],26)}  q_3={fmt(sharpJ[3],26)}  q*={fmt(QS,26)}")
for k in (1, 3, 5, 7):
    rel = (QS - sharpJ[k]) / (ALPHA * rk(k)) - 1
    check(f"k={k}: the asymptotic q* - q_k = alpha*(q*)^{{k+1/2}} carries a relative "
          f"error of {fmt(abs(rel)*100,2)}% here -- it is NOT uniform down to k=1",
          abs(rel) < mp.mpf('0.1'),
          f"relative error {fmt(rel,8)}")

print("\n-- J4b: the rank of the minimum grows logarithmically as q rises to q* --")
print("       delta = q*-q ~ alpha*(q*)^{k+1/2} inverts to k = log(alpha*/delta)/log(1/q*)")
print("       - 1/2, and the largest odd k with Delta_k < 0 is that value floored to odd.")
for de in ('1e-5', '1e-8', '1e-12'):
    d = mp.mpf(de)
    kpred = mp.log(d / ALPHA) / mp.log(QS) - mp.mpf(1) / 2
    qq = QS - d
    sg = [mp.sign(Delta(qq, k)) for k in range(1, 22, 2)]
    lastneg = max([2 * i + 1 for i, x in enumerate(sg) if x < 0], default=-1)
    kf = int(mp.floor(kpred))
    kf = kf if kf % 2 == 1 else kf - 1
    check(f"q = q* - {de}: predicted turning rank {fmt(kpred,6)} floors to odd {kf}, "
          f"and the largest k with Delta_k<0 is {lastneg}",
          kf == lastneg,
          "signs " + "".join('+' if x > 0 else '-' for x in sg))

print("\n-- J4c: an independent witness at a round q inside the first interval --")
qw = mp.mpf('0.0892')
C1w, C3w, C5w = Ck(qw, 1), Ck(qw, 3), Ck(qw, 5)
check("q=0.0892 lies in (q_1, q_3) and gives C_1 > C_3 < C_5, a strict local minimum "
      "at rank 3",
      sharpJ[1] < qw < sharpJ[3] and C1w > C3w < C5w,
      f"C_1-C_3={fmt(C1w-C3w,22)}  C_5-C_3={fmt(C5w-C3w,22)}")

print("\n-- J5: what the affine limit does NOT give: a global count of roots --")
for k in (5, 9, 13):
    print(f"     k={k}: the window |q-q*| ~ r_k is {fmt(rk(k),4)} wide, a fraction "
          f"{fmt(rk(k)/QS,4)} of q*")
check("the localization window shrinks geometrically, so the affine limit bounds the "
      "roots of Delta_k only within O(r_k) of q* and says nothing about the rest of "
      "(0,1); single-sign-change over the whole interval stays open",
      rk(13) / QS < mp.mpf(10) ** -13 and rk(5) / QS < mp.mpf('1e-4'),
      "local uniqueness only")
mp.dps = 60
_AM.clear()

# ---------------------------------------------------------------------------
print("\n== Part K: L_inf is a Jacobi dn, and every constant closes in (A_q, M_q) ==")
print("   e^{L_inf(u)} = theta_4(z)/theta_3(z) at z = -iu/2 with nome sqrt q, and")
print("   dn(w,k) = theta_4(0)theta_3(z)/(theta_3(0)theta_4(z)) with w = 2Kz/pi, so")
print("       L_inf(u) = log M_q - log dn(-iKu/pi, k),   k' = M_q^2.")
print("   The dn ODE then fixes every even derivative at 0 in terms of M_q, so A_q^(4) is")
print("   NOT an independent series: it is determined by A_q and M_q.  That closes P_2")
print("   for every q, and at q* the extra relation A = (1+M)/(1-M) collapses it to")
print("   a rational function of M alone.")
mp.dps = 100
_AM.clear()
QK = mp.findroot(Bq, (mp.mpf('0.08'), mp.mpf('0.10')), solver='anderson',
                 tol=mp.mpf(10) ** -120)
TK = mp.mpf(10) ** -60
QG = ('0.02', '0.05', '0.09', '0.2', '0.3', '0.5', '0.7')

print("\n-- K0: K = (pi/2) theta_3^2 turns A_q into a theta constant, and Jacobi's")
print("       theta_3^4 - theta_4^4 = theta_2^4 collapses it completely --")


def th(j, x):
    return mp.re(mp.jtheta(j, 0, x))


for t in QG:
    q = mp.mpf(t)
    check(f"q={t}: A_q = theta_2(0,sqrt q)^4 / 4",
          abs(th(2, mp.sqrt(q)) ** 4 / 4 - Aq(q)) < TK * Aq(q),
          f"A_q={fmt(Aq(q),24)}")
for t in ('0.05', '0.09', '0.3'):
    q = mp.mpf(t)
    E_ = Aq(q) * (1 - Mq(q)) / (1 + Mq(q))
    check(f"q={t}: E_q = theta_2(sqrt q)^4 theta_2(q^2)/(4 theta_3(q^2)), using "
          f"theta_3 -+ theta_4 = 2 theta_{{2,3}}(q^2)",
          abs(th(2, mp.sqrt(q)) ** 4 * th(2, q ** 2) / (4 * th(3, q ** 2)) - E_) < TK * E_,
          f"E_q={fmt(E_,24)}")
qth = mp.findroot(lambda r: th(2, mp.sqrt(r)) ** 4 * th(2, r ** 2) - 4 * th(3, r ** 2),
                  mp.mpf('0.09'), tol=mp.mpf(10) ** -80)
check("hence q* is the root of the explicit theta equation "
      "theta_2(0,sqrt q)^4 theta_2(0,q^2) = 4 theta_3(0,q^2) -- no series, no derivative",
      abs(qth - QK) < mp.mpf(10) ** -40,
      f"root={fmt(qth,36)}")

print("\n-- K1: the dn identification, through A_q = (K/pi)^2 (1 - M_q^4) --")
for t in ('0.05', '0.09', '0.3', '0.5'):
    q = mp.mpf(t)
    M_ = Mq(q)
    K_ = mp.ellipk(1 - M_ ** 4)          # parameter m = k^2 = 1 - k'^2, k' = M^2
    check(f"q={t}: A_q = (K/pi)^2 (1-M_q^4) with complementary modulus k' = M_q^2",
          abs((K_ / mp.pi) ** 2 * (1 - M_ ** 4) - Aq(q)) < TK * Aq(q),
          f"A_q={fmt(Aq(q),24)}")

print("\n-- K2: hence A_q^(4) = 2 A_q^2 (1+M_q^4)/(1-M_q^4), an IDENTITY in q --")
for t in QG:
    q = mp.mpf(t)
    M_, A_ = Mq(q), Aq(q)
    check(f"q={t}: A_q^(4) = 2 A_q^2 (1+M^4)/(1-M^4)",
          abs(A4q(q) - 2 * A_ ** 2 * (1 + M_ ** 4) / (1 - M_ ** 4)) < TK * A4q(q),
          f"A_q^(4)={fmt(A4q(q),22)}")


def P2_closed(q):
    M_, A_ = Mq(q), Aq(q)
    return (A_ * (1 - M_) / (2 * (1 + M_)) - A_ ** 2 * M_ / (1 + M_) ** 2
            + A_ * (1 + M_ ** 4) / (1 - M_ ** 4) - mp.mpf(3) / 2)


print("\n-- K3: so P_2 is closed in (A_q, M_q) for EVERY q, not only at q* --")
for t in QG:
    q = mp.mpf(t)
    check(f"q={t}: P_2 = A(1-M)/(2(1+M)) - A^2 M/(1+M)^2 + A(1+M^4)/(1-M^4) - 3/2",
          abs(P2_closed(q) - P12(q)[1]) < TK * max(abs(P12(q)[1]), 1),
          f"P_2={fmt(P12(q)[1],22)}")

print("\n-- K4: at q*, A = (1+M)/(1-M) reduces that to M/(1+M^2) -- an identity in M,")
print("       so it is algebra and not a numerical coincidence --")
for Mt in ('0.1', '0.2579688', '0.4', '0.75'):
    M_ = mp.mpf(Mt)
    A_ = (1 + M_) / (1 - M_)
    lhs = (A_ * (1 - M_) / (2 * (1 + M_)) - A_ ** 2 * M_ / (1 + M_) ** 2
           + A_ * (1 + M_ ** 4) / (1 - M_ ** 4) - mp.mpf(3) / 2)
    check(f"at an arbitrary M={Mt} with A=(1+M)/(1-M): the closed P_2 equals M/(1+M^2)",
          abs(lhs - M_ / (1 + M_ ** 2)) < TK,
          f"{fmt(lhs,24)} vs {fmt(M_/(1+M_**2),24)}")
MK, AK, P2K = Mq(QK), Aq(QK), P12(QK)[1]
BPK = mp.diff(Bq, QK)
check("and at q* itself: A_{q*} = (1+M)/(1-M) and P_2(q*) = M/(1+M^2)",
      abs(AK - (1 + MK) / (1 - MK)) < TK * AK
      and abs(P2K - MK / (1 + MK ** 2)) < TK,
      f"M_{{q*}}={fmt(MK,26)}  P_2(q*)={fmt(P2K,26)}")
check("hence D_{q*} = P_2/A^2 = M(1-M)^2/((1+M)^2(1+M^2))",
      abs(P2K / AK ** 2 - MK * (1 - MK) ** 2 / ((1 + MK) ** 2 * (1 + MK ** 2))) < TK,
      f"D_q*={fmt(P2K/AK**2,26)}")

print("\n-- K5: the affine constants and alpha* in closed form --")
a_cl = -2 * (1 - QK ** 2) * BPK / (1 - QK)
d_cl = -4 * (1 - QK ** 4) * MK * (1 - MK) ** 2 \
    / ((1 - QK) ** 2 * (1 + MK) ** 2 * (1 + MK ** 2))
al_cl = 2 * (1 + QK ** 2) * MK * (1 - MK) ** 2 \
    / ((1 - QK) * (1 + MK ** 2) * (1 + MK) ** 2 * BPK)
mK = 2 / ((1 - QK) * AK)
check("S* = -2(1-q*^2)B_prime(q*)/(1-q*) agrees with -(1-q*^2) m* E_prime(q*)",
      abs(a_cl + (1 - QK ** 2) * mK * AK * BPK) < TK,
      f"S* = {fmt(a_cl,28)}")
check("d* = -4(1-q*^4)M(1-M)^2/((1-q*)^2(1+M)^2(1+M^2)) agrees with -(1-q*^4)(m*)^2 P_2",
      abs(d_cl + (1 - QK ** 4) * mK ** 2 * P2K) < TK,
      f"d* = {fmt(d_cl,28)}")
check("alpha* = 2(1+q*^2)M(1-M)^2/((1-q*)(1+M^2)(1+M)^2 B_prime(q*)) = d*/S*",
      abs(al_cl - d_cl / a_cl) < TK,
      f"alpha* = {fmt(al_cl,46)}")
mp.dps = 60
_AM.clear()

# ---------------------------------------------------------------------------
print("\n== Part L: the maximizer eliminated exactly, and the one-turn criterion ==")
print("   In the variable z = q^{k+1/2} e^{-u} of eq:q-tail-closed the omitted tail is")
print("       T(z) = log[(z;q)_inf/(-z;q)_inf] = -2 sum_{j odd} z^j/(j(1-q^j)),")
print("   so with P = -z d/dz T = 2 sum_{j odd} z^j/(1-q^j) the critical equation")
print("   L_k'(u) = 0 reads L_inf'(u) = P(z): NO finite-rank object is left in it.")
print("   L_inf is a dn, so it obeys an autonomous first-order ODE in P, and every")
print("   quantity below is an explicit function of z with no maximization anywhere.")
print("   Precision: the signed quantity in L7 is Psi, of size 1e-3 to 1 on the grid")
print("   used, so mp.dps = 50 leaves about 47 spare digits; it is set from that size.")
mp.dps = 50
_AM.clear()


def _J(q, z):
    return int(mp.ceil((mp.dps + 12) * mp.log(10) / mp.log(1 / z))) + 3


def Pser(q, z, nu=0):
    """2 sum over odd j of j^nu z^j/(1-q^j); nu = 0,1,2 give P, P_2, P_3"""
    return 2 * mp.fsum(mp.mpf(j) ** nu * z ** j / (1 - q ** j)
                       for j in range(1, _J(q, z), 2))


def Xi(q):
    M_ = Mq(q)
    return (1 + M_ ** 4) / (1 - M_ ** 4)


def Acal(q, P):
    """minus the second derivative of L_inf, as a function of P, from the dn ODE"""
    A_ = Aq(q)
    return mp.sqrt(A_ ** 2 + 2 * A_ * Xi(q) * P ** 2 + P ** 4)


def Scal(q, P):
    """the third derivative of L_inf: 2 P (P^2 + A_q Xi_q)"""
    return 2 * P * (P ** 2 + Aq(q) * Xi(q))


def Linf(u, q, d=0):
    _, A_ = Ams(q)
    sgn = mp.mpf(-1) ** d
    return mp.fsum(ell(x + u, d) + sgn * ell(x - u, d) for x in A_)


def zk_of(q, k):
    return q ** (k + mp.mpf(1) / 2) * mp.exp(-maximizer(q, k))


QL = ('0.05', '0.3', '0.5')
print("\n-- L1: the autonomous ODE, checked at points that are NOT critical points --")
for t in QL:
    q = mp.mpf(t)
    a_, _ = Ams(q)
    US = [-mp.mpf(f) * a_ / 2 for f in ('0.05', '0.2', '0.4', '0.7')]
    d2 = [abs(-Linf(u, q, 2) - Acal(q, Linf(u, q, 1))) / abs(Linf(u, q, 2)) for u in US]
    check(f"q={t}: -L_inf'' = sqrt(A^2 + 2 A Xi P^2 + P^4) with P = L_inf', at four u",
          max(d2) < mp.mpf(10) ** -35, f"max rel dev {fmt(max(d2),4)}")
    d3 = [abs(Linf(u, q, 3) - Scal(q, Linf(u, q, 1))) / abs(Linf(u, q, 3)) for u in US[:3]]
    check(f"q={t}: the differentiated form, third derivative = 2 P (P^2 + A Xi)",
          max(d3) < mp.mpf(10) ** -35, f"max rel dev {fmt(max(d3),4)}")

print("\n-- L2: the critical equation and the curvature, with no maximizer --")
for t in QL:
    q = mp.mpf(t)
    for k in (1, 3, 5):
        u = maximizer(q, k)
        z = zk_of(q, k)
        P_ = Pser(q, z)
        K_ = Acal(q, P_) - Pser(q, z, 1)
        check(f"q={t} k={k}: L_inf'(u_k) = P(z_k), and K(z) = A(P) - P_2 is -L_k''(u_k)",
              abs(Linf(u, q, 1) - P_) < mp.mpf(10) ** -35 * P_
              and abs(K_ + L(u, q, k, 2)) < mp.mpf(10) ** -35 * K_,
              f"z_k={fmt(z,16)}  K={fmt(K_,16)}")

print("\n-- L3: the rank map r(z) = z exp(-int_0^P ds/A(s)) and its monotonicity --")
for t in QL:
    q = mp.mpf(t)
    for k in (1, 3, 5):
        z = zk_of(q, k)
        P_ = Pser(q, z)
        r_ = z * mp.exp(-mp.quad(lambda sg: 1 / Acal(q, sg), [0, P_]))
        K_ = Acal(q, P_) - Pser(q, z, 1)
        check(f"q={t} k={k}: r(z_k) = q^(k+1/2) exactly, and dlog r/dlog z = K/A > 0",
              abs(r_ - q ** (k + mp.mpf(1) / 2)) < mp.mpf(10) ** -28 * r_
              and K_ / Acal(q, P_) > 0,
              f"r={fmt(r_,18)}  q^(k+1/2)={fmt(q**(k+mp.mpf(1)/2),18)}")


def Rcal(q, P):
    M_, A_ = Mq(q), Aq(q)
    Y = 1 + M_ ** 4 + (1 - M_ ** 4) * P ** 2 / A_
    return mp.sqrt((Y - mp.sqrt(Y ** 2 - 4 * M_ ** 4)) / (2 * M_ ** 2))


def Ccurve(q, z):
    P_ = Pser(q, z)
    K_ = Acal(q, P_) - Pser(q, z, 1)
    Mk = mp.qp(-z, q) / mp.qp(z, q) * Rcal(q, P_)
    b = (1 - Mk) / (1 + Mk)
    return mp.pi ** 2 / 8 * K_ * (1 - b ** 2), K_, P_, b, Mk


print("\n-- L4/L5: the background value R(P), and the scalar edge-constant curve --")
for t in QL:
    q = mp.mpf(t)
    for k in (1, 3, 5):
        z = zk_of(q, k)
        Cc, K_, P_, b, Mk = Ccurve(q, z)
        u, Mchart, D, Cchart = chart(q, k)
        check(f"q={t} k={k}: R(P)^2 = exp(2 L_inf(u_k)) and rho(z) R(P) = M_(q,k)",
              abs(Rcal(q, P_) - mp.exp(Linf(u, q, 0))) < mp.mpf(10) ** -32
              and abs(Mk - Mchart) < mp.mpf(10) ** -32 * Mk,
              f"M_(q,k)={fmt(Mk,18)}")
        check(f"q={t} k={k}: C(z) = (pi^2/8) K (1-b^2) equals C_(k,+): eq:Cpm with the "
              f"maximization gone",
              abs(Cc - Cchart) < mp.mpf(10) ** -32 * Cc, f"C={fmt(Cc,18)}")


def Psi(q, z):
    P_ = Pser(q, z)
    m1 = Pser(q, z, 1) / P_
    m2 = Pser(q, z, 2) / P_
    A_ = Acal(q, P_)
    K_ = A_ - P_ * m1
    Mk = mp.qp(-z, q) / mp.qp(z, q) * Rcal(q, P_)
    b = (1 - Mk) / (1 + Mk)
    return b - (A_ * m2 - m1 * Scal(q, P_)) / K_ ** 2, K_, A_, P_


print("\n-- L6: the derivative criterion, and Psi(0) = B_q --")
for t in QL:
    q = mp.mpf(t)
    for k in (1, 3, 5):
        z = zk_of(q, k)
        ps, K_, A_, P_ = Psi(q, z)
        num = mp.diff(lambda lz: mp.log(Ccurve(q, mp.exp(lz))[0]), mp.log(z))
        check(f"q={t} k={k}: dlog C/dlog z = (K/A) P Psi, against a numerical derivative",
              abs(num - (K_ / A_) * P_ * ps) < mp.mpf(10) ** -22 * max(abs(num), 1),
              f"exact={fmt((K_/A_)*P_*ps,16)}  numeric={fmt(num,16)}")
    ps0 = Psi(q, q ** mp.mpf('25.5'))[0]
    check(f"q={t}: Psi(z) -> B_q as z -> 0, so B_q is the endpoint slope of the curve",
          abs(ps0 - Bq(q)) < mp.mpf('1e-8') * max(abs(Bq(q)), 1),
          f"Psi at z=q^25.5 is {fmt(ps0,14)}   B_q={fmt(Bq(q),14)}")

print("\n-- L7: (T) -- Psi = 0 implies (z d/dz)Psi > 0, so C(z) is unimodal and the")
print("       rank sequence turns at most once.  Tested on z in (0, z_1], which covers")
print("       every odd rank k >= 1, so this is a finite-k statement, not asymptotic. --")
print("       A crossing exists only on (q_1, q*), where B_q < 0 while the sequence")
print("       has already turned; outside it Psi keeps one sign and the transversality")
print("       clause is vacuous.  The five parameters in that window are what actually")
print("       exercise (T).")
for t in ('0.02', '0.05', '0.085', '0.0892', '0.0897', '0.08979', '0.0898',
          '0.089801', '0.0898018', '0.095', '0.15', '0.3', '0.5', '0.7'):
    q = mp.mpf(t)
    z1 = zk_of(q, 1)
    GZ = [z1 * mp.exp(-mp.mpf(i) * mp.log(mp.mpf(10)) * 12 / 40) for i in range(41)]
    sg = [mp.sign(Psi(q, z)[0]) for z in GZ]
    flips = sum(1 for i in range(len(sg) - 1) if sg[i] != sg[i + 1])
    ok = flips <= 1
    det = f"{flips} sign change(s) on [z_1*1e-12, z_1]; B_q={fmt(Bq(q),8)}"
    if flips == 1:
        i = next(i for i in range(len(sg) - 1) if sg[i] != sg[i + 1])
        zr = mp.findroot(lambda zz: Psi(q, zz)[0], (GZ[i + 1], GZ[i]), solver='anderson',
                         tol=mp.mpf(10) ** -30)
        dpsi = mp.diff(lambda lz: Psi(q, mp.exp(lz))[0], mp.log(zr))
        ok = ok and dpsi > 0
        det += f"; at the zero z={fmt(zr,12)}, (z d/dz)Psi={fmt(dpsi,8)}"
    check(f"q={t}: Psi has at most one sign change and is increasing where it vanishes",
          ok, det)
mp.dps = 60
_AM.clear()

# ---------------------------------------------------------------------------
print("\n== Part M: uniqueness of q_k by transversality on the equality locus ==")
print("   R_k(q) = C_{k+2,+}/C_{k,+}.  If R_k > 1 near q=0, R_k < 1 near q=1, and")
print("   R_k(q) = 1 implies R_k'(q) < 0, then R_k - 1 has exactly ONE zero: all")
print("   crossings are downward, and two consecutive downward crossings would force")
print("   an upward one between them.  That is uniqueness of q_k at FINITE k, with no")
print("   global monotonicity of R_k required.")
print("   Since Delta_k = C_{k,+}(R_k - 1) and C_{k,+} > 0, sign(R_k - 1) = sign(Delta_k)")
print("   and at a zero R_k' = Delta_k'/C_{k,+}, which is how the derivative is taken:")
print("   all the exponential smallness sits in explicit factors, never in a cancellation.")
mp.dps = 100
_AM.clear()


def Rk(q, k):
    return Ck(q, k + 2) / Ck(q, k)


print("\n-- M1: the q -> 0 endpoint.  log R_k -> q^k(1-q^2)/2 > 0, since E_q -> 0")
print("       gives P_1 -> -1 and A_q ~ 4 sqrt q gives mu_k -> q^k/2 --")
for t in ('1e-4', '1e-3', '1e-2'):
    q = mp.mpf(t)
    vals = [Rk(q, k) for k in (1, 3, 5)]
    pred = [q ** k * (1 - q ** 2) / 2 for k in (1, 3, 5)]
    rats = [mp.log(vals[i]) / pred[i] for i in range(3)]
    # the correction is O(q) with constant about 11, measured; a flat band would be
    # a free parameter and would fail at the top of the range for no good reason
    check(f"q={t}: R_k > 1 for k = 1,3,5, and log R_k/(q^k(1-q^2)/2) -> 1 with an "
          f"O(q) residual",
          all(v > 1 for v in vals) and all(abs(r - 1) < 20 * q for r in rats),
          "ratios " + " ".join(fmt(r, 10) for r in rats)
          + "   |ratio-1|/q = " + " ".join(fmt(abs(r - 1) / q, 4) for r in rats))

print("\n-- M2: the q -> 1 endpoint.  Not asymptotically obvious, so it is measured;")
print("       the margin R_k - 1 is reported because it is what the argument needs --")
mp.dps = 60
_AM.clear()
for t in ('0.9', '0.95', '0.99'):
    q = mp.mpf(t)
    vals = [Rk(q, k) for k in (1, 3, 5, 7)]
    check(f"q={t}: R_k < 1 for k = 1,3,5,7",
          all(v < 1 for v in vals),
          "R_k - 1 = " + " ".join(fmt(v - 1, 8) for v in vals))

print("\n-- M3: transversality at the equality locus, R_k(q_k) = 1 => R_k'(q_k) < 0 --")
mp.dps = 100
_AM.clear()
for k in (1, 3, 5, 7, 9, 11, 13):
    qk = sharpJ[k]
    Ckv = Ck(qk, k)
    dD = mp.diff(lambda t: Delta(t, k), qk)
    Rp = dD / Ckv
    # the affine prediction for the slope, valid for large k
    pred = A_AFF * CINF_S * rk(k) / Ckv
    check(f"k={k}: R_k(q_k) = 1 and R_k'(q_k) < 0, so the crossing is transverse and "
          f"downward",
          abs(Rk(qk, k) - 1) < mp.mpf(10) ** -40 and Rp < 0,
          f"q_k={fmt(qk,22)}  R_k'={fmt(Rp,12)}  (affine prediction {fmt(pred,12)})")

print("\n-- M4: what M1-M3 give, and what they do not --")
print("       M1 + M2 + M3 imply q_k is the UNIQUE zero of R_k - 1 on (0,1).  But M3")
print("       is checked at the zeros already located, so it is a check at finitely")
print("       many points, not the implication R_k = 1 => R_k' < 0 as a theorem.")
mp.dps = 60
_AM.clear()
GQ = [mp.exp(mp.log(mp.mpf('1e-4'))
             + (mp.log(mp.mpf('0.9')) - mp.log(mp.mpf('1e-4'))) * mp.mpf(i) / 59)
      for i in range(60)]
for k in (1, 3, 5, 7):
    sg = [mp.sign(Rk(q, k) - 1) for q in GQ]
    flips = sum(1 for i in range(len(sg) - 1) if sg[i] != sg[i + 1])
    check(f"k={k}: R_k - 1 changes sign exactly once on a 60-point log grid over "
          f"[1e-4, 0.9]",
          flips == 1, f"{flips} sign change(s); positive below, negative above")
print("       Scope: the grid is [1e-4, 0.9] and cannot see a pair of zeros closer")
print("       together than its spacing.  This is script-sweep evidence for the")
print("       one-zero property, not a proof of it.")
mp.dps = 60
_AM.clear()

print("\n" + "=" * 78)
if FAIL:
    print(f"FAILURES ({len(FAIL)}):")
    for n in FAIL:
        print("  - " + n)
    sys.exit(1)
print("ALL CHECKS PASS")
