#!/usr/bin/env python3
r"""Section 7 -- Global root selection and the sinc hierarchy (\label{sec:sinc-hierarchy}).

Symbolic identities use SymPy; the edge/sinc asymptotics use mpmath at arbitrary
precision (mp.mp.dps >= 50; higher working precision inside the determinant
routines, since the k x k staircase minor is graded and loses ~0.95 n digits of
relative precision to cancellation).

Model conventions (as in the paper):
  F_p = 1/(1-p+p f) = sum_n B_n(p) t^n,   D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1}^k,
  P_{n,k} = D_{n,k}/p^k,   k = 2r-1.
Both test symbols are 0F1 models phi_a(t)=0F1(;a;-t), so one ODE recursion gives
exact critical-point derivatives:
  a = 1/2 : f(t) = cos(2 sqrt(t))  (neutral cosine;  d_j = 4^j/(2j)!),
  a = 1   : f(t) = J_0(2 sqrt(t))  (Bessel a=1;      d_j = 1/(j!)^2).
For a=1/2, rank r: tau_r = ((2r-1)pi/2)^2, m_r = -1, p_r = 1/2; the inner poles at
p_r are the double roots tau_1,...,tau_{r-1} (each of multiplicity 2), so k=1 has
no inner poles and k=3 has the double inner pole zeta = tau_1 = (pi/2)^2.

Claims verified (Section 7, the two Section 6 confluence facts it consumes, and
Theorem 1(iv), thm:main-hierarchy):

  Lemma 21 (lem:packet-regularization) -- the two displayed equations of the general
  confluence lemma that Section 7 consumes; its remaining parts (eq:packet-weierstrass,
  eq:packet-power-sums, eq:packet-residue-derivative, (i), (iii)) are covered in
  verify_exterior_cluster.py
    - eq:packet-discriminant (6.2, Lemma 21) -- used by Lemma 25 (lem:confluent-inner):
      residue-Vandermonde limit (xi_+ - xi_-)^2/(f'(xi_+)f'(xi_-)) -> -4/f''(sigma)^2;
    - eq:packet-omit-one (6.3, Lemma 21) -- used by the proof of Lemma 25
      (lem:edge-packet): the omit-one confluent divided-difference identity.

  Lemma 25 (lem:confluent-inner), eq:confluent-cross-C1
    - symmetric functions e1,e2 of a colliding inner pair change O(|p-p_r|)
      while the individual roots split O(|p-p_r|^{1/2});
    - d_t^j (W_E(t,p) - W_E(t,p_r)) = O(|p-p_r|), j=0,1;
    - Pi_E and W_E extend holomorphically through the confluence (the residue-Vandermonde
      limit this rests on is eq:packet-discriminant (6.2, Lemma 21), above).

  Lemma 26 (lem:edge-packet), eq:edge-packet-decomp / eq:edge-CE / eq:edge-packet-error
    - boundary factor prod_{xi in E}(t-xi)^2 = t^{2(k-1)} Pi_E^2 W_E(t,p);
    - C_E(p) = eps_k p^{-(k-1)} Pi_E^{2-k} Delta(E)^2 / prod f'(xi),
      eps_k = (-1)^{k(k+1)/2+1};
    - two-channel sign: the display minus reproduces +C_E Pi_E^{-n} Q_n;
    - regularization of a colliding inner pair via the omit-one confluent divided
      difference, eq:packet-omit-one (6.3, Lemma 21), above;
    - subdominant packets are geometrically small (root-product-modulus separation, q<1).

  Theorem 27 (thm:hierarchy)
    - eq:staircase-beta: symbolic collapse
      beta_H = (2-k) + tau f'''/(3 f'') - tau W_r'/W_r = beta_{r,k},
      and the numeric value (three independent routes) for cosine k=1,3 and Bessel k=1;
    - eq:staircase-beta realness ("{zeta_l} invariant under conjugation, so beta in R"):
      both 0F1 models have REAL confluent inner poles, so the claim is vacuous there;
      a shallow-first-lobe class member with a genuine complex conjugate inner pair
      supplies the regime where it has content.  Its beta is real, three manifestly
      invariant reformulations agree with the printed one, and both terms are separately
      invariant under t -> ct;
    - eq:staircase-sinc: D_{n,k}(p_r-lambda/n^2)/D_{n,k}(p_r) -> sinc(pi sqrt(lambda/C_r))
      on real and complex lambda grids (k=1 cosine, k=1 Bessel, k=3 cosine), O(1/n) rate;
    - eq:staircase-shifted-edge: p_r - rho^{(k)}_{n,j} = j^2 C_r/(n+beta_{r,k})^2 + O_j(n^{-4}),
      fitted for j=1,2,3, with the beta shift shown to be load-bearing (n+beta gives
      O(n^{-2}), dropping beta degrades to O(n^{-1})), plus the j^2 spacing law;
    - critical-value growth (proof display at w=0):
      D_{n,k}(p_r) = C_{r,k}(Pi_E(p_r) tau_r)^{-n}(n + beta_{r,k} + O(q^n)), C_{r,k} in R\{0}
      -- the absolute growth of the critical minor (the sinc ratio cancels this prefactor):
      exponential base Pi_E tau_r, real nonzero slope C_{r,k}, and intercept beta_{r,k}
      (cosine k=1,3 and Bessel k=1).

  Corollary 28 (cor:staircase-critical-positive), eq:staircase-critical-positive
    - D_{n,k}(p_r) > 0 for n >= k;
    - rho^{(k)}_{n,1} < p_r for n >= k+1  (cosine and Bessel, k=1,3).

Run:  python3 verify_sinc_hierarchy.py
"""
from __future__ import annotations

from itertools import combinations

import sympy as sp
import mpmath as mp

mp.mp.dps = 50


# ===========================================================================
# SYMBOLIC CHECKS (SymPy)
# ===========================================================================

def check_boundary_factor_identity():
    # Lemma 26 (lem:edge-packet), eq:edge-CE: the boundary factor identity
    #   prod_{xi in E} (t-xi)^2 = t^{2(k-1)} Pi_E^2 W_E(t,p),
    #   W_E = prod (t^{-1} - xi^{-1})^2,  Pi_E = prod xi.
    t = sp.symbols("t")
    for names in (["a", "b"], ["a", "b", "c", "d"]):           # k-1 = 2 and k-1 = 4
        xis = list(sp.symbols(names))
        km1 = len(xis)
        Pi_E = sp.prod(xis)
        W_E = sp.prod([(1 / t - 1 / xi) ** 2 for xi in xis])
        lhs = sp.prod([(t - xi) ** 2 for xi in xis])
        rhs = t ** (2 * km1) * Pi_E ** 2 * W_E
        assert sp.simplify(lhs - rhs) == 0, ("boundary factor", names)
    print("PASS: Lemma 26 eq:edge-CE boundary factor  prod(t-xi)^2 = t^{2(k-1)} Pi_E^2 W_E "
          "(k-1 = 2,4)")


def check_eps_k_table():
    # Lemma 26 (lem:edge-packet), eq:edge-CE: eps_k = (-1)^{k(k+1)/2+1} depends only on k.
    expected = {1: 1, 3: -1, 5: 1, 7: -1}
    for k, e in expected.items():
        assert (-1) ** (k * (k + 1) // 2 + 1) == e, (k, e)
    print("PASS: Lemma 26 eq:edge-CE sign  eps_k = (-1)^{k(k+1)/2+1} = "
          + ", ".join(f"{k}:{v:+d}" for k, v in expected.items()))


def check_CE_residue_decomposition():
    # Lemma 26 (lem:edge-packet), eq:edge-CE and eq:exterior-amplitude (thm:exterior-cluster).
    # Split the k selected roots into k-1 inner poles E={xi_i} and one boundary root t.
    # Verify the full-cluster amplitude A_k R_k^{-n} factors as
    #   -C_E Pi_E^{-n} t^{-N} W_E(t) / (p f'(t)),   N = n-k+2,
    # with C_E = eps_k p^{-(k-1)} Pi_E^{2-k} Delta(E)^2 / prod f'(xi_i).
    # (Reference: old-messy/verify_proof_closures.py check_CE_residue_decomposition.)
    k = 3
    p, t, n = sp.symbols("p t n")
    x1, x2 = sp.symbols("xi1 xi2")           # inner poles
    g1, g2, gt = sp.symbols("g1 g2 g_t")     # f'(xi1), f'(xi2), f'(t) (independent)
    roots = [x1, x2, t]
    fprime = {x1: g1, x2: g2, t: gt}
    # eq:exterior-amplitude: A_k = (-1)^{k(k+1)/2} p^{-k} prod_{a<b}(t_b-t_a)^2 / prod_a f'(t_a) t_a^k
    vander2 = sp.prod([(roots[b] - roots[a]) ** 2 for a in range(k) for b in range(a + 1, k)])
    denom = sp.prod([fprime[r] * r ** k for r in roots])
    A_k = (-1) ** (k * (k + 1) // 2) * p ** (-k) * vander2 / denom
    R_k = sp.prod(roots)
    channel = A_k * R_k ** (-n)              # single boundary-root channel A_k R_k^{-n}
    Pi_E = x1 * x2
    Delta_E2 = (x2 - x1) ** 2
    prod_fp_E = g1 * g2
    W_E = ((1 / t - 1 / x1) ** 2) * ((1 / t - 1 / x2) ** 2)
    N = n - k + 2
    C_E_mag = p ** (-(k - 1)) * Pi_E ** (2 - k) * Delta_E2 / prod_fp_E
    proposed = C_E_mag * Pi_E ** (-n) * t ** (-N) * W_E / (p * gt)
    ratio = sp.powsimp(sp.simplify(channel / proposed), force=True)
    assert ratio == (-1) ** (k * (k + 1) // 2), f"C_E ratio not the expected sign: {ratio}"
    subs = {x1: sp.Rational(3, 2), x2: sp.Rational(7, 2), t: sp.Rational(5, 2),
            g1: sp.Rational(2), g2: sp.Rational(-3), gt: sp.Rational(5),
            p: sp.Rational(4, 5), n: 11}
    assert sp.simplify((channel / proposed).subs(subs) - (-1) ** (k * (k + 1) // 2)) == 0
    # display carries an explicit minus: channel = -C_E Pi_E^{-n}(...), C_E = eps_k*(magnitude),
    # so -eps_k = (-1)^{k(k+1)/2} forces eps_k = (-1)^{k(k+1)/2+1}.
    eps_k = (-1) ** (k * (k + 1) // 2 + 1)
    assert -eps_k == (-1) ** (k * (k + 1) // 2)
    print(f"PASS: Lemma 26 eq:edge-CE  C_E residue decomposition (k=3), eps_k = {eps_k}")


def check_edge_packet_two_channel_sign():
    # Lemma 26 (lem:edge-packet) / eq:edge-packet with lem:weighted-divdiff.
    # Q_n(w) = -1/(2 kappa p) (Phi_n(w)-Phi_n(-w))/w  (MINUS) makes Q_n(0) > 0.
    # The two boundary channels at t=T(w),T(-w) must sum to +C_E Pi_E^{-n} Q_n(w).
    # Local Morse model f(t)=m+kappa(t-tau)^2: T_+(w)=tau+w, T_-(w)=tau-w, T'=1,
    # f'(T_+)=2 kappa w, f'(T_-)=-2 kappa w.  Only the explicit minus (S=-1) reproduces +Q_n.
    # (Reference: old-messy/verify_proof_closures.py check_edge_packet_two_channel_sign.)
    w = sp.symbols("w")
    WE = lambda x: (x - sp.Rational(1, 2)) * (x + sp.Rational(4, 3))

    def channel_sum_minus_Qn(S, tau, kappa, p, N):
        Phi = lambda a: (tau + a) ** (-N) * WE(tau + a)              # T(a)=tau+a, T'(a)=1
        Qn = -1 / (2 * kappa * p) * (Phi(w) - Phi(-w)) / w            # MINUS
        chp = S * (tau + w) ** (-N) * WE(tau + w) / (p * (2 * kappa * w))
        chm = S * (tau - w) ** (-N) * WE(tau - w) / (p * (-2 * kappa * w))
        return sp.simplify(chp + chm - Qn)

    for tau, kappa, p, N in [(sp.Rational(2), sp.Rational(3, 2), sp.Rational(4, 5), 6),
                             (sp.Rational(5, 2), sp.Rational(7, 4), sp.Rational(1, 3), 9)]:
        assert channel_sum_minus_Qn(-1, tau, kappa, p, N) == 0, "display minus must give +Q_n"
        assert channel_sum_minus_Qn(+1, tau, kappa, p, N) != 0, "no-minus must NOT give +Q_n"
    print("PASS: Lemma 26 eq:edge-packet two-channel sign (explicit minus reproduces +C_E Pi_E^{-n} Q_n)")


def check_omit_one_divided_difference():
    # eq:packet-omit-one (6.3, Lemma 21) -- used by the proof of Lemma 26 (lem:edge-packet):
    # confluent regularization of a colliding inner pair.
    # With f(t)-c = u(t)(t-xi_+)(t-xi_-), the omit-one weighted sum
    #   H(xi_+)/f'(xi_+) + H(xi_-)/f'(xi_-) = [H(xi_+)/u(xi_+) - H(xi_-)/u(xi_-)]/(xi_+ - xi_-),
    # a divided difference with confluent value d_t(H/u)(sigma).
    # (Reference: old-messy/verify_proof_closures.py check_C2_divided_difference.)
    t, c = sp.symbols("t c")
    xp, xm = sp.symbols("xi_+ xi_-")
    u = sp.Function("u")
    H = sp.Function("H")
    f = u(t) * (t - xp) * (t - xm) + c
    fp = sp.diff(f, t)
    assert sp.simplify(fp.subs(t, xp) - u(xp) * (xp - xm)) == 0
    assert sp.simplify(fp.subs(t, xm) - u(xm) * (xm - xp)) == 0
    lhs = H(xp) / fp.subs(t, xp) + H(xm) / fp.subs(t, xm)
    rhs = (H(xp) / u(xp) - H(xm) / u(xm)) / (xp - xm)
    assert sp.simplify(lhs - rhs) == 0
    print("PASS: eq:packet-omit-one (6.3, Lemma 21) -- used by the proof of Lemma 25 "
          "(lem:edge-packet): omit-one confluent divided-difference identity")


def check_inner_packet_disk_radius():
    # Lemma 26 (lem:edge-packet), the condition under which the incomplete-packet bound
    # is q_0^n with q_0 < 1.
    #
    # prop:packet-sum(ii) bounds a retained packet branch by beta_j = min|b_j| over the
    # CLOSED disk, not by the modulus of the retained root.  Normalizing an incomplete
    # packet by Pi_E leaves e_{2,sigma}(p)^n t^{-n-k}, so the rate carried is
    #
    #     e_2(sigma) / ( tauhat_r * min_{|t-sigma| <= delta} |t| ),
    #
    # which exceeds the naive |sigma|/tauhat_r by the factor sigma/(sigma-delta) >= 1.
    # It is below one only once the disk radius delta is small against the modulus gap,
    # which is why the proof now shrinks the disks after the gaps are fixed.
    #
    # Neutral model f(t) = cos(2 sqrt t): m_r = -1 and p_r = 1/2 at every rank, the
    # critical points are tau_s = ((2s-1)pi/2)^2, and at p_r the inner poles are the
    # double roots tau_1,...,tau_{r-1}.  For c = 1 - 1/p < -1 the pair at tau_s splits
    # into a conjugate pair 2 sqrt t = (2s-1)pi -/+ i*arccosh(-c), so e_2 = |t|^2 exactly.
    for r in (2, 3):
        tauhat = ((2 * r - 1) * mp.pi / 2) ** 2
        for s in range(1, r):
            sigma = ((2 * s - 1) * mp.pi / 2) ** 2
            gap = sigma / tauhat                      # the naive rate, = q_in for this packet
            assert gap < 1, ("inner pole not inside the boundary", r, s, gap)

            # e_2(p) -> sigma^2 as p -> p_r, computed from the exact split pair.
            rel = []
            for kk in (2, 4, 6):
                c = -1 - mp.mpf(10) ** -kk
                A = mp.acosh(-c)
                t = (((2 * s - 1) * mp.pi - 1j * A) / 2) ** 2
                rel.append(abs(abs(t) ** 2 - sigma ** 2) / sigma ** 2)
            assert all(rel[i] > rel[i + 1] for i in range(len(rel) - 1)), ("e_2 -> sigma^2", rel)
            assert rel[-1] < mp.mpf(10) ** -6, ("e_2 -> sigma^2", r, s, rel[-1])
            e2_crit = sigma ** 2                      # e_{2,sigma}(p_r)

            # The ratio tends to the naive rate as the radius shrinks ...
            ratios = [e2_crit / ((sigma - d) * tauhat)
                      for d in (sigma / 10, sigma / 100, sigma / 1000)]
            assert all(ratios[i] > ratios[i + 1] for i in range(len(ratios) - 1)), ratios
            assert abs(ratios[-1] - gap) < mp.mpf("0.01") * gap, (ratios[-1], gap)
            assert ratios[-1] < 1, ratios[-1]

            # ... and the condition is NOT vacuous: it fails once the disk is too big.
            d_crit = sigma * (1 - gap)                # ratio = 1 exactly here
            assert e2_crit / ((sigma - d_crit * mp.mpf("1.01")) * tauhat) > 1, \
                ("condition should fail for an oversized disk", r, s)
            assert e2_crit / ((sigma - d_crit * mp.mpf("0.99")) * tauhat) < 1, \
                ("condition should hold just inside", r, s)
    print("PASS: Lemma 26 (lem:edge-packet): the incomplete-packet rate is below one "
          "exactly when the packet disks are shrunk against the modulus gap")


def check_betaH_collapses_to_paper():
    # Theorem 27 (thm:hierarchy), eq:staircase-beta.  Symbolic collapse
    #   beta_H = alpha - tau W_r'/W_r + tau f'''/(3 f''),  alpha = 2-k,
    #   with -tau W_r'/W_r = 2(k-1) + 2 tau sum 1/(zeta_l - tau),
    # to beta_{r,k} = k + tau f'''/(3 f'') + 2 tau sum 1/(zeta_l - tau).
    # (Reference: old-messy/verify_proof_closures.py check_betaH_collapses_to_paper.)
    t, tau = sp.symbols("t tau")
    zs = sp.symbols("z1 z2 z3")               # k-1 = 3 inner poles (k=7, r=4)
    Wr = sp.prod([(1 / t - 1 / z) ** 2 for z in zs])
    dlogWr = sp.diff(sp.log(Wr), t)
    val = sp.simplify((-tau * dlogWr).subs(t, tau))
    kk = len(zs)                              # = k-1
    claimed = 2 * kk + 2 * tau * sum(1 / (z - tau) for z in zs)
    assert sp.simplify(val - claimed) == 0
    P = sp.symbols("P")                       # = tau f'''(tau)/(3 f''(tau)) = -tau T''(0)
    alpha = 2 - (kk + 1)                      # 2 - k
    beta_H = alpha + P + val
    beta_paper = (kk + 1) + P + 2 * tau * sum(1 / (z - tau) for z in zs)
    assert sp.simplify(beta_H - beta_paper) == 0
    print("PASS: Theorem 27 eq:staircase-beta symbolic collapse  beta_H = beta_{r,k} (k-1=3)")


# ===========================================================================
# NUMERIC MACHINERY (mpmath, arbitrary precision)
# ===========================================================================

def d_coeffs(a, N):
    """d_j = [t^j] phi_a(-t) = 1/(j! (a)_j) for phi_a = 0F1(;a;-t)."""
    a = mp.mpf(a)
    return [mp.mpf(1)] + [1 / (mp.factorial(j) * mp.rf(a, j)) for j in range(1, N + 1)]


def Bvals(p, nmax, d):
    """B_0,...,B_nmax with B_n = p sum_{k>=1} (-1)^{k+1} d_k B_{n-k}, B_0 = 1."""
    B = [mp.mpf(1) if not isinstance(p, mp.mpc) else mp.mpc(1)]
    for m in range(1, nmax + 1):
        s = mp.mpf(0)
        for k in range(1, m + 1):
            s += (-1) ** (k + 1) * d[k] * B[m - k]
        B.append(p * s)
    return B


def staircase_det(p, n, k, d):
    """True determinant D_{n,k}(p) = det[B_{n-i+j}]_{i,j=1}^k (0-indexed here)."""
    B = Bvals(p, n + k, d)
    if k == 1:
        return B[n]
    M = mp.matrix(k)
    for i in range(k):
        for j in range(k):
            M[i, j] = B[n - i + j]
    scale = max(abs(M[i, j]) for i in range(k) for j in range(k))
    if scale == 0:
        return mp.mpf(0)
    return mp.det(M / scale) * scale ** k


def sincp(lam, C):
    """sinc(pi sqrt(lam/C)) with sinc z = sin z/z, sinc 0 = 1 (sec:introduction)."""
    x = mp.pi * mp.sqrt(lam / C)
    return mp.mpf(1) if x == 0 else mp.sin(x) / x


def harmonic(m):
    return mp.fsum(mp.mpf(1) / j for j in range(1, m + 1)) if m else mp.mpf(0)


def neutral_beta(r):
    """Closed form for the neutral cosine model: beta = k - 1/2 - k H_{k-1}, k=2r-1."""
    k = 2 * r - 1
    return mp.mpf(k) - mp.mpf("0.5") - k * harmonic(k - 1)


def loglog_slope(n1, e1, n2, e2):
    return mp.log(e2 / e1) / mp.log(mp.mpf(n2) / n1)


def critical_data(a, r):
    """Critical data at tau_r = tau_{2r-1} for phi_a = 0F1(;a;-t) (exact via ODE recursion)."""
    a = mp.mpf(a)
    j = mp.besseljzero(a, 2 * r - 1)          # (2r-1)-th positive zero of J_a
    tau = j ** 2 / 4
    m = mp.hyp0f1(a, -tau)                     # phi_a(tau) = f(tau)
    assert m < 0, ("critical value must be negative", a, r, m)
    dphi = mp.diff(lambda t: mp.hyp0f1(a, -t), tau)
    assert abs(dphi) < mp.mpf(10) ** (-30), ("phi'(tau) != 0", a, r, dphi)
    D = [m, mp.mpf(0)]                         # D[k] = phi^{(k)}(tau); D0=m, D1=0
    for kk in range(0, 6):
        D.append(-((kk + a) * D[kk + 1] + D[kk]) / tau)
    # independent cross-check of the exact derivatives against numerical differentiation
    d2 = mp.diff(lambda t: mp.hyp0f1(a, -t), tau, 2)
    d3 = mp.diff(lambda t: mp.hyp0f1(a, -t), tau, 3)
    assert abs(D[2] - d2) < mp.mpf(10) ** (-24), ("D2", a, r, D[2], d2)
    assert abs(D[3] - d3) < mp.mpf(10) ** (-20), ("D3", a, r, D[3], d3)
    pc = 1 / (1 - m)
    kappa = D[2] / 2
    C = (mp.pi ** 2 / 2) * pc ** 2 * D[2] * tau ** 2      # = pi^2 kappa pc^2 tau^2
    return dict(a=a, r=r, tau=tau, m=m, pc=pc, kappa=kappa, C=C, D=D)


def inner_poles(a, r):
    """Inner poles at p_r for the neutral cosine model (a=1/2): the double roots
    tau_1,...,tau_{r-1}, each of multiplicity 2 (the confluent inner cluster).
    Used only for the cosine beta value; Bessel is exercised only at r=1 (no poles)."""
    poles = []
    for s in range(1, r):
        tau_s = mp.besseljzero(mp.mpf(a), 2 * s - 1) ** 2 / 4
        poles += [tau_s, tau_s]               # the confluent double pole
    return poles


def sympy_B(a_rat, nmax):
    """Exact B_0,...,B_nmax (rational a) for the recurrence B_n=p sum (-1)^{k+1} d_k B_{n-k}."""
    p = sp.symbols("p")
    B = [sp.Integer(1)]
    for n in range(1, nmax + 1):
        rhs = sp.Integer(0)
        for j in range(1, n + 1):
            dj = 1 / (sp.factorial(j) * sp.rf(a_rat, j))
            rhs += (-1) ** (j + 1) * dj * B[n - j]
        B.append(sp.expand(p * rhs))
    return p, B


def sympy_staircase(B, p, n, k):
    """Exact P_{n,k}(p) = det[B_{n-i+j}]_{i,j=1}^k / p^k as a SymPy Poly in p."""
    M = sp.Matrix([[B[n - i + j] for j in range(1, k + 1)] for i in range(1, k + 1)])
    return sp.Poly(sp.cancel(M.det() / p ** k), p)


def poly_eval_mp(P, xval):
    """Horner evaluation of the rational-coefficient SymPy Poly P at mpmath xval."""
    v = mp.mpf(0)
    for c in P.all_coeffs():
        c = sp.Rational(c)
        v = v * xval + mp.mpf(int(c.p)) / mp.mpf(int(c.q))
    return v


def real_roots_desc(P):
    """Exact real roots of the SymPy Poly P, as mpf, sorted decreasing."""
    roots = sp.real_roots(P)                    # exact isolation (CRootOf / Rational)
    return sorted((mp.mpf(str(sp.N(r, 45))) for r in roots), reverse=True)


def beta_staircase(dat):
    """eq:staircase-beta: beta_{r,k} = k + tau f'''/(3 f'') + 2 tau sum 1/(zeta_l - tau)."""
    a, r, tau, D = dat["a"], dat["r"], dat["tau"], dat["D"]
    k = 2 * r - 1
    poles = inner_poles(a, r)
    s = mp.fsum(1 / (z - tau) for z in poles) if poles else mp.mpf(0)
    return k + tau * D[3] / (3 * D[2]) + 2 * tau * s


def edge_base(dat):
    """Exponential base Pi_E(p_r) tau_r of the critical-value growth law (proof of thm:hierarchy).
    Pi_E = prod of the inner poles zeta_1,...,zeta_{k-1} at p_r (empty product 1 for k=1),
    tau_r the r-th critical point; the dominant edge packet has product-modulus Pi_E tau_r."""
    poles = inner_poles(dat["a"], dat["r"])
    Pi_E = mp.fprod(poles) if poles else mp.mpf(1)
    return Pi_E * dat["tau"]


def top_roots(dat, n, k, J, d, beta):
    """Top J parameter roots of P_{n,k}=D_{n,k}/p^k, counted downward from p_r."""
    pc, C = dat["pc"], dat["C"]
    g = lambda p: staircase_det(mp.mpf(p), n, k, d)
    roots = []
    for jj in range(1, J + 1):
        pred = pc - jj ** 2 * C / (n + beta) ** 2
        gaps = []
        if jj > 1:
            gaps.append(abs(((jj - 1) ** 2 - jj ** 2) * C / (n + beta) ** 2))
        gaps.append(abs(((jj + 1) ** 2 - jj ** 2) * C / (n + beta) ** 2))
        wnd = mp.mpf("0.35") * min(gaps)
        Mg = 60
        xs = [pred - wnd + 2 * wnd * i / Mg for i in range(Mg + 1)]
        vals = [g(x) for x in xs]
        best = None
        for i in range(Mg):
            if vals[i] == 0:
                best = (xs[i], xs[i]); break
            if mp.sign(vals[i]) != mp.sign(vals[i + 1]):
                cand = (xs[i], xs[i + 1])
                if best is None or abs(sum(cand) / 2 - pred) < abs(sum(best) / 2 - pred):
                    best = cand
        assert best is not None, ("no bracket", mp.nstr(dat["a"], 4), n, k, jj, mp.nstr(pred, 6))
        rt = mp.findroot(g, best, solver="bisect", tol=mp.mpf(10) ** (-mp.mp.dps // 2))
        roots.append(rt)
    return roots


# ===========================================================================
# Lemma 25 (lem:confluent-inner), eq:confluent-cross-C1
#   + eq:packet-discriminant (6.2, Lemma 21) -- used by Lemma 25 (lem:confluent-inner)
# ===========================================================================

def check_confluent_inner():
    # Neutral cosine, r=2 (k=3): single inner pair s=1, a1 = pi/2, sigma = tau_1 = (pi/2)^2.
    # At p = 1/(2 cosh^2 y) < 1/2 the inner roots are xi_pm = (a1 +- i y)^2, delta = 1/2 - p.
    with mp.workdps(60):
        a1 = mp.pi / 2
        sigma = a1 ** 2
        f = lambda t: mp.cos(2 * mp.sqrt(t))
        fp = lambda t: -mp.sin(2 * mp.sqrt(t)) / mp.sqrt(t)
        f2_sigma = mp.diff(f, sigma, 2)                 # = 1/sigma
        assert abs(f2_sigma - 1 / sigma) < mp.mpf(10) ** (-30)

        def data(y):
            y = mp.mpf(y)
            xip = (a1 + 1j * y) ** 2
            xim = (a1 - 1j * y) ** 2
            p = 1 / (2 * mp.cosh(y) ** 2)
            delta = mp.mpf("0.5") - p
            return xip, xim, p, delta

        # (a) symmetric functions e1,e2 change O(delta); individual roots split O(sqrt(delta)).
        ys = ["0.02", "0.01", "0.005"]
        e1_rate = e2_rate = split_rate = None
        for y in ys:
            xip, xim, p, delta = data(y)
            e1 = mp.re(xip + xim)                       # real (conjugate pair)
            e2 = mp.re(xip * xim)
            e1r = (e1 - 2 * sigma) / delta
            e2r = (e2 - sigma ** 2) / delta
            spl = abs(xip - sigma) / mp.sqrt(delta)
            if e1_rate is not None:
                assert abs(e1r - e1_rate) < mp.mpf("0.05") * max(1, abs(e1_rate)), ("e1", y, e1r)
                assert abs(e2r - e2_rate) < mp.mpf("0.05") * max(1, abs(e2_rate)), ("e2", y, e2r)
                assert abs(spl - split_rate) < mp.mpf("0.05") * abs(split_rate), ("split", y, spl)
            e1_rate, e2_rate, split_rate = e1r, e2r, spl
        # limiting rates: (e1-2sigma)/delta -> -4, (e2-sigma^2)/delta -> 4 sigma
        assert abs(e1_rate - (-4)) < mp.mpf("0.05")
        assert abs(e2_rate - 4 * sigma) < mp.mpf("0.05") * (4 * sigma)
        assert abs(split_rate - 2 * a1 * mp.sqrt(2)) < mp.mpf("0.05") * (2 * a1 * mp.sqrt(2))

        # (b) W_E = prod (t^{-1}-xi^{-1})^2 and its t-derivative differ from the critical
        #     values by O(delta) at t = tau_2 (a neighborhood of tau_r).
        tau2 = ((2 * 2 - 1) * mp.pi / 2) ** 2         # r=2 boundary point tau_2 = (3 pi/2)^2
        WE = lambda t, xip, xim: mp.re((1 / t - 1 / xip) ** 2 * (1 / t - 1 / xim) ** 2)
        W0 = (1 / tau2 - 1 / sigma) ** 4
        dW0 = mp.diff(lambda t: (1 / t - 1 / sigma) ** 4, tau2)
        w_rate = dw_rate = None
        for y in ys:
            xip, xim, p, delta = data(y)
            Wy = WE(tau2, xip, xim)
            dWy = mp.diff(lambda t: WE(t, xip, xim), tau2)
            wr = (Wy - W0) / delta
            dwr = (dWy - dW0) / delta
            if w_rate is not None:
                assert abs(wr - w_rate) < mp.mpf("0.05") * max(1, abs(w_rate)), ("W", y, wr)
                assert abs(dwr - dw_rate) < mp.mpf("0.05") * max(1, abs(dw_rate)), ("dW", y, dwr)
            w_rate, dw_rate = wr, dwr

        # (c) eq:packet-discriminant (6.2, Lemma 21) -- used by Lemma 25 (lem:confluent-inner):
        #     residue-Vandermonde limit -> -4/f''(sigma)^2 (= -4 sigma^2 for cosine).
        eps = mp.mpf("1e-8")
        xip = (a1 + 1j * eps) ** 2
        xim = (a1 - 1j * eps) ** 2
        ratio = (xip - xim) ** 2 / (fp(xip) * fp(xim))
        target = -4 / f2_sigma ** 2
        assert abs((ratio - target) / target) < mp.mpf("1e-12"), (ratio, target)

    print("PASS: Lemma 25 eq:confluent-cross-C1  e1,e2 = O(delta), roots split O(sqrt delta), "
          "d_t^j(W_E-W_r)=O(delta) (j=0,1); "
          "eq:packet-discriminant (6.2, Lemma 21) -- used by Lemma 25 (lem:confluent-inner): "
          "residue-Vandermonde -> -4/f''(sigma)^2")


# ===========================================================================
# Lemma 26 (lem:edge-packet), eq:edge-packet-error / eq:edge-packet-decomp
# ===========================================================================

def check_edge_packet_subdominance():
    # eq:edge-packet-decomp / eq:edge-packet-error: geometric subdominance.
    # At p_r the exterior roots of 1 - p_r + p_r cos(2 sqrt(t)) = 0 are the double
    # points tau_m = ((2m-1)pi/2)^2, m >= 1.  For the edge at tau_r the enclosed roots
    # are tau_1,...,tau_r, each double (2r roots = k+1 with multiplicity, k = 2r-1).
    # Every size-k subset S omits exactly one enclosed root; its packet-product modulus
    # is R_S = prod_{t in S}|t|.  The paper's claim (lines around eq:edge-packet-decomp):
    #   - the two subsets of SMALLEST product modulus are E cup {T(w)}, E cup {T(-w)}
    #     (omit one copy of the boundary tau_r), i.e. the two dominant channels;
    #   - every competing S omits an inner pole tau_{<r} and keeps both boundary roots,
    #     losing q^n relative to the dominant pair, with q = tau_{r-1}/tau_r < 1.
    # Since a residue contribution scales as R_S^{-n}, R_dom/R_comp = q < 1 IS the
    # geometric decay rate of the remainder R_n in eq:edge-packet-error.
    for r in (2, 3, 4):
        k = 2 * r - 1
        tau = [((2 * m - 1) * mp.pi / 2) ** 2 for m in range(1, r + 1)]   # tau_1..tau_r
        roots = [tm for tm in tau for _ in range(2)]                      # each double
        prods = sorted(mp.fprod([roots[i] for i in S])
                       for S in combinations(range(len(roots)), k))
        # dominant channel: E (inner doubles) + one boundary tau_r
        R_dom = mp.fprod([t ** 2 for t in tau[:-1]]) * tau[-1]
        # nearest competitor: omit one inner tau_{r-1}, keep both boundary tau_r
        R_comp = mp.fprod([t ** 2 for t in tau[:-2]]) * tau[-2] * tau[-1] ** 2
        tol = mp.mpf(10) ** (-25)
        assert abs(prods[0] - R_dom) < tol * R_dom, (r, "min1", prods[0], R_dom)
        assert abs(prods[1] - R_dom) < tol * R_dom, (r, "min2 (2nd channel)", prods[1])
        assert abs(prods[2] - R_comp) < tol * R_comp, (r, "competitor", prods[2], R_comp)
        assert prods[1] < prods[2], (r, "dominant pair strictly below competitor")
        q = R_dom / R_comp
        assert abs(q - tau[-2] / tau[-1]) < tol, (r, "q = tau_{r-1}/tau_r", q)
        assert q < mp.mpf("0.9"), (r, "geometric gap q<1", q)
    print("PASS: lem:edge-packet eq:edge-packet-error  dominant edge packet uniquely minimizes "
          "product-modulus (two channels), competitors O(q^n), q = tau_{r-1}/tau_r < 1 (r=2,3,4)")


def packet_scalar_data(L):
    # Neutral symbol f(t) = cos(2 sqrt(t/L)), a member of eq:product-intro for every L > 0.
    # At r = 2, k = 3 the boundary double root is tauhat = 9 pi^2 L / 4 and the inner cluster
    # E(p_r) is the double root sigma = pi^2 L / 4, so the one packet has e_2 = sigma^2 and
    # prop:packet-sum(ii)'s beta = min|b_j| = |t_j| = sigma.
    L = mp.mpf(L)
    sigma = mp.pi ** 2 * L / 4
    tauhat = 9 * mp.pi ** 2 * L / 4
    return sigma, tauhat, sigma ** 2, sigma


def check_packet_scalar_modulus():
    # lem:edge-packet: after division by C_E Pi_E^{-n} tauhat^{-N}, the packet-variable-free
    # factor is a scalar, and it is that scalar TIMES prop:packet-sum(ii)'s prod_j beta_j^{-n}
    # that is bounded by q_0^n -- not the scalar alone.  q_0 is a ratio of moduli and is
    # invariant under t -> lambda t, which maps the class of eq:product-intro to itself, while
    # a single factor scales as a power of lambda.  Rescaling the neutral symbol exhibits both
    # halves: the scalar's base crosses 1, the combination does not move.
    bases, combos = [], []
    for L in ("1/100", "1", "5", "100"):
        sigma, tauhat, e2, beta = packet_scalar_data(mp.mpf(L) if "/" not in L else mp.mpf(1) / 100)
        # both are critical points of f at the same critical value -1
        for t in (sigma, tauhat):
            arg = 2 * mp.sqrt(t / (mp.mpf(L) if "/" not in L else mp.mpf(1) / 100))
            assert abs(mp.cos(arg) + 1) < mp.mpf(10) ** (-25), (L, "not a critical value")
        base = e2 / tauhat            # packet-free scalar, per unit n
        combo = base / beta           # scalar times prop:packet-sum(ii)'s beta^{-1}
        gap = sigma / tauhat          # q_in of eq:edge-packet
        assert abs(combo - gap) < mp.mpf(10) ** (-25), (L, "combo != q_in", combo, gap)
        assert abs(combo - mp.mpf(1) / 9) < mp.mpf(10) ** (-25), (L, "not scale-invariant", combo)
        bases.append(base)
        combos.append(combo)
    # the scalar alone admits no q_0 < 1: its base crosses 1 within the class
    assert min(bases) < 1 < max(bases), ("scalar base fails to cross 1", bases)
    # stripping e_2 as well does not rescue it: 1/tauhat exceeds 1 at small scale
    assert 1 / packet_scalar_data(mp.mpf(1) / 100)[1] > 1, "1/tauhat <= 1 at L = 1/100"
    # the combination is scale-invariant and strictly below one
    assert max(combos) < mp.mpf("0.9"), ("combination not uniformly < 1", combos)
    print("PASS: lem:edge-packet prop:packet-sum(ii)  packet-free scalar base spans "
          f"{mp.nstr(min(bases), 3)}..{mp.nstr(max(bases), 3)} (no q_0 < 1 bounds it), while "
          "scalar * prod beta_j^{-n} = q_in = 1/9 at every scale")


# ===========================================================================
# Theorem 27 (thm:hierarchy), eq:staircase-beta -- numeric value, three routes
# ===========================================================================

def check_beta_value():
    with mp.workdps(60):
        # cosine k=1 (r=1) and k=3 (r=2): eq:staircase-beta vs neutral closed form.
        cos1 = critical_data(mp.mpf(1) / 2, 1)
        cos2 = critical_data(mp.mpf(1) / 2, 2)
        bes1 = critical_data(1, 1)
        b_cos1 = beta_staircase(cos1)
        b_cos2 = beta_staircase(cos2)
        b_bes1 = beta_staircase(bes1)
        # neutral closed forms: beta(1)=1/2, beta(2)=-2
        assert abs(b_cos1 - neutral_beta(1)) < mp.mpf(10) ** (-30), b_cos1
        assert abs(b_cos1 - mp.mpf("0.5")) < mp.mpf(10) ** (-30), b_cos1
        assert abs(b_cos2 - neutral_beta(2)) < mp.mpf(10) ** (-30), b_cos2
        assert abs(b_cos2 - (-2)) < mp.mpf(10) ** (-30), b_cos2
        # Bessel k=1: beta_1 = 1 + tau f'''/(3 f'') = 1/3 (classical 0F1 constant).
        assert abs(b_bes1 - mp.mpf(1) / 3) < mp.mpf(10) ** (-30), b_bes1
    print(f"PASS: Theorem 27 eq:staircase-beta value  cosine k=1: {mp.nstr(b_cos1, 6)} (=1/2), "
          f"cosine k=3: {mp.nstr(b_cos2, 6)} (=-2), Bessel k=1: {mp.nstr(b_bes1, 6)} (=1/3)")


# ===========================================================================
# Theorem 27 (thm:hierarchy), eq:staircase-beta -- the realness claim
#
# The paper asserts "the inner multiset {zeta_l} is invariant under conjugation, so
# beta_{r,k} in R".  Both 0F1 models above have inner poles that are REAL confluent
# doubles on the positive axis, so conjugation never bites there and the claim goes
# untested.  This section supplies a class member whose inner poles at p_2 are a genuine
# complex conjugate pair, which is the only regime in which the sentence has content.
#
#   f(t) = (1 - t/x2) * [ sin(pi sqrt t)/(pi sqrt t) ] / (1 - t/4),   x2 = 6/5.
#
# sin(pi sqrt t)/(pi sqrt t) = prod_{nu>=1}(1 - t/nu^2) has a simple zero at t = 4, so the
# quotient is entire; f is type-I Laguerre-Polya (eq:product-intro) with gamma = 0 and
# simple positive zeros 1 < 6/5 < 9 < 16 < 25 < ..., sum 1/x_nu < infinity.  Placing x2
# just above 1 makes the lobe on (1, 6/5) too shallow to reach the level m_2 = f(tau_3),
# so the two inner solutions leave the real axis.
#
# Evaluated in the removable-singularity-free form
#   [sin(pi s)/(pi s)]/(1 - s^2/4) = -4 sincpi(s - 2)/(s(2 + s)),   s = sqrt t,
# using sin(pi s) = sin(pi(s-2)).  The right side is even in s, hence single-valued in t.
# ===========================================================================

SHALLOW_X2 = mp.mpf(6) / 5


def shallow_f(t):
    """The shallow-first-lobe class member described above."""
    s = mp.sqrt(t)
    if s == 0:
        return mp.mpf(1)
    return (1 - t / SHALLOW_X2) * (-4) * mp.sincpi(s - 2) / (s * (2 + s))


def shallow_critical_point(lo, hi):
    """The unique critical point of shallow_f in (lo, hi) (lem:critical-rigidity)."""
    return mp.findroot(lambda t: mp.diff(shallow_f, t), (lo + hi) / 2)


def shallow_inner_poles(tau, m):
    """The k-1 = 2 solutions of f(t) = m of modulus below tau, with multiplicity.

    Counted by the argument principle, then located by findroot.  tau itself is a double
    solution sitting exactly on |t| = tau, so the counting circle is drawn just inside."""
    g = lambda t: shallow_f(t) - m
    R = tau * (1 - mp.mpf("1e-3"))
    N = mp.quad(lambda th: mp.diff(g, R * mp.expj(th)) / g(R * mp.expj(th))
                * R * mp.expj(th), [0, 2 * mp.pi]) / (2 * mp.pi)
    assert abs(N - 2) < mp.mpf("0.02"), ("expected exactly k-1 = 2 inner solutions", N)
    # no REAL inner solution: the shallow lobe never reaches the level m
    grid = [mp.mpf(j) * R / 600 for j in range(1, 601)]
    assert min(shallow_f(x).real for x in grid) > m, "a real inner solution exists"
    z = mp.findroot(g, mp.mpc("1.1", "0.3"))
    assert abs(z) < tau, ("root not inner", abs(z), tau)
    assert abs(mp.im(z)) > mp.mpf("0.01"), ("root is real -- model failed its purpose", z)
    zs = [z, mp.conj(z)]
    for zz in zs:
        assert abs(shallow_f(zz) - m) < mp.mpf(10) ** (-24), ("not a level solution", zz)
    return zs


def check_beta_real_complex_inner_poles():
    with mp.workdps(40):
        # class membership: real on R, holomorphic through the canceled zero at t = 4
        for t in ["0.3", "2.5", "4.0", "7.1", "13.0", "30.0"]:
            v = shallow_f(mp.mpf(t))
            assert abs(mp.im(v)) < mp.mpf(10) ** (-28), ("not real on R", t, v)
        for x in [mp.mpf(1), SHALLOW_X2, mp.mpf(9), mp.mpf(16), mp.mpf(25)]:
            assert abs(shallow_f(x)) < mp.mpf(10) ** (-26), ("zero expected", x)
        v4 = shallow_f(mp.mpf(4))
        assert abs(v4) > mp.mpf("0.1"), ("t=4 should no longer be a zero", v4)
        assert all(abs(shallow_f(mp.mpf(4) + mp.mpf(10) ** (-j)) - v4) < mp.mpf("1e-2")
                   for j in range(3, 12)), "f is not continuous at t=4"

        # critical data at r = 2 (k = 3)
        tau1 = shallow_critical_point(mp.mpf(1), SHALLOW_X2)
        tau3 = shallow_critical_point(mp.mpf(9), mp.mpf(16))
        m1, m2 = shallow_f(tau1).real, shallow_f(tau3).real
        assert 1 < tau1 < SHALLOW_X2 < 9 < tau3 < 16, (tau1, tau3)
        assert m1 < 0 and m2 < 0, (m1, m2)
        assert abs(m1) < abs(m2), ("first lobe not shallow enough", m1, m2)
        assert mp.re(mp.diff(shallow_f, tau3, 2)) > 0, "need f''(tau_hat) > 0"

        zs = shallow_inner_poles(tau3, m2)
        k = 3
        d2 = mp.diff(shallow_f, tau3, 2)
        d3 = mp.diff(shallow_f, tau3, 3)

        # eq:staircase-beta exactly as printed
        beta = k + tau3 * d3 / (3 * d2) + 2 * tau3 * mp.fsum(1 / (z - tau3) for z in zs)
        assert abs(mp.im(beta)) < mp.mpf(10) ** (-26), ("beta is not real", beta)

        # three reformulations that make the invariance manifest, all must agree
        pair = (k + tau3 * mp.re(d3) / (3 * mp.re(d2))
                + 2 * tau3 * mp.fsum((mp.re(z) - tau3) / abs(z - tau3) ** 2 for z in zs))
        # g_r = monic polynomial on the inner poles; conjugation invariance makes it real
        coeffs = [mp.mpc(1)]
        for z in zs:
            coeffs = [mp.mpc(0)] + coeffs
            for i in range(len(coeffs) - 1):
                coeffs[i] -= z * coeffs[i + 1]
        for c in coeffs:
            assert abs(mp.im(c)) < mp.mpf(10) ** (-26), ("g_r has a complex coefficient", c)
        rc = [mp.re(c) for c in coeffs]
        gval = mp.fsum(rc[i] * tau3 ** i for i in range(len(rc)))
        gder = mp.fsum(i * rc[i] * tau3 ** (i - 1) for i in range(1, len(rc)))
        logder = k + tau3 * mp.re(d3) / (3 * mp.re(d2)) - 2 * tau3 * gder / gval
        # the paper's own proof route: beta_H = (2-k) + tau f'''/(3f'') - tau W_r'/W_r
        W = lambda t: mp.fprod([(1 / t - 1 / z) ** 2 for z in zs])
        proof = (2 - k) + tau3 * d3 / (3 * d2) - tau3 * mp.diff(W, tau3) / W(tau3)
        for name, val in [("pair-summed", pair), ("log-derivative", logder),
                          ("proof route", proof)]:
            assert abs(val - beta) < mp.mpf(10) ** (-22), (name, val, beta)

        # scale invariance t -> ct: both terms of beta_{r,k} are separately invariant
        morse = tau3 * d3 / (3 * d2)
        poles = 2 * tau3 * mp.fsum(1 / (z - tau3) for z in zs)
        for c in [mp.mpf("0.37"), mp.mpf("2.5"), mp.mpf(11)]:
            fc = lambda t: shallow_f(t / c)
            tc = c * tau3
            mc = tc * mp.diff(fc, tc, 3) / (3 * mp.diff(fc, tc, 2))
            pc_ = 2 * tc * mp.fsum(1 / (c * z - tc) for z in zs)
            assert abs(morse - mc) < mp.mpf(10) ** (-18), ("Morse term", c, morse, mc)
            assert abs(poles - pc_) < mp.mpf(10) ** (-24), ("pole term", c, poles, pc_)

    print(f"PASS: Theorem 27 eq:staircase-beta realness  shallow-lobe model, r=2 (k=3): inner "
          f"poles are a genuine conjugate pair {mp.nstr(zs[0], 8)}, {mp.nstr(zs[1], 8)}; "
          f"beta_{{2,3}} = {mp.nstr(mp.re(beta), 12)} with |Im| = {mp.nstr(abs(mp.im(beta)), 3)}; "
          "pair-summed / log-derivative / proof-route forms agree to 1e-22; both terms "
          "invariant under t -> ct (c = 0.37, 2.5, 11)")


# ===========================================================================
# Theorem 27 (thm:hierarchy), eq:staircase-sinc
# ===========================================================================

def _sinc_error(dat, n, k, d, lam_grid):
    """max_lambda |D_{n,k}(p_r-lambda/n^2)/D_{n,k}(p_r) - sinc(pi sqrt(lambda/C_r))|."""
    pc, C = dat["pc"], dat["C"]
    denom = staircase_det(pc, n, k, d)
    err = mp.mpf(0)
    for lam in lam_grid:
        num = staircase_det(pc - lam / n ** 2, n, k, d)
        err = max(err, abs(num / denom - sincp(lam, C)))
    return err


def check_sinc_law():
    # Real + complex lambda grids probing the sinc profile below its first zero
    # (argument x = pi sqrt(lambda/C_r) in (0,pi), so lambda = C_r (x/pi)^2).
    # The claim is locally uniform O(1/n) convergence: the loglog slope of the grid-max
    # error is asserted near -1 and the error decreases monotonically.  The O(1/n)
    # prefactor grows with C_r (via Pi_E(p)^{-n}/Pi_E(p_r)^{-n} = 1 + O(lambda/n)), so the
    # k=3 residual is larger in absolute terms at feasible n; the -1 slope is the
    # certificate.  The complex points check that the limit is the analytic sinc off
    # the real axis; each individual point (probed separately) also has slope near -1.
    xs = [mp.mpf("0.6"), mp.mpf("1.1"), mp.mpf("1.7")]
    cases = [
        ("cosine k=1", mp.mpf(1) / 2, 1, 1, [40, 80, 160], mp.mpf("0.02")),
        ("Bessel k=1", 1, 1, 1, [40, 80, 160], mp.mpf("0.02")),
        ("cosine k=3", mp.mpf(1) / 2, 2, 3, [40, 80, 160], mp.mpf("0.05")),
    ]
    for label, a, r, k, ns, cap in cases:
        dat = critical_data(a, r)
        C = dat["C"]
        lam_grid = [C * (x / mp.pi) ** 2 for x in xs]
        lam_grid += [C * ((1 + mp.mpf("0.5") * 1j) / mp.pi) ** 2,
                     C * ((mp.mpf("0.7") + mp.mpf("0.4") * 1j) / mp.pi) ** 2,
                     C * ((1 + mp.mpf("0.7") * 1j) / mp.pi) ** 2]
        d = d_coeffs(a, max(ns) + k)
        errs = []
        for n in ns:
            with mp.workdps(int((1.6 if k >= 3 else 0.9) * n) + 70):
                errs.append(_sinc_error(dat, n, k, d, lam_grid))
        slope = loglog_slope(ns[0], errs[0], ns[-1], errs[-1])
        # n * err stays bounded (the O(1/n) content) and the slope is near -1.
        assert all(errs[i] < errs[i - 1] for i in range(1, len(errs))), (label, errs)
        assert errs[-1] < cap, (label, "final error", errs[-1])
        assert mp.mpf("-1.15") < slope < mp.mpf("-0.82"), (label, "slope", slope)
        print(f"PASS: Theorem 27 eq:staircase-sinc  {label}: err(n={ns[-1]}) = "
              f"{mp.nstr(errs[-1], 4)}, loglog slope = {mp.nstr(slope, 4)} (O(1/n))")


# ===========================================================================
# Theorem 27 (thm:hierarchy), eq:staircase-shifted-edge  (Theorem 1(iv))
# ===========================================================================

def check_shifted_edge():
    # Fit (p_r - rho_{n,j})(n+beta)^2/j^2 -> C_r for j=1,2,3; show beta is load-bearing;
    # confirm the j^2 spacing (p_r-rho_{n,j})/(p_r-rho_{n,1}) -> j^2.
    cases = [
        ("cosine k=1", mp.mpf(1) / 2, 1, 1, [60, 120]),
        ("Bessel k=1", 1, 1, 1, [60, 120]),
        ("cosine k=3", mp.mpf(1) / 2, 2, 3, [45, 90]),
    ]
    for label, a, r, k, ns in cases:
        dat = critical_data(a, r)
        pc, C = dat["pc"], dat["C"]
        beta = beta_staircase(dat)
        d = d_coeffs(a, max(ns) + k)
        # top-3 roots at both n
        rts = {}
        for n in ns:
            with mp.workdps(int((1.5 if k >= 3 else 0.9) * n) + 70):
                rts[n] = top_roots(dat, n, k, 3, d, beta)

        # Both the C-fit and the spacing ratio have the form  value = L + K/(n+beta)^2
        # + O(n^{-4})  (the O(n^{-2}) residual is confirmed by the slope -2 in step (iii)),
        # so two n's give L by Richardson extrapolation.
        n1, n2 = ns
        u1, u2 = 1 / (n1 + beta) ** 2, 1 / (n2 + beta) ** 2
        richardson = lambda v1, v2: (v1 * u2 - v2 * u1) / (u2 - u1)

        # (i) leading coefficient j^2 C_r for each j: fit = (p_r-rho)(n+beta)^2/j^2 -> C_r.
        #     Raw fit approaches C monotonically; the Richardson limit hits C tightly.
        for j in (1, 2, 3):
            f1 = (pc - rts[n1][j - 1]) * (n1 + beta) ** 2 / j ** 2
            f2 = (pc - rts[n2][j - 1]) * (n2 + beta) ** 2 / j ** 2
            assert abs(f2 - C) < abs(f1 - C), (label, "C monotone", j, f1, f2)
            C_ex = richardson(f1, f2)
            assert abs(C_ex - C) < mp.mpf("0.012") * C, (label, "C fit", j, C_ex, C)

        # (ii) j^2 spacing (independent of C and beta): (p_r-rho_j)/(p_r-rho_1) -> j^2.
        for j in (2, 3):
            s1 = (pc - rts[n1][j - 1]) / (pc - rts[n1][0])
            s2 = (pc - rts[n2][j - 1]) / (pc - rts[n2][0])
            assert abs(s2 - j ** 2) < abs(s1 - j ** 2), (label, "spacing monotone", j, s1, s2)
            s_ex = richardson(s1, s2)
            assert abs(s_ex - j ** 2) < mp.mpf("0.02") * j ** 2, (label, "spacing", j, s_ex)

        # (iii) beta is load-bearing: with (n+beta) the j=1 residual is O(n^{-2}) (slope ~ -2);
        #       dropping beta degrades to O(n^{-1}) (slope ~ -1) and a larger residual.
        eb = {n: abs((pc - rts[n][0]) * (n + beta) ** 2 - C) for n in ns}
        e0 = {n: abs((pc - rts[n][0]) * n ** 2 - C) for n in ns}
        sb = loglog_slope(ns[0], eb[ns[0]], ns[-1], eb[ns[-1]])
        s0 = loglog_slope(ns[0], e0[ns[0]], ns[-1], e0[ns[-1]])
        assert eb[ns[-1]] < e0[ns[-1]], (label, "beta improves", eb, e0)
        assert sb < mp.mpf("-1.6"), (label, "beta slope", sb)
        assert s0 > mp.mpf("-1.4") and s0 < mp.mpf("-0.6"), (label, "no-beta slope", s0)
        print(f"PASS: Theorem 27 eq:staircase-shifted-edge  {label}: C fit ~ {mp.nstr(C, 6)}, "
              f"j^2 spacing OK; (n+beta) residual slope {mp.nstr(sb, 3)} vs no-beta {mp.nstr(s0, 3)} "
              f"(beta load-bearing)")


# ===========================================================================
# Theorem 27 (thm:hierarchy) -- critical-value growth law (proof display at w=0)
# ===========================================================================

def check_critical_growth():
    # The proof of thm:hierarchy evaluates eq:weighted-critical/eq:edge-packet-error at w=0:
    #   D_{n,k}(p_r) = C_{r,k} (Pi_E(p_r) tau_r)^{-n} (n + beta_{r,k} + O(q^n)),  C_{r,k} in R\{0}.
    # This is the ABSOLUTE growth of the critical minor; the sinc law eq:staircase-sinc is a
    # RATIO that cancels the (Pi_E tau_r)^{-n} prefactor and the amplitude, so none of it is
    # exercised by check_sinc_law.  With a_n = D_{n,k}(p_r) and b_n = a_n (Pi_E tau_r)^n, the
    # display says b_n is affine in n; three independent readings pin the three parts:
    #   (i)   exponential base:   a_n/a_{n+1} -> Pi_E tau_r, residual O(1/n) from the (n+beta)
    #         factor, with (a_n/a_{n+1}/B - 1)(n+1+beta) -> -1;
    #   (ii)  slope C_{r,k}:      b_{n+1}-b_n -> C_{r,k}, real and bounded away from 0 (the "\{0}"),
    #         its n-variation O(q^n) (the second difference of b_n vanishes geometrically);
    #   (iii) intercept:          b_n/C - n -> beta_{r,k} of eq:staircase-beta, residual O(q^n).
    # (Reference: old-messy/verify_critical_asymptotic.py, which fit the neutral k=3 instance.)
    cases = [
        # label, a, r, k, (n1, n2), beta_tol, slope_reltol
        ("cosine k=1", mp.mpf(1) / 2, 1, 1, (30, 45), mp.mpf("1e-12"), mp.mpf("1e-10")),
        ("Bessel k=1", 1,             1, 1, (30, 45), mp.mpf("1e-12"), mp.mpf("1e-10")),
        ("cosine k=3", mp.mpf(1) / 2, 2, 3, (30, 44), mp.mpf("1e-6"),  mp.mpf("1e-5")),
    ]
    for label, a, r, k, (n1, n2), beta_tol, slope_reltol in cases:
        dat = critical_data(a, r)
        pc = dat["pc"]
        B = edge_base(dat)
        beta = beta_staircase(dat)
        ns = [n1, n1 + 1, n2, n2 + 1]
        d = d_coeffs(a, max(ns) + k)
        a_v, b_v = {}, {}
        for n in ns:
            with mp.workdps(int((1.7 if k >= 3 else 1.0) * n) + 90):
                an = staircase_det(pc, n, k, d)
                a_v[n] = an
                b_v[n] = an * B ** n
        # (i) exponential base Pi_E tau_r; residual ~ 1/(n+1+beta) is the (n+beta) polynomial factor.
        r1 = a_v[n1] / a_v[n1 + 1]
        r2 = a_v[n2] / a_v[n2 + 1]
        e1, e2 = abs(r1 / B - 1), abs(r2 / B - 1)
        assert e2 < e1, (label, "a_n/a_{n+1} -> Pi_E tau_r not converging", e1, e2)
        assert e2 < mp.mpf("1.3") / (n2 + 1 + beta), (label, "ratio residual not O(1/n)", e2)
        assert abs((r2 / B - 1) * (n2 + 1 + beta) + 1) < mp.mpf("0.05"), \
            (label, "(n+beta) factor: (ratio/B-1)(n+1+beta) -> -1", r2)
        # (ii) slope C_{r,k}: real, nonzero, O(q^n)-stable in n.
        C1 = b_v[n1 + 1] - b_v[n1]
        C2 = b_v[n2 + 1] - b_v[n2]
        assert abs(mp.im(C2)) < mp.mpf(10) ** (-20), (label, "C_{r,k} real", C2)
        assert abs(C2) > mp.mpf("0.1"), (label, "C_{r,k} != 0", C2)
        assert abs(C2 - C1) < slope_reltol * abs(C2), \
            (label, "slope O(q^n)-stable", mp.nstr(abs(C2 - C1) / abs(C2), 4))
        # (iii) intercept beta_{r,k} (matching eq:staircase-beta), residual decreasing (O(q^n)).
        be1 = b_v[n1] / C2 - n1
        be2 = b_v[n2] / C2 - n2
        assert abs(be2 - beta) < beta_tol, (label, "intercept != beta_{r,k}", be2, beta)
        assert abs(be2 - beta) < abs(be1 - beta), (label, "intercept residual not decreasing", be1, be2)
        print(f"PASS: Theorem 27 critical-value growth  {label}: base Pi_E*tau_r={mp.nstr(B, 8)}, "
              f"C_{{r,k}}={mp.nstr(mp.re(C2), 6)} (real, !=0), intercept={mp.nstr(be2, 8)} "
              f"(=beta_{{r,k}}={mp.nstr(beta, 6)})")


# ===========================================================================
# Corollary 28 (cor:staircase-critical-positive), eq:staircase-critical-positive
# ===========================================================================

def check_critical_positivity():
    # Corollary 28, eq:staircase-critical-positive:
    #   D_{n,k}(p_r) > 0 for n >= k;  rho^{(k)}_{n,1} < p_r for n >= k+1.
    # Exact rational staircase polynomials P_{n,k}=D_{n,k}/p^k with exact real-root
    # isolation (sp.real_roots), robust at the small n where the corollary bites.
    # Since D = P p^k and p_r > 0, sign(D_{n,k}(p_r)) = sign(P_{n,k}(p_r)), and
    # rho^{(k)}_{n,1} is the largest real root of P_{n,k}.
    cases = [
        ("cosine k=1", sp.Rational(1, 2), 1, 1, mp.mpf("0.5")),
        ("Bessel k=1", sp.Integer(1), 1, 1, None),
        ("cosine k=3", sp.Rational(1, 2), 2, 3, mp.mpf("0.5")),
        ("Bessel k=3", sp.Integer(1), 2, 3, None),
    ]
    p = sp.symbols("p")
    for label, a_rat, r, k, pr_exact in cases:
        pr = pr_exact if pr_exact is not None else critical_data(1, r)["pc"]
        ns = list(range(k, k + 10))
        _, B = sympy_B(a_rat, max(ns) + k)
        with mp.workdps(120):
            for n in ns:
                P = sympy_staircase(B, p, n, k)
                Dsign = poly_eval_mp(P, pr)             # sign of D_{n,k}(p_r)
                assert Dsign > 0, (label, "D(p_r)>0", n, mp.nstr(Dsign, 5))
                if n >= k + 1:
                    rr = real_roots_desc(P)
                    assert rr, (label, "no real root", n)
                    assert rr[0] < pr, (label, "rho<p_r", n,
                                        mp.nstr(rr[0], 8), mp.nstr(pr, 8))
                else:
                    # n == k, the index the corollary's two quantifiers split at.
                    # Here deg P_{k,k} = n - k = 0, so P is a positive constant
                    # with no zeros: D_{k,k}(p_r) > 0 holds, while rho^{(k)}_{k,1}
                    # has no referent.  This is why eq:staircase-critical-positive
                    # states the root bound only for n >= k+1, why thm:main-hierarchy
                    # part (i) introduces the decreasing order rho_{n,1}>...>rho_{n,n-k}
                    # for n >= k+1, and why cor:0f1-hierarchy confines its largest-zero
                    # limit to n >= 2r.  Asserted, not assumed: an off-by-one in
                    # any of those three ranges fails here.
                    assert P.degree() == 0, (label, "deg P_{k,k}", n, P.degree())
                    assert not real_roots_desc(P), (label, "P_{k,k} has a zero", n)
                    assert poly_eval_mp(P, mp.mpf(1)) > 0, (label, "P_{k,k}>0", n)
        print(f"PASS: Corollary 28 eq:staircase-critical-positive  {label}: "
              f"D_{{n,k}}(p_r)>0 (n={ns[0]}..{ns[-1]}), rho_{{n,1}}<p_r (n>=k+1), "
              f"P_{{k,k}} a positive constant with no zeros at n=k")


# ===========================================================================

def main():
    print("== Symbolic (SymPy) ==")
    check_boundary_factor_identity()
    check_eps_k_table()
    check_CE_residue_decomposition()
    check_edge_packet_two_channel_sign()
    check_omit_one_divided_difference()
    check_inner_packet_disk_radius()
    check_betaH_collapses_to_paper()
    print("== Numeric (mpmath, arbitrary precision) ==")
    check_confluent_inner()
    check_edge_packet_subdominance()
    check_packet_scalar_modulus()
    check_beta_value()
    check_beta_real_complex_inner_poles()
    check_sinc_law()
    check_shifted_edge()
    check_critical_growth()
    check_critical_positivity()
    print("ALL PASS")


if __name__ == "__main__":
    main()
