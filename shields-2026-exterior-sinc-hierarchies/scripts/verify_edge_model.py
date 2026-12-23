#!/usr/bin/env python3
r"""Paper section 5 (The quadratic-collision model) (\label{sec:edge}).

The section builds the local edge model for an edge-admissible f, independent of the
Laguerre--Polya structure.  Symbolic identities are checked with SymPy; every numerical
claim uses mpmath at arbitrary precision (no numpy / math / float arithmetic in any check).

Model (Definition 15, def:edge-admissible):
  f real entire, edge-admissible at tau>0:  f(0)=1, f(tau)=m<0, f'(tau)=0, f''(tau)>0;
  F_p(t) = 1/(1-p+p f(t)) = sum_n B_n(p) t^n,  p_c = 1/(1-m),  B_n(p) = [t^n] F_p(t);
  recurrence  B_0 = 1,  B_n(p) = -p sum_{j>=1} g_j B_{n-j},  g_j = [t^j] f.

psiwo concrete edge-admissible test symbols, unified as phi_a(t) = 0F1(;a;-t):
  * neutral cosine  f = cos(2 sqrt t) = 0F1(;1/2;-t):  tau = pi^2/4, m = -1, p_c = 1/2,
    with F_{1/2}(t) = sec^2(sqrt t) whose coefficients are exact (Bernoulli numbers) --
    a strong independent route for B_n(p_c);
  * Bessel a = 1  f = J_0(2 sqrt t) = 0F1(;1;-t):  tau = j_{1,1}^2/4, m = J_0(j_{1,1}).

Labels / equations verified:
  Definition 15 (def:edge-admissible)        -- constants, f''(tau) = -m/tau, recurrence vs exact sec^2
  Hypothesis 16 (hyp:isolation)              -- argument-principle isolation count = 2
  Lemma 17 (lem:two-pole), eq:residue-extraction
  Theorem 18 (thm:double-pole):
      constants kappa, C = pi^2 kappa p_c^2 tau^2, beta             (SYMBOLIC + numeric)
      eq:A-factor                                                   (SYMBOLIC)
      eq:critical-asymptotic                                        (numeric + exact sec^2)
      eq:local-sinc                                                 (numeric, real & complex lambda)
      eq:divdiff                                                    (numeric, Morse coordinate psi)
  Lemma 19 (lem:weighted-divdiff):
      eq:weighted-beta  (incl. psi''(0) = -f'''/(3 f''), omit-one C2) (SYMBOLIC)
      eq:weighted-critical                                          (numeric)
      eq:weighted-sinc  = sinc + O_K(n^-1)                          (numeric, rate fitted)
      eq:weighted-zero                                              (numeric)
      end-of-section remark (H=1, alpha=1): local zeros are the coefficient roots of B_n.

Run:  python3 verify_edge_model.py
"""

import sympy as sp
import mpmath as mp

mp.mp.dps = 80


# ===========================================================================
# SYMBOLIC CHECKS (SymPy)
# ===========================================================================

def check_omega_C_symbolic():
    # Theorem 18 (thm:double-pole): kappa = f''(tau)/2 and the edge scale
    # C = pi^2 kappa p_c^2 tau^2 = (pi^2/2) p_c^2 f''(tau) tau^2.  The auxiliary
    # frequency omega = 1/(p_c tau sqrt(kappa)) is not a paper constant; it is kept
    # here as an independent route to C via C = pi^2/omega^2.
    tau, kappa, pc = sp.symbols("tau kappa p_c", positive=True)
    omega = 1 / (pc * tau * sp.sqrt(kappa))
    C = sp.pi ** 2 / omega ** 2
    C_paper = sp.pi ** 2 / 2 * pc ** 2 * (2 * kappa) * tau ** 2   # f''(tau) = 2 kappa
    assert sp.simplify(C - C_paper) == 0
    return "C: pi^2 kappa p_c^2 tau^2 = (pi^2/2) p_c^2 f''(tau) tau^2 = pi^2/omega^2"


def check_A_factor_symbolic():
    # Theorem 18 proof, eq:A-factor.  Local jet of f at tau (f'(tau)=0):
    #   f(t)-m = (f2/2)(t-tau)^2 + (f3/6)(t-tau)^3 + (f4/24)(t-tau)^4,  f2=f''(tau) etc.
    t, tau, pc, n = sp.symbols("t tau p_c n", positive=True)
    f2, f3, f4 = sp.symbols("f2 f3 f4")
    fm = f2 / 2 * (t - tau) ** 2 + f3 / 6 * (t - tau) ** 3 + f4 / 24 * (t - tau) ** 4
    g = sp.simplify(fm / (t - tau) ** 2)                 # f(t)-m = (t-tau)^2 g(t)
    kappa = f2 / 2
    assert sp.simplify(g.subs(t, tau) - kappa) == 0      # g(tau) = kappa
    A = 1 / (pc * tau ** 2 * g)
    # F_{p_c} = A(t)(1-t/tau)^{-2} = 1/(p_c (f-m))
    Fpc = A * (1 - t / tau) ** (-2)
    assert sp.simplify(Fpc - 1 / (pc * fm)) == 0
    # A'(tau)/A(tau) = -g'(tau)/g(tau) = -f'''(tau)/(3 f''(tau))
    dlogA = sp.diff(sp.log(A), t).subs(t, tau)
    assert sp.simplify(dlogA - (-f3 / (3 * f2))) == 0
    # singularity extraction coefficient (n+1) - tau A'(tau)/A(tau) = n + beta
    beta = 1 + tau * f3 / (3 * f2)
    assert sp.simplify(((n + 1) - tau * dlogA) - (n + beta)) == 0
    return "eq:A-factor: F_pc=A(1-t/tau)^-2=1/(p_c(f-m)), A'/A=-f'''/(3f''), extraction gives n+beta"


def check_psipp_reversion_symbolic():
    # Morse reversion psi''(0) = -f'''(tau)/(3 f''(tau)), used in eq:weighted-beta.
    # f(tau+S)-m = (f2/2)S^2 + (f3/6)S^3 + O(S^4) = kappa w^2, kappa = f2/2, S = w + c2 w^2 + ...
    w = sp.symbols("w")
    f2, f3 = sp.symbols("f2 f3")
    c2, c3 = sp.symbols("c2 c3")
    S = w + c2 * w ** 2 + c3 * w ** 3
    expr = sp.expand(f2 / 2 * S ** 2 + f3 / 6 * S ** 3)  # must equal (f2/2) w^2
    assert sp.simplify(expr.coeff(w, 2) - f2 / 2) == 0   # order w^2 auto-satisfied (psi'(0)=1 branch)
    c2sol = sp.solve(expr.coeff(w, 3), c2)[0]            # order w^3 fixes c2
    assert sp.simplify(c2sol - (-f3 / (6 * f2))) == 0
    psipp = 2 * c2sol                                      # psi''(0) = 2 c2
    assert sp.simplify(psipp - (-f3 / (3 * f2))) == 0
    return "eq:weighted-beta support: reversion gives psi''(0) = -f'''(tau)/(3 f''(tau))"


def check_C2_divided_difference_symbolic():
    # Lemma 19 support: weighted omit-one divided-difference identity
    #   H(x+)/f'(x+) + H(x-)/f'(x-) = [H(x+)/u(x+) - H(x-)/u(x-)]/(x+ - x-),
    # where f(t)-c = u(t)(t-x+)(t-x-).
    t, c = sp.symbols("t c")
    xp, xm = sp.symbols("xi_+ xi_-")
    u = sp.Function("u")
    H = sp.Function("H")
    f = u(t) * (t - xp) * (t - xm) + c
    fp = sp.diff(f, t)
    fp_xp, fp_xm = fp.subs(t, xp), fp.subs(t, xm)
    assert sp.simplify(fp_xp - u(xp) * (xp - xm)) == 0
    assert sp.simplify(fp_xm - u(xm) * (xm - xp)) == 0
    lhs = H(xp) / fp_xp + H(xm) / fp_xm
    rhs = (H(xp) / u(xp) - H(xm) / u(xm)) / (xp - xm)
    assert sp.simplify(lhs - rhs) == 0
    return "C2 omit-one divided difference: H/f'(x+)+H/f'(x-) = [H/u(x+)-H/u(x-)]/(x+-x-)"


def check_Q0_and_betaH_symbolic():
    # Lemma 19 (lem:weighted-divdiff), eq:weighted-beta + eq:weighted-critical (the algebra):
    #   Phi_n'(0), Q_n(0) = -Phi_n'(0)/(kappa p_c) = H(tau,pc)(n+beta_H)/(kappa p_c tau^{N_n+1}),
    #   beta_H = alpha - tau psi''(0) - tau H_t(tau,pc)/H(tau,pc).
    w, n, alpha = sp.symbols("w n alpha")
    tau, kappa, pc = sp.symbols("tau kappa p_c", positive=True)
    psi2 = sp.symbols("psi2")                   # psi''(0), free
    Hval, Ht = sp.symbols("H0 H_t")         # H(tau,pc), H_t(tau,pc)
    Nn = n + alpha
    psiw = tau + w + psi2 * w ** 2 / 2          # psi(w) to O(w^2), psi(0)=tau, psi'(0)=1
    psipw = sp.diff(psiw, w)
    # p(w) = 1/(pc^-1 - kappa w^2): p'(0)=0, so H p-derivative is O(w^2) and drops at first order
    Hcomp = Hval + Ht * (psiw - tau)
    Phi = psipw * psiw ** (-Nn) * Hcomp
    Phip0 = sp.simplify(sp.diff(Phi, w).subs(w, 0))
    expected = tau ** (-Nn) * Hval * (psi2 - Nn / tau + Ht / Hval)
    assert sp.simplify(Phip0 - expected) == 0
    Q0 = -Phip0 / (kappa * pc)              # removable value 2 Phi'(0)/(-2 kappa pc)
    beta_H = alpha - tau * psi2 - tau * Ht / Hval
    Q0_expected = Hval / (kappa * pc * tau ** (Nn + 1)) * (n + beta_H)
    assert sp.simplify(Q0 - Q0_expected) == 0
    return "eq:weighted-critical/beta: Q_n(0)=H(tau,pc)(n+beta_H)/(kappa p_c tau^{N_n+1})"


# ===========================================================================
# MODEL INFRASTRUCTURE (mpmath)
# ===========================================================================
TOL = mp.mpf(10) ** (-25)


def critical_data(a):
    """f = phi_a(t) = 0F1(;a;-t); a=1/2 -> cos(2 sqrt t), a=1 -> J_0(2 sqrt t)."""
    a = mp.mpf(a)
    tau = mp.besseljzero(a, 1) ** 2 / 4
    m = mp.hyp0f1(a, -tau)
    assert abs(mp.diff(lambda t: mp.hyp0f1(a, -t), tau)) < TOL          # f'(tau)=0
    # derivative recursion at tau from t f'' + a f' + f = 0 (f'(tau)=0):
    #   D_{k+2} = -[(k+a) D_{k+1} + D_k]/tau,  D_0=m, D_1=0.
    D = [m, mp.mpf(0)]
    for k in range(0, 8):
        D.append(-((k + a) * D[k + 1] + D[k]) / tau)
    for k in (2, 3, 4):                                                # cross-check vs direct diff
        assert abs(D[k] - mp.diff(lambda t: mp.hyp0f1(a, -t), tau, k)) < mp.mpf(10) ** (-18)
    assert abs(D[2] - (-m / tau)) < TOL                                # f''(tau) = -m/tau (ODE)
    pc = 1 / (1 - m)
    kappa = D[2] / 2
    return dict(
        a=a, tau=tau, m=m, pc=pc, kappa=kappa, f2=D[2], f3=D[3], D=D,
        C=mp.pi ** 2 * kappa * pc ** 2 * tau ** 2,
        omega=1 / (pc * tau * mp.sqrt(kappa)),
        beta=1 + tau * D[3] / (3 * D[2]),
    )


def make_model(a, name):
    M = critical_data(a)
    M["name"] = name
    a = M["a"]
    M["f"] = lambda t: mp.hyp0f1(a, -t)                                # entire; cos / J_0(2 sqrt t)
    M["fp"] = lambda t: -(1 / a) * mp.hyp0f1(a + 1, -t)                # d/dt 0F1(;a;-t)
    return M


def gseq(a, J):
    """g_j = [t^j] phi_a = (-1)^j / ((a)_j j!)."""
    a = mp.mpf(a)
    return [mp.mpf(1)] + [(-1) ** j / (mp.rf(a, j) * mp.factorial(j)) for j in range(1, J + 1)]


def Bseq(p, n, g):
    """[B_0(p),...,B_n(p)] via B_0=1, B_j = -p sum_{k>=1} g_k B_{j-k}. p may be complex."""
    B = [mp.mpf(1)]
    for j in range(1, n + 1):
        s = mp.mpf(0)
        for k in range(1, j + 1):
            s += g[k] * B[j - k]
        B.append(-p * s)
    return B


def Bn(p, n, g):
    return Bseq(p, n, g)[n]


def morse_psi(M, w):
    """t = psi(w) near tau with f(psi(w)) = m + kappa w^2; psi(0)=tau, psi'(0)=1."""
    rhs = M["m"] + M["kappa"] * w ** 2
    return mp.findroot(lambda t: M["f"](t) - rhs, M["tau"] + w)        # guess tau+w (psi~tau+w)


def morse_psip(M, t, w):
    """psi'(w) = 2 kappa w / f'(psi(w)) from differentiating f(psi)=m+kappa w^2."""
    return 2 * M["kappa"] * w / M["fp"](t)


def sinc(z):
    return mp.sin(z) / z


def loglog_slope(x1, y1, x2, y2):
    return mp.log(y2 / y1) / mp.log(mp.mpf(x2) / x1)


# ===========================================================================
# NUMERIC CHECKS (mpmath)
# ===========================================================================

def check_constants(M):
    # Definition 15 + Theorem 18 constants; f''(tau)=-m/tau; C via both routes.
    assert M["m"] < 0 and M["pc"] > 0 and M["f2"] > 0                  # edge-admissible signs
    assert abs(M["C"] - mp.pi ** 2 / M["omega"] ** 2) < TOL           # omega^2 C = pi^2
    assert abs(M["C"] - (mp.pi ** 2 / 2) * M["pc"] ** 2 * M["f2"] * M["tau"] ** 2) < TOL
    if M["name"] == "cos":                                            # exact neutral values
        assert abs(M["tau"] - mp.pi ** 2 / 4) < TOL
        assert abs(M["m"] - (-1)) < TOL and abs(M["pc"] - mp.mpf(1) / 2) < TOL
        assert abs(M["beta"] - mp.mpf(1) / 2) < TOL
        assert abs(M["C"] - mp.pi ** 4 / 32) < TOL
        assert abs(M["omega"] - 4 * mp.sqrt(2) / mp.pi) < TOL
    if M["name"] == "bessel":
        assert abs(M["beta"] - mp.mpf(1) / 3) < TOL                   # beta_a=(2-a)/3 at a=1
        assert abs(M["C"] - mp.mpf("3.7074339084492000668")) < mp.mpf(10) ** (-15)
    print("PASS: %-6s constants  tau=%s m=%s p_c=%s C=%s omega=%s beta=%s"
          % (M["name"], mp.nstr(M["tau"], 8), mp.nstr(M["m"], 6), mp.nstr(M["pc"], 6),
             mp.nstr(M["C"], 8), mp.nstr(M["omega"], 8), mp.nstr(M["beta"], 6)))


def check_recurrence_vs_secsq(M):
    # Definition 15 recurrence validated against the exact sec^2 coefficients (cos only):
    #   B_n(1/2) = [t^n] sec^2(sqrt t) = [u^{2n}] sec^2(u).
    if M["name"] != "cos":
        return
    NMAX = 40
    g = gseq(M["a"], NMAX)
    Brec = Bseq(mp.mpf(1) / 2, NMAX, g)
    tc = mp.taylor(lambda u: mp.sec(u) ** 2, 0, 2 * NMAX + 2)
    for n in range(NMAX + 1):
        assert abs(Brec[n] - tc[2 * n]) < TOL
    print("PASS: cos    recurrence B_n(1/2) = [u^{2n}] sec^2(u) exactly (n<=%d)" % NMAX)


def check_isolation(M):
    # Hypothesis 16 (hyp:isolation): argument principle on |t|=R, tau<R, counts zeros of
    # f-m with multiplicity.  Double collision at tau => winding number 2, no other zero inside.
    R = 2 * M["tau"]
    Npts = 600
    total = mp.mpf(0)
    for k in range(Npts):
        th = 2 * mp.pi * k / Npts
        t = mp.mpc(R * mp.cos(th), R * mp.sin(th))
        total += t * M["fp"](t) / (M["f"](t) - M["m"])                # (1/N) sum t f'/(f-m)
    winding = total / Npts
    assert abs(mp.im(winding)) < mp.mpf("1e-8")
    assert abs(mp.re(winding) - 2) < mp.mpf("1e-6"), (M["name"], mp.nstr(winding, 10))
    print("PASS: %-6s isolation  #zeros of f-m in |t|<=%s = %s (double point at tau, R>tau)"
          % (M["name"], mp.nstr(R, 6), mp.nstr(mp.re(winding), 10)))


def poles_near_tau(M, p):
    """The two zeros t_pm of the denominator 1-p+p f(t) near tau (lem:two-pole)."""
    D = lambda t: 1 - p + p * M["f"](t)
    y0 = mp.sqrt(abs((1 / p - 1 / M["pc"]) / M["kappa"])) + mp.mpf("1e-3")
    tp = mp.findroot(D, M["tau"] + mp.mpc(0, 1) * y0)
    tm = mp.findroot(D, M["tau"] - mp.mpc(0, 1) * y0)
    return tp, tm


def check_residue_extraction(M):
    # Lemma 17 (lem:two-pole), eq:residue-extraction:
    #   B_n(p) = sum_pm Res_{t_pm}(-F_p t^{-n-1}) + O(R_0^{-n}),  R_0>tau.
    # Simple pole residue of -1/((1-p+p f) t^{n+1}) at t_0 is -1/(p f'(t_0) t_0^{n+1}).
    p = M["pc"] - mp.mpf("1e-2")                                      # just below p_c: complex poles
    tp, tm = poles_near_tau(M, p)
    assert abs((1 - p + p * M["f"](tp))) < mp.mpf("1e-30")            # genuine denominator zeros
    assert abs(tp - mp.conj(tm)) < mp.mpf("1e-20")                    # conjugate pair
    g = gseq(M["a"], 120)
    ns = [30, 50, 70, 90]
    B = Bseq(p, max(ns), g)
    errs = []
    for n in ns:
        ressum = -1 / (p * M["fp"](tp) * tp ** (n + 1)) - 1 / (p * M["fp"](tm) * tm ** (n + 1))
        assert abs(mp.im(ressum)) < mp.mpf("1e-30")                  # real (conjugate residues)
        errs.append(abs(B[n] - ressum))
    # error decays geometrically with rate = modulus of the next singularity > tau:
    #   err_n ~ R^{-n},  so (err_{n1}/err_{n2})^{1/(n2-n1)} = R > tau.
    rate = (errs[0] / errs[-1]) ** (mp.mpf(1) / (ns[-1] - ns[0]))
    assert all(errs[i + 1] < errs[i] for i in range(len(errs) - 1))  # monotone decay
    assert rate > mp.mpf("1.3") * M["tau"], (M["name"], mp.nstr(rate, 8))
    assert errs[-1] < mp.mpf("1e-8")
    print("PASS: %-6s eq:residue-extraction  B_n(p)=sum Res + O(R_0^-n), rate=%s > tau=%s, err(90)=%.2e"
          % (M["name"], mp.nstr(rate, 8), mp.nstr(M["tau"], 6), float(errs[-1])))


def check_divdiff_morse(M):
    # Theorem 18 (thm:double-pole), eq:divdiff:
    #   B_n(p) = -1/(2 kappa p) (G_n(iy)-G_n(-iy))/(iy) + O(R_0^-n),  G_n(w)=psi'(w)psi(w)^{-n-1}.
    # Cross-check: the Morse poles psi(pm iy) equal the denominator zeros t_pm of lem:two-pole.
    p = M["pc"] - mp.mpf("1e-2")
    eta = 1 / p - 1 / M["pc"]
    y = mp.sqrt(eta / M["kappa"])
    w = mp.mpc(0, y)
    tp, tm = morse_psi(M, w), morse_psi(M, -w)
    tp_den, tm_den = poles_near_tau(M, p)
    assert min(abs(tp - tp_den), abs(tp - tm_den)) < mp.mpf("1e-20") # Morse pole = denominator zero
    g = gseq(M["a"], 120)
    ns = [30, 50, 70, 90]
    B = Bseq(p, max(ns), g)
    errs = []
    for n in ns:
        Gp = morse_psip(M, tp, w) * tp ** (-n - 1)
        Gm = morse_psip(M, tm, -w) * tm ** (-n - 1)
        approx = -1 / (2 * M["kappa"] * p) * (Gp - Gm) / w
        assert abs(mp.im(approx)) < mp.mpf("1e-25")
        errs.append(abs(B[n] - approx))
    rate = (errs[0] / errs[-1]) ** (mp.mpf(1) / (ns[-1] - ns[0]))
    assert all(errs[i + 1] < errs[i] for i in range(len(errs) - 1))
    assert rate > mp.mpf("1.3") * M["tau"]
    assert errs[-1] < mp.mpf("1e-8")
    print("PASS: %-6s eq:divdiff  Morse divided-difference reproduces B_n(p), rate=%s, err(90)=%.2e"
          % (M["name"], mp.nstr(rate, 8), float(errs[-1])))


def check_critical_asymptotic(M):
    # Theorem 18 (thm:double-pole), eq:critical-asymptotic:
    #   B_n(p_c) = 2(n+beta)/(p_c f''(tau) tau^2) tau^{-n} + O(R_1^-n).
    # Equivalently  L_n := B_n(p_c) tau^n (p_c f''(tau) tau^2 / 2) - n -> beta, exp. small error.
    g = gseq(M["a"], 60)
    factor = M["pc"] * M["f2"] * M["tau"] ** 2 / 2
    ns = [20, 30, 40, 50]
    B = Bseq(M["pc"], max(ns), g)
    resid = []
    for n in ns:
        Ln = B[n] * M["tau"] ** n * factor - n
        resid.append(abs(Ln - M["beta"]))
        assert B[n] > 0                                              # B_n(p_c) > 0 (Theorem 18a)
    assert all(resid[i + 1] < resid[i] for i in range(len(resid) - 1))
    assert resid[-1] < mp.mpf("1e-6")
    # cross-check the leading amplitude 2/(p_c f''(tau) tau^2) = A(tau):
    A_tau = 2 / (M["pc"] * M["f2"] * M["tau"] ** 2)
    assert abs((B[50] - A_tau * (50 + M["beta"]) * M["tau"] ** (-50))) < mp.mpf("1e-8") * abs(B[50])
    msg = ("PASS: %-6s eq:critical-asymptotic  B_n(p_c) tau^n / A(tau) - n -> beta=%s (resid(50)=%.2e)"
           % (M["name"], mp.nstr(M["beta"], 6), float(resid[-1])))
    if M["name"] == "cos":                                           # independent exact sec^2 route
        tc = mp.taylor(lambda u: mp.sec(u) ** 2, 0, 2 * 50 + 2)
        for n in ns:
            assert abs(B[n] - tc[2 * n]) < TOL
        msg += " [exact sec^2 route agrees]"
    print(msg)


def check_local_sinc(M):
    # Theorem 18 (thm:double-pole), eq:local-sinc:
    #   B_n(p_c - lambda/n^2)/B_n(p_c) = sinc(pi sqrt(lambda/C)) + O_K(n^-1),  locally uniform in C.
    g = gseq(M["a"], 200)
    lambdas = [mp.mpf("0.5"), mp.mpf("2.0"), mp.mpf("5.0"),
               mp.mpc(1, 1), mp.mpc(0, 2)]                           # real and complex lambda
    ns = [40, 80, 160]
    worst = mp.mpf(0)
    for lam in lambdas:
        target = sinc(mp.pi * mp.sqrt(lam / M["C"]))            # paper form
        assert abs(target - sinc(M["omega"] * mp.sqrt(lam))) < TOL   # independent route
        errs = []
        for n in ns:
            Bpc = Bseq(M["pc"], n, g)
            Bp = Bn(M["pc"] - lam / n ** 2, n, g)
            errs.append(abs(Bp / Bpc[n] - target))
        assert all(errs[i + 1] < errs[i] for i in range(len(errs) - 1))
        slope = loglog_slope(ns[0], errs[0], ns[-1], errs[-1])       # O(1/n) => slope ~ -1
        assert slope < mp.mpf("-0.8"), (M["name"], lam, mp.nstr(slope, 5))
        assert errs[-1] < mp.mpf("2e-2")
        worst = max(worst, errs[-1])
    print("PASS: %-6s eq:local-sinc  ratio -> sinc(pi sqrt(lambda/C)), slope~-1, worst err(160)=%.2e"
          % (M["name"], float(worst)))


# --- weighted model (Lemma 19) --------------------------------------------
# Concrete analytic weight H(t,p) = 1 + a1(t-tau) + a2(t-tau)^2 + b1(p-p_c):
#   real coefficients in t (conjugation symmetry), H(tau,p_c)=1, H_t(tau,p_c)=a1.
A1, A2, B1 = mp.mpf(1) / 10, mp.mpf(1) / 20, mp.mpf(3) / 10


def Hfun(M, t, p):
    return 1 + A1 * (t - M["tau"]) + A2 * (t - M["tau"]) ** 2 + B1 * (p - M["pc"])


def pofw(M, w):
    return 1 / (1 / M["pc"] - M["kappa"] * w ** 2)


def beta_H(M, alpha):
    # eq:weighted-beta: beta_H = alpha + tau f'''/(3 f'') - tau H_t/H  (H_t/H = A1/1 = A1).
    return alpha + M["tau"] * M["f3"] / (3 * M["f2"]) - M["tau"] * A1


def Phi_weighted(M, w, n, alpha):
    t = morse_psi(M, w)
    return morse_psip(M, t, w) * t ** (-(n + alpha)) * Hfun(M, t, pofw(M, w))


def Q_weighted(M, w, n, alpha):
    return -1 / (2 * M["kappa"] * pofw(M, w)) * (Phi_weighted(M, w, n, alpha)
                                                 - Phi_weighted(M, -w, n, alpha)) / w


def check_weighted_critical(M):
    # Lemma 19 (lem:weighted-divdiff), eq:weighted-critical:
    #   Q_n(0) = H(tau,p_c)(n+beta_H)/(kappa p_c tau^{N_n+1}),  N_n=n+alpha.
    # Q_n(0) evaluated by a finite central divided difference (independent of the closed form).
    w0 = mp.mpf(10) ** (-6)
    for alpha in (1, 2):
        bH = beta_H(M, alpha)
        for n in (20, 40):
            Q0_num = -1 / (2 * M["kappa"] * pofw(M, w0)) * (
                Phi_weighted(M, w0, n, alpha) - Phi_weighted(M, -w0, n, alpha)) / w0
            Q0_closed = Hfun(M, M["tau"], M["pc"]) * (n + bH) / (
                M["kappa"] * M["pc"] * M["tau"] ** (n + alpha + 1))
            assert abs(Q0_num / Q0_closed - 1) < mp.mpf("1e-8"), (M["name"], alpha, n)
    print("PASS: %-6s eq:weighted-critical  Q_n(0)=H(tau,p_c)(n+beta_H)/(kappa p_c tau^{N_n+1})"
          % M["name"])


def check_weighted_sinc(M):
    # Lemma 19 (lem:weighted-divdiff), eq:weighted-sinc:
    #   Q_n(w_n(lambda))/Q_n(0) = sinc(pi sqrt(lambda/C)) + O_K(n^-1).
    # w_n(lambda): p(w)=p_c-lambda/n^2 => kappa w^2 = -(1/p-1/p_c), w = i sqrt(eta/kappa).
    alpha = 1
    w0 = mp.mpf(10) ** (-6)
    lambdas = [mp.mpf("0.5"), mp.mpf("2.0"), mp.mpc(1, 1)]
    ns = [40, 80, 160]
    worst = mp.mpf(0)
    for lam in lambdas:
        target = sinc(mp.pi * mp.sqrt(lam / M["C"]))            # paper form
        assert abs(target - sinc(M["omega"] * mp.sqrt(lam))) < TOL   # independent route
        errs = []
        for n in ns:
            p = M["pc"] - lam / n ** 2
            eta = 1 / p - 1 / M["pc"]
            w = mp.sqrt(-eta / M["kappa"])                           # w_n(lambda), w^2 = -eta/kappa
            Q0 = -1 / (2 * M["kappa"] * pofw(M, w0)) * (
                Phi_weighted(M, w0, n, alpha) - Phi_weighted(M, -w0, n, alpha)) / w0
            errs.append(abs(Q_weighted(M, w, n, alpha) / Q0 - target))
        assert all(errs[i + 1] < errs[i] for i in range(len(errs) - 1))
        slope = loglog_slope(ns[0], errs[0], ns[-1], errs[-1])       # O(1/n) => slope ~ -1
        assert slope < mp.mpf("-0.8"), (M["name"], lam, mp.nstr(slope, 5))
        assert errs[-1] < mp.mpf("2e-2")
        worst = max(worst, errs[-1])
    print("PASS: %-6s eq:weighted-sinc  Q_n(w_n)/Q_n(0) = sinc(pi sqrt(lambda/C))+O(n^-1), slope~-1, worst err(160)=%.2e"
          % (M["name"], float(worst)))


def check_weighted_zero(M):
    # Lemma 19 (lem:weighted-divdiff), eq:weighted-zero:
    #   y_{n,j} = j pi tau/(n+beta_H) + O_j(n^-3),
    #   p_c - p(i y_{n,j}) = j^2 pi^2 kappa p_c^2 tau^2/(n+beta_H)^2 + O_j(n^-4).
    # Q_n(iy) is real; its zeros are the zeros of Im Phi_n(iy).
    alpha = 1
    bH = beta_H(M, alpha)

    def imphi(n, y):
        return mp.im(Phi_weighted(M, mp.mpc(0, y), n, alpha))

    def jth_zero(n, j):
        spacing = mp.pi * M["tau"] / (n + bH)
        pred = j * spacing
        lo, hi = pred - mp.mpf("0.4") * spacing, pred + mp.mpf("0.4") * spacing
        assert mp.sign(imphi(n, lo)) != mp.sign(imphi(n, hi)), (M["name"], n, j)
        return mp.findroot(lambda y: imphi(n, y), (lo, hi), solver="bisect", maxsteps=200)

    ns = [40, 80, 160]
    for j in (1, 2):
        res_y, res_p = [], []                                        # absolute residuals vs the laws
        for n in ns:
            y = jth_zero(n, j)
            y_pred = j * mp.pi * M["tau"] / (n + bH)
            p_gap = M["pc"] - pofw(M, mp.mpc(0, y))
            p_pred = j ** 2 * mp.pi ** 2 * M["kappa"] * M["pc"] ** 2 * M["tau"] ** 2 / (n + bH) ** 2
            res_y.append(abs(y - y_pred))
            res_p.append(abs(p_gap - p_pred))
        # y_{n,j} - j pi tau/(n+beta_H) = O_j(n^-3); p-gap residual = O_j(n^-4).
        sy = loglog_slope(ns[0], res_y[0], ns[-1], res_y[-1])
        sp_ = loglog_slope(ns[0], res_p[0], ns[-1], res_p[-1])
        assert all(res_y[i + 1] < res_y[i] for i in range(len(ns) - 1))
        assert all(res_p[i + 1] < res_p[i] for i in range(len(ns) - 1))
        assert sy < mp.mpf("-2.7"), (M["name"], j, "y-slope", mp.nstr(sy, 4))
        assert sp_ < mp.mpf("-3.5"), (M["name"], j, "p-slope", mp.nstr(sp_, 4))
    print("PASS: %-6s eq:weighted-zero  y_{n,j}=j pi tau/(n+beta_H)+O(n^-3) [slope~-3], p-gap+O(n^-4) [slope~-4]"
          % M["name"])


def check_remark_local_zeros(M):
    # End-of-section remark: for H=1, alpha=1 the local zeros are the coefficient roots of B_n,
    # p_c - sigma_{n,j} = j^2 C/(n+beta)^2 + O_j(n^-4).  The Morse zero p_c-p(iy_{n,j}) must match
    # the actual jth largest root of B_n(p) (independent recurrence route).
    if M["name"] != "cos":
        return
    n = 80
    g = gseq(M["a"], n)
    bH = M["beta"]                                                   # H=1, alpha=1 => beta_H=beta

    def imphi(y):
        w = mp.mpc(0, y)
        t = morse_psi(M, w)
        return mp.im(morse_psip(M, t, w) * t ** (-(n + 1)))           # Phi_n, H=1, alpha=1

    def Bn_root_near(pred):
        # bracket a sign change of p -> B_n(p) around the prediction and bisect
        step = M["C"] / (4 * n ** 2)
        hi, flo = pred + 4 * step, None
        lo = pred - 4 * step
        fhi = Bn(hi, n, g)
        for _ in range(40):
            flo = Bn(lo, n, g)
            if mp.sign(flo) != mp.sign(fhi):
                break
            hi, fhi = lo, flo
            lo -= step
        assert mp.sign(flo) != mp.sign(fhi)
        return mp.findroot(lambda p: Bn(p, n, g), (lo, hi), solver="bisect", maxsteps=200)

    for j in (1, 2):
        spacing = mp.pi * M["tau"] / (n + bH)
        y = mp.findroot(imphi, (j * spacing - mp.mpf("0.4") * spacing,
                                j * spacing + mp.mpf("0.4") * spacing), solver="bisect", maxsteps=200)
        p_morse = pofw(M, mp.mpc(0, y))                             # p(i y_{n,j}) from the local model
        rho = Bn_root_near(M["pc"] - j ** 2 * M["C"] / (n + bH) ** 2)
        assert abs(p_morse - rho) < mp.mpf("1e-6"), (j, mp.nstr(p_morse, 12), mp.nstr(rho, 12))
    print("PASS: cos    remark  local Morse zeros p(i y_{n,j}) = coefficient roots sigma_{n,j} of B_n (n=80)")


# --- the pure model as the (H,alpha)=(1,1) specialization --------------------
# Theorem 18 (thm:double-pole) is a statement about the coefficients B_n(p);
# Lemma 19 (lem:weighted-divdiff) is a statement about the explicit divided
# difference Q_n.  The bridge is eq:divdiff, B_n(p) = Q_n(i y(p)) + O(R_0^{-n})
# at H == 1, alpha = 1.  This check pins that bridge and the two consequences:
#   (a) eq:weighted-critical at (1,1) IS eq:critical-asymptotic's amplitude;
#   (b) the ratio B_n(p_c-lam/n^2)/B_n(p_c) equals Q_n(w_n)/Q_n(0) up to an
#       exponentially small error, so eq:weighted-sinc transfers to eq:local-sinc.

def Phi_pure(M, w, n):
    t = morse_psi(M, w)
    return morse_psip(M, t, w) * t ** (-(n + 1))                        # H == 1, alpha = 1


def Q_pure(M, w, n):
    return -1 / (2 * M["kappa"] * pofw(M, w)) * (Phi_pure(M, w, n)
                                                 - Phi_pure(M, -w, n)) / w


def check_pure_is_weighted_specialization(M):
    w0 = mp.mpf(10) ** (-6)
    g = gseq(M["a"], 200)
    worst_amp, worst_ratio = mp.mpf(0), mp.mpf(0)
    # (a) Q_n(0) (finite central difference, w0 as in check_weighted_critical) vs the
    #     closed amplitude of eq:critical-asymptotic = eq:weighted-critical at (1,1).
    for n in (20, 40):
        Q0 = Q_pure(M, w0, n)
        amp = (n + M["beta"]) / (M["kappa"] * M["pc"] * M["tau"] ** (n + 2))
        rel = abs(Q0 - amp) / abs(amp)
        assert rel < mp.mpf("1e-8"), (M["name"], n, mp.nstr(rel, 5))
        worst_amp = max(worst_amp, rel)
    for n in (40, 80):
        Q0 = Q_pure(M, w0, n)
        # B_n(p_c) - Q_n(0) is exponentially small relative to Q_n(0).
        Bpc = Bseq(M["pc"], n, g)[n]
        assert abs(Bpc - Q0) / abs(Q0) < mp.mpf("1e-8"), (M["name"], n)
        # (b) the ratio transfers: Q_n(w_n)/Q_n(0) vs B_n(p)/B_n(p_c).
        for lam in (mp.mpf("0.5"), mp.mpf("2.0"), mp.mpc(1, 1)):
            p = M["pc"] - lam / n ** 2
            y = mp.sqrt((1 / p - 1 / M["pc"]) / M["kappa"])           # y(p) of eq:divdiff
            r_Q = Q_pure(M, 1j * y, n) / Q0
            r_B = Bn(p, n, g) / Bpc
            assert abs(r_Q - r_B) < mp.mpf("1e-8"), (M["name"], n, lam, mp.nstr(abs(r_Q - r_B), 5))
            worst_ratio = max(worst_ratio, abs(r_Q - r_B))
    print("PASS: %-6s pure=weighted(1,1)  Q_n(0)=eq:critical-asymptotic amp (rel<%.1e), "
          "Q_n(w_n)/Q_n(0)=B_n ratio (err<%.1e)"
          % (M["name"], float(worst_amp), float(worst_ratio)))


# ===========================================================================
# RUN
# ===========================================================================
if __name__ == "__main__":
    for fn in (check_omega_C_symbolic, check_A_factor_symbolic, check_psipp_reversion_symbolic,
               check_C2_divided_difference_symbolic, check_Q0_and_betaH_symbolic):
        print("PASS(symbolic): " + fn())

    models = [make_model(mp.mpf(1) / 2, "cos"), make_model(1, "bessel")]
    for M in models:
        check_constants(M)
        check_recurrence_vs_secsq(M)
        check_isolation(M)
        check_residue_extraction(M)
        check_divdiff_morse(M)
        check_critical_asymptotic(M)
        check_local_sinc(M)
        check_weighted_critical(M)
        check_weighted_sinc(M)
        check_weighted_zero(M)
        check_pure_is_weighted_specialization(M)
        check_remark_local_zeros(M)

    print("ALL PASS")
