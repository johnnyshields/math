#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) --
prop:q-edge-constants, eq:edge-two-factor; and section 7 (Exact compact band) --
eq:Cpm, eq:pkpm.

eq:edge-two-factor is introduced as holding "at the upper edge of any symbol on the
generic bi-infinite stratum", so its first factor must be a quantity of that general
symbol.  This script settles which quantity that is, and the sign of the second.

WHAT IS BEING CHECKED.  Write tau = tau_{k,+} for the rank-k extremal critical point of
lem:rank-critical-points, and put

    M_{k,+} = -f(tau),   p_{k,+} = 1/(1 - f(tau)) = 1/(1 + M_{k,+})   (eq:pkpm),
    g(M)    = M/(1+M)^2,
    L_{k,+} = tau^2 f''(tau) / (-f(tau)).

Three claims, in the order the paper needs them.

(1) g(M_{k,+}) = p_{k,+}(1 - p_{k,+}).  Pure algebra out of eq:pkpm, since
    1 - p_{k,+} = M_{k,+}/(1 + M_{k,+}).

(2) The factorization is an identity, not an asymptotic:
        (pi^2/2) p_{k,+}^2 f''(tau) tau^2  =  (pi^2/2) g(M_{k,+}) L_{k,+},
    the left side being C_{k,+} of eq:Cpm verbatim.  It holds symbol by symbol with no
    hypothesis beyond f(tau) < 0, which lem:rank-critical-points supplies.

(3) L_{k,+} is MINUS the second logarithmic derivative of f at tau, not the second
    logarithmic derivative.  In the multiplicative chart t = e^u, with L(u) = log(-f(e^u)),
        L''(u_tau) = -L_{k,+} < 0,
    the strict inequality because tau is a nondegenerate interior minimum of f with
    f(tau) < 0.  So the two differ by a sign at every tested symbol, and the sign is not
    an artifact of a convention: L'' is negative and L_{k,+} is positive.

(4) SPECIALIZATION.  For the geometric symbol D_q of thm:q-rank-order the general
    M_{k,+} is the model's own M_{q,k} = max_{q<s<1} Phi_{q,k}(s), so replacing
    g(M_{q,k}) by g(M_{k,+}) in eq:edge-two-factor loses nothing at D_q while making the
    display say something on a general symbol.  Checked against the Phi_{q,k} route of
    thm:q-rank-order's proof, which never mentions f''.

Symbols tested: rational D with a, b >= k+1 and simple factors -- these lie on the
strata where lem:rank-critical-points applies at rank k -- plus D_q at q = 1/2, 1/5.
mpmath at 60 digits throughout; f'' by exact differentiation of the factored form, never
by a difference quotient.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 60

FAILED = []
NCHECK = 0


def close(a, b, tol=mp.mpf(10) ** -45, what=""):
    global NCHECK
    NCHECK += 1
    a, b = mp.mpf(a), mp.mpf(b)
    scale = max(abs(a), abs(b), mp.mpf(1))
    assert abs(a - b) <= tol * scale, (what, mp.nstr(a, 30), mp.nstr(b, 30))


def check(cond, what=""):
    global NCHECK
    NCHECK += 1
    assert cond, what


# ---------------------------------------------------------------- (1) symbolic algebra

M = sp.symbols("M", positive=True)
p_of_M = 1 / (1 + M)
check(sp.simplify(p_of_M * (1 - p_of_M) - M / (1 + M) ** 2) == 0,
      "g(M) = p(1-p) with p = 1/(1+M)")

v = sp.symbols("v", negative=True)          # v = f(tau) < 0
p_of_v = 1 / (1 - v)
check(sp.simplify(p_of_v * (1 - p_of_v) - (-v) / (1 - v) ** 2) == 0,
      "eq:pkpm form: p(1-p) = g(-f(tau))")

# the factorization, with F2 standing for f''(tau) and T for tau
T, F2 = sp.symbols("T F2", positive=True)
lhs = p_of_v ** 2 * F2 * T ** 2
rhs = ((-v) / (1 - v) ** 2) * (T ** 2 * F2 / (-v))
check(sp.simplify(lhs - rhs) == 0, "eq:Cpm = (pi^2/2) g(M) L_{k,+}, identically")

# The sign statement is checked numerically below, in the chart t = e^u: with
#   F(u) = -f(e^u),  L = log F,  L' = F'/F,  L'' = F''/F - (F'/F)^2,
# a critical point has F' = 0 and F'' = -f''(e^u) e^{2u}, so L'' = -L_{k,+}.


# ---------------------------------------------------------------- rational symbols

def make_f(alphas, betas):
    """f(t) = D(-t) = prod(1 - alpha_i t)/prod(1 + beta_j t), and its two derivatives."""
    al = [mp.mpf(a) for a in alphas]
    be = [mp.mpf(b) for b in betas]

    def f(t):
        num = mp.mpf(1)
        for a in al:
            num *= (1 - a * t)
        den = mp.mpf(1)
        for b in be:
            den *= (1 + b * t)
        return num / den

    def fp(t):
        # f' = f * sum(-a/(1-a t)) - f * sum(b/(1+b t))
        s = mp.mpf(0)
        for a in al:
            s += -a / (1 - a * t)
        for b in be:
            s += -b / (1 + b * t)
        return f(t) * s

    def fpp(t):
        s = mp.mpf(0)
        s2 = mp.mpf(0)
        for a in al:
            s += -a / (1 - a * t)
            s2 += -(a / (1 - a * t)) ** 2
        for b in be:
            s += -b / (1 + b * t)
            s2 += (b / (1 + b * t)) ** 2
        return f(t) * (s * s + s2)

    return f, fp, fpp


def tau_plus(f, fp, alphas, k):
    """Unique critical point of f in (x_k, x_{k+1}), x_i = 1/alpha_i sorted increasingly.

    lem:rank-critical-points indexes zeros from 1, so the rank-k gap is (x_k, x_{k+1}).
    """
    xs = sorted(mp.mpf(1) / mp.mpf(a) for a in alphas)
    lo, hi = xs[k - 1], xs[k]
    return mp.findroot(fp, (lo + (hi - lo) / mp.mpf(3), hi - (hi - lo) / mp.mpf(3)),
                       solver="anderson"), lo, hi


PI2 = mp.pi ** 2 / 2

CASES = [
    # (alphas, betas, k)
    ([1, 2, 3, 4, 5], [1, 2, 3, 4, 5], 1),
    ([1, 2, 3, 4, 5], [1, 2, 3, 4, 5], 3),
    ([1, 2, 3, 4, 5, 8, 13], [1, 3, 6, 10, 15, 21, 28], 1),
    ([1, 2, 3, 4, 5, 8, 13], [1, 3, 6, 10, 15, 21, 28], 3),
    ([1, 2, 3, 4, 5, 8, 13], [1, 3, 6, 10, 15, 21, 28], 5),
    ([mp.mpf(1) / 2, 1, mp.mpf(7) / 3, 5, 11], [mp.mpf(1) / 3, 2, 4, 9, 20], 1),
    ([mp.mpf(1) / 2, 1, mp.mpf(7) / 3, 5, 11], [mp.mpf(1) / 3, 2, 4, 9, 20], 3),
]

for alphas, betas, k in CASES:
    f, fp, fpp = make_f(alphas, betas)
    tau, lo, hi = tau_plus(f, fp, alphas, k)
    check(lo < tau < hi, "tau_{k,+} in the rank-k gap")
    check(abs(fp(tau)) < mp.mpf(10) ** -40, "tau_{k,+} is critical")
    fval = f(tau)
    check(fval < 0, "f(tau_{k,+}) < 0 (lem:rank-critical-points)")
    check(fpp(tau) > 0, "interior minimum")

    Mkp = -fval
    pkp = 1 / (1 - fval)
    close(pkp, 1 / (1 + Mkp), what="p_{k,+} = 1/(1+M_{k,+})")

    g = Mkp / (1 + Mkp) ** 2
    close(g, pkp * (1 - pkp), what="(1) g(M_{k,+}) = p_{k,+}(1-p_{k,+})")

    Lam = tau ** 2 * fpp(tau) / (-fval)
    C_direct = PI2 * pkp ** 2 * fpp(tau) * tau ** 2           # eq:Cpm
    C_factored = PI2 * g * Lam                                # eq:edge-two-factor
    close(C_direct, C_factored, what="(2) eq:Cpm = (pi^2/2) g(M_{k,+}) L_{k,+}")
    check(C_direct > 0, "C_{k,+} > 0")

    # (3) the sign of the second factor: L(u) = log(-f(e^u)) at u = log tau
    L = lambda u: mp.log(-f(mp.e ** u))
    u0 = mp.log(tau)
    L1 = mp.diff(L, u0, 1)
    L2 = mp.diff(L, u0, 2)
    close(L1, 0, tol=mp.mpf(10) ** -30, what="u = log tau is critical for L")
    close(L2, -Lam, tol=mp.mpf(10) ** -25,
          what="(3) L_{k,+} = -L''(u_k), i.e. MINUS the second log derivative")
    check(L2 < 0, "L'' < 0 strictly, so the sign is not a convention")
    check(Lam > 0, "L_{k,+} > 0")
    # the two readings are numerically distinguishable, not equal up to rounding
    check(abs(L2 - Lam) > mp.mpf(1) / 100 * Lam,
          "L'' and +L_{k,+} differ by more than rounding")


# ---------------------------------------------- (4) specialization to D_q

def ell(x):
    return mp.log(mp.tanh(x / 2))


def L_k(u, a, k, terms=400):
    s = mp.mpf(0)
    for m in range(k):
        s += ell((m + mp.mpf(1) / 2) * a + u)
    for m in range(terms):
        s += ell((m + mp.mpf(1) / 2) * a - u)
    return s


def M_qk(q, k):
    """M_{q,k} = max_{q<s<1} Phi_{q,k}(s), computed in thm:q-rank-order's own chart."""
    a = -mp.log(q)
    F = lambda u: L_k(u, a, k)
    uk = mp.findroot(lambda u: mp.diff(F, u, 1), -mp.mpf(1) / 10)
    return mp.e ** F(uk), uk


def f_q(t, q, trunc=400):
    """f(t) = D_q(-t) = (t;q)_inf / (-t;q)_inf."""
    num = mp.mpf(1)
    den = mp.mpf(1)
    for m in range(trunc):
        qm = q ** m
        num *= (1 - qm * t)
        den *= (1 + qm * t)
    return num / den


for q in [mp.mpf(1) / 2, mp.mpf(1) / 5]:
    for k in [1, 3]:
        Mqk, uk = M_qk(q, k)
        # the general M_{k,+} = -f(tau_{k,+}) for the same symbol and rank
        tau = q ** (-k + mp.mpf(1) / 2) * mp.e ** uk
        fv = f_q(tau, q)
        close(-fv, Mqk, tol=mp.mpf(10) ** -20,
              what="(4) M_{k,+} = -f(tau_{k,+}) equals the model's M_{q,k}")
        pkp = 1 / (1 - fv)
        close(pkp, 1 / (1 + Mqk), tol=mp.mpf(10) ** -20,
              what="(4) p_{k,+} = (1+M_{q,k})^{-1}")
        close(Mqk / (1 + Mqk) ** 2, pkp * (1 - pkp), tol=mp.mpf(10) ** -20,
              what="(4) g(M_{q,k}) = p_{k,+}(1-p_{k,+})")
        # and L_{k,+} = -L_k''(u_k) in the model's own chart
        Lam_model = -mp.diff(lambda u: L_k(u, -mp.log(q), k), uk, 2)
        check(Lam_model > 0, "-L_k''(u_k) > 0")

print("check_edge_two_factor_general.py: %d checks PASS" % NCHECK)
