#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) --
subsec:operators-q, prop:q-edge-constants.

prop:q-edge-constants factors the upper edge constant of the geometric symbol D_q as

    C_{k,+} = (pi^2/2) g(M_{k,+}) * L_{k,+},        g(M) = M/(1+M)^2,

with M_{k,+} = -f(tau_{k,+}), which for D_q is M_{q,k}; g(M_{k,+}) = p_{k,+}(1 - p_{k,+})
is the spectral factor and L_{k,+} =
-L_k''(u_k) the inverse-geometry factor, and records that the two carry opposite
first-order coefficients in mu_k.  This script settles which of the two is monotone
in the rank.

    (A)  g(M_{q,k}) is STRICTLY DECREASING in k at every q.
         M_{q,k} = max_{q<s<1} Phi_{q,k}(s) is strictly decreasing in k
         (thm:q-rank-order), self-duality of D_q puts p_{k,+} > 1/2 hence
         M_{q,k} < 1, and g'(M) = (1-M)/(1+M)^3 > 0 there.  So the first factor
         inherits the strict monotonicity of the band endpoint.

    (B)  -L_k''(u_k) is NOT monotone in k: at q = 1/2 it falls from k=1 to k=3 and
         rises thereafter.

Both are checked against the definitions of thm:q-rank-order's proof, with

    a = -log q,  A_m = (m+1/2) a,  ell(x) = log tanh(x/2),
    L_k(u) = sum_{m<k} ell(A_m+u) + sum_{m>=0} ell(A_m-u),
    M_{q,k} = exp L_k(u_k),  L_k'(u_k) = 0.

The four closed forms of A_q in eq:q-Aq, the value of q* in eq:q-star, the theta
identity eq:q-star-theta and the rate eq:q-edge-rate are checked as well, since the
factorization is read through them.
"""

import mpmath as mp

mp.mp.dps = 30
HALF = mp.mpf(1) / 2


def ell(x):
    return mp.log(mp.tanh(x / 2))


def L_k(u, k, q, N=600):
    a = -mp.log(q)
    return (mp.fsum([ell((m + HALF) * a + u) for m in range(k)])
            + mp.fsum([ell((m + HALF) * a - u) for m in range(N)]))


def u_k(k, q):
    a = -mp.log(q)
    return mp.findroot(lambda u: mp.diff(lambda t: L_k(t, k, q), u),
                       (-HALF * a * mp.mpf('0.999'), mp.mpf(0)),
                       solver='bisect', tol=mp.mpf(10) ** -24)


def factors(k, q):
    """(g(M_{q,k}), -L_k''(u_k), M_{q,k}) at rank k."""
    u = u_k(k, q)
    M = mp.exp(L_k(u, k, q))
    return M / (1 + M) ** 2, -mp.diff(lambda t: L_k(t, k, q), u, 2), M


def M_q(q, N=600):
    return mp.fprod([((1 - q ** (m + HALF)) / (1 + q ** (m + HALF))) ** 2
                     for m in range(N)])


def A_q_lambert(q, J=1500):
    return 4 * mp.fsum([(2 * j + 1) * q ** (j + HALF) / (1 - q ** (2 * j + 1))
                        for j in range(J)])


def A_q_second_derivative(q, N=600):
    a = -mp.log(q)
    # ell(x) = log tanh(x/2) has ell'(x) = 1/sinh x and ell''(x) = -cosh x/sinh^2 x
    return 2 * mp.fsum([mp.cosh((m + HALF) * a) / mp.sinh((m + HALF) * a) ** 2
                        for m in range(N)])


def A_q_log_derivative(q):
    return -2 * q * mp.diff(lambda t: mp.log(M_q(t)), q)


def A_q_theta(q):
    return mp.jtheta(2, 0, mp.sqrt(q)) ** 4 / 4


def E_q(q):
    M = M_q(q)
    return A_q_theta(q) * (1 - M) / (1 + M)


RANKS = [1, 3, 5, 7, 9]
QS = ['0.005', '0.02', '0.05', '0.089801885', '0.2', '0.35', '0.5', '0.7', '0.9']

print("(A) spectral factor g(M_{q,k}) = p_{k,+}(1-p_{k,+})")
for qs in QS:
    q = mp.mpf(qs)
    gs, Ms = [], []
    for k in RANKS:
        g, _, M = factors(k, q)
        gs.append(g)
        Ms.append(M)
    assert all(M < 1 for M in Ms), f"M_{{q,k}} >= 1 at q={qs}"
    assert all(Ms[i] > Ms[i + 1] for i in range(len(Ms) - 1)), \
        f"M_{{q,k}} not strictly decreasing at q={qs}"
    assert all(gs[i] > gs[i + 1] for i in range(len(gs) - 1)), \
        f"g(M_{{q,k}}) not strictly decreasing at q={qs}"
    print(f"    q={qs:12s} strictly decreasing over k={RANKS}"
          f"   g={mp.nstr(gs[0], 8)} -> {mp.nstr(gs[-1], 8)}")

print("(B) inverse-geometry factor -L_k''(u_k) is not monotone in k")
q = mp.mpf('0.5')
Ls = [factors(k, q)[1] for k in RANKS]
print("    q=1/2  " + "  ".join(f"k={k}: {mp.nstr(v, 12)}" for k, v in zip(RANKS, Ls)))
assert Ls[0] > Ls[1], "no fall from k=1 to k=3 at q=1/2"
assert all(Ls[i] < Ls[i + 1] for i in range(1, len(Ls) - 1)), \
    "no subsequent rise at q=1/2"
print("    falls k=1 -> k=3, rises thereafter: not monotone")

print("(C) the four forms of A_q in eq:q-Aq agree")
for qs in ['0.1', '0.3', '0.5', '0.8']:
    q = mp.mpf(qs)
    vals = [A_q_second_derivative(q), A_q_lambert(q),
            A_q_log_derivative(q), A_q_theta(q)]
    # the log-derivative form is a numerical derivative, so it is held to a
    # looser relative tolerance than the three closed forms
    tols = [mp.mpf(10) ** -22, mp.mpf(10) ** -10, mp.mpf(10) ** -22]
    for v, tol in zip(vals[1:], tols):
        assert abs(v - vals[0]) < tol * abs(vals[0]), \
            f"A_q forms disagree at q={qs}: residual {mp.nstr(v - vals[0], 5)}"
    print(f"    q={qs:5s} A_q={mp.nstr(vals[0], 20)}")

print("(D) q* of eq:q-star and the theta identity eq:q-star-theta")
q_star = mp.findroot(lambda t: E_q(t) - 1, mp.mpf('0.09'))
q_argmax = mp.findroot(
    lambda t: mp.diff(lambda r: mp.sqrt(r) * M_q(r) / (1 + M_q(r)) ** 2, t),
    mp.mpf('0.09'))
q_theta = mp.findroot(
    lambda t: mp.jtheta(2, 0, mp.sqrt(t)) ** 4 * mp.jtheta(2, 0, t ** 2)
    - 4 * mp.jtheta(3, 0, t ** 2), mp.mpf('0.09'))
assert abs(q_star - q_argmax) < mp.mpf(10) ** -20
assert abs(q_star - q_theta) < mp.mpf(10) ** -20
assert mp.nstr(q_star, 18).startswith('0.08980188506482182'[:18])
print(f"    E_q=1 root, argmax of sqrt(q)p_q(1-p_q), theta root all equal "
      f"{mp.nstr(q_star, 20)}")

print("(E) the rate eq:q-edge-rate")
q = mp.mpf('0.3')
C_inf = mp.pi ** 2 / 2 * A_q_theta(q) * M_q(q) / (1 + M_q(q)) ** 2
for k in [5, 7, 9]:
    g, L2, _ = factors(k, q)
    C_k = mp.pi ** 2 / 2 * g * L2
    pred = (mp.pi ** 2 * M_q(q) / (1 + M_q(q)) ** 2 / (1 - q)
            * (E_q(q) - 1) * q ** (k + HALF))
    ratio = (C_k - C_inf) / pred
    assert abs(ratio - 1) < mp.mpf('0.01'), f"rate off at k={k}"
    print(f"    k={k}  (C_k - C_inf)/predicted = {mp.nstr(ratio, 12)}")

print("ALL PASS")
