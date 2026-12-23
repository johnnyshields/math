#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) --
cor:q-edge-staircase and its proof, prop:q-edge-constants, eq:q-edge-rate,
rem:q-edge-P2.

WHAT IS BEING SETTLED.  The first display in the proof of cor:q-edge-staircase reads

    C_{k+2,+} - C_{k,+}
      = -C_inf (1-q^2) mu_k [ P_1 + (P_2 + P_1^2/2)(1+q^2) mu_k ] + REMAINDER,

and the question is the order of the remainder in mu_k.  Two independent routes agree
that it is mu_k^3 and not mu_k^4.

ROUTE 1, SYMBOLIC.  Everything the display uses is
    C_{k,+}/C_inf = E(mu_k),   E(mu) = exp(P_1 mu + P_2 mu^2 + P_3 mu^3 + ...),
    mu_{k+2} = q^2 mu_k,
so the difference is E(q^2 mu) - E(mu).  Writing c_1 = P_1, c_2 = P_2 + P_1^2/2,
c_3 = P_3 + P_1 P_2 + P_1^3/6 for the Taylor coefficients of E,

    E(q^2 mu) - E(mu)
      = -(1-q^2) mu [ c_1 + c_2 (1+q^2) mu + c_3 (1+q^2+q^4) mu^2 + O(mu^3) ],

because 1 - q^{2j} = (1-q^2)(1 + q^2 + ... + q^{2j-2}).  The bracket's own next term is
therefore O(mu^2), and the whole remainder is O(mu^3).  The mu^3 coefficient is
-(1-q^2)(1+q^2+q^4) c_3, which does not vanish identically, so O(mu^4) is false.

At q = q^*, where P_1 = 0, c_3 collapses to P_3 and the cubic contribution is exactly
-P_3 (1-q^2)(1+q^2+q^4) mu_k^3.  Away from q^* it does not: c_3 carries P_1 P_2 and
P_1^3/6 as well, so attributing the cubic term to P_3 alone is a statement about q^*
only.  Both facts are asserted below.

ROUTE 2, NUMERICAL, on the model itself.  For D_q of thm:q-rank-order the edge constant
    C_{k,+} = (pi^2/2) M_{q,k} (-L_k''(u_k)) / (1 + M_{q,k})^2
is computed from L_k directly (no expansion), with

    L_k(u) = sum_{m<k} ell(A_m+u) + sum_{m>=0} ell(A_m-u),  ell(x) = log tanh(x/2),
    A_m = (m+1/2) a,  q = e^{-a},  u_k = argmax L_k,  M_{q,k} = exp L_k(u_k).

The residual
    R_k = (C_{k+2,+} - C_{k,+}) + C_inf (1-q^2) mu_k [P_1 + (P_2+P_1^2/2)(1+q^2) mu_k]
is then measured over a range of odd k, with P_1 = E_q - 1 and P_2 the closed form of
rem:q-edge-P2, and A_q, A_q^(4) built from their defining series rather than their theta
forms.  The observed law is |R_k| ~ const * mu_k^3: the log-log slope of R_k against
mu_k converges to 3, and R_k/mu_k^3 converges to a NONZERO constant while R_k/mu_k^4
diverges.  That refutes O(mu_k^4) at the tested q and confirms O(mu_k^3).

The conclusion cor:q-edge-staircase draws is unaffected, which is also asserted:
R_k / (C_inf r_k^2) -> 0, since mu_k^3/r_k^2 = O(r_k).

mpmath at 120 digits; the differencing C_{k+2,+} - C_{k,+} is exponentially small in k
and float64 would resolve none of it.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 120

NCHECK = 0


def check(cond, what=""):
    global NCHECK
    NCHECK += 1
    assert cond, what


def close(a, b, tol, what=""):
    global NCHECK
    NCHECK += 1
    a, b = mp.mpf(a), mp.mpf(b)
    scale = max(abs(a), abs(b), mp.mpf(1))
    assert abs(a - b) <= tol * scale, (what, mp.nstr(a, 40), mp.nstr(b, 40))


# ============================================================ ROUTE 1: symbolic

mu, q, P1, P2, P3 = sp.symbols("mu q P1 P2 P3")
ORD = 4

E = sp.exp(P1 * mu + P2 * mu ** 2 + P3 * mu ** 3)
diff = sp.series(E.subs(mu, q ** 2 * mu) - E, mu, 0, ORD).removeO().expand()

c1 = P1
c2 = P2 + P1 ** 2 / 2
c3 = P3 + P1 * P2 + P1 ** 3 / 6

# Taylor coefficients of E, for the record
Eser = sp.series(E, mu, 0, ORD).removeO().expand()
check(sp.simplify(Eser.coeff(mu, 1) - c1) == 0, "c_1 = P_1")
check(sp.simplify(Eser.coeff(mu, 2) - c2) == 0, "c_2 = P_2 + P_1^2/2")
check(sp.simplify(Eser.coeff(mu, 3) - c3) == 0, "c_3 = P_3 + P_1 P_2 + P_1^3/6")

# the three coefficients of the difference
check(sp.simplify(diff.coeff(mu, 1) - (-(1 - q ** 2) * c1)) == 0,
      "mu^1 coefficient is -(1-q^2) P_1")
check(sp.simplify(diff.coeff(mu, 2) - (-(1 - q ** 2) * (1 + q ** 2) * c2)) == 0,
      "mu^2 coefficient is -(1-q^2)(1+q^2)(P_2 + P_1^2/2)")
cub = sp.simplify(diff.coeff(mu, 3) - (-(1 - q ** 2) * (1 + q ** 2 + q ** 4) * c3))
check(cub == 0, "mu^3 coefficient is -(1-q^2)(1+q^2+q^4) c_3")

# what the paper's bracket leaves behind
bracket_two = -(1 - q ** 2) * mu * (P1 + c2 * (1 + q ** 2) * mu)
remainder = sp.expand(diff - bracket_two)
check(sp.simplify(remainder.coeff(mu, 1)) == 0, "remainder has no mu^1 term")
check(sp.simplify(remainder.coeff(mu, 2)) == 0, "remainder has no mu^2 term")
r3 = sp.simplify(remainder.coeff(mu, 3))
check(r3 != 0, "remainder DOES have a mu^3 term: O(mu^4) is false")
check(sp.simplify(r3 - (-(1 - q ** 2) * (1 + q ** 2 + q ** 4) * c3)) == 0,
      "the mu^3 term is -(1-q^2)(1+q^2+q^4) c_3")

# at q = q^*, where P_1 = 0, the cubic term is -P_3 (1-q^2)(1+q^2+q^4) mu^3 exactly
r3_at_P1_zero = sp.simplify(r3.subs(P1, 0))
check(sp.simplify(r3_at_P1_zero - (-(1 - q ** 2) * (1 + q ** 2 + q ** 4) * P3)) == 0,
      "at P_1 = 0 the cubic term is -P_3 (1-q^2)(1+q^2+q^4)")
# and away from P_1 = 0 it is not P_3 alone
check(sp.simplify(r3 - (-(1 - q ** 2) * (1 + q ** 2 + q ** 4) * P3)) != 0,
      "away from q^* the cubic term is not carried by P_3 alone")

# a nonvanishing witness: the cubic coefficient at concrete values
w = r3.subs({P1: 0, P2: 0, P3: 1, q: sp.Rational(1, 10)})
check(sp.simplify(w) != 0, "cubic coefficient is nonzero at a concrete point")


# ============================================================ ROUTE 2: the model

def ell(x):
    return mp.log(mp.tanh(x / 2))


def dell(x, n):
    return mp.diff(ell, x, n)


TERMS = 2000


def L_k(u, a, k):
    s = mp.mpf(0)
    for m in range(k):
        s += ell((m + mp.mpf(1) / 2) * a + u)
    for m in range(TERMS):
        A = (m + mp.mpf(1) / 2) * a
        if A - u > 60 and m > 40:
            break
        s += ell(A - u)
    return s


def L_inf_even_derivs(a):
    """A_q = -L_inf''(0) and A_q^(4) = -L_inf''''(0), from their defining series."""
    Aq = mp.mpf(0)
    A4 = mp.mpf(0)
    for m in range(TERMS):
        A = (m + mp.mpf(1) / 2) * a
        t2 = dell(A, 2)
        t4 = dell(A, 4)
        Aq += -2 * t2
        A4 += -2 * t4
        if A > 80 and m > 40:
            break
    return Aq, A4


def M_q_limit(q):
    """M_q = prod_{m>=0} ((1-q^{m+1/2})/(1+q^{m+1/2}))^2."""
    P = mp.mpf(1)
    m = 0
    while True:
        r = q ** (m + mp.mpf(1) / 2)
        if r < mp.mpf(10) ** -(mp.mp.dps + 10):
            break
        P *= ((1 - r) / (1 + r)) ** 2
        m += 1
    return P


def edge_constant(q, k):
    a = -mp.log(q)
    F = lambda u: L_k(u, a, k)
    uk = mp.findroot(lambda u: mp.diff(F, u, 1), -mp.mpf(1) / 10)
    Mk = mp.e ** F(uk)
    L2 = mp.diff(F, uk, 2)
    return mp.pi ** 2 / 2 * Mk / (1 + Mk) ** 2 * (-L2), Mk, uk


def constants(q):
    a = -mp.log(q)
    Aq, A4 = L_inf_even_derivs(a)
    Mq = M_q_limit(q)
    Eq = Aq * (1 - Mq) / (1 + Mq)
    Cinf = mp.pi ** 2 / 2 * Aq * Mq / (1 + Mq) ** 2
    P1 = Eq - 1
    P2 = (Aq * (1 - Mq) / (2 * (1 + Mq))
          - Aq ** 2 * Mq / (1 + Mq) ** 2
          + A4 / (2 * Aq)
          - mp.mpf(3) / 2)
    # rem:q-edge-P2 writes the third term as A_q(1+M_q^4)/(1-M_q^4); check the dn
    # relation A_q^(4) = 2 A_q^2 (1+M_q^4)/(1-M_q^4) that turns one into the other
    close(A4, 2 * Aq ** 2 * (1 + Mq ** 4) / (1 - Mq ** 4), mp.mpf(10) ** -30,
          "rem:q-edge-P2's dn relation for A_q^(4)")
    return Aq, A4, Mq, Eq, Cinf, P1, P2


# q^* of eq:q-star, recomputed here as the root of E_q = 1
def find_qstar():
    def F(qq):
        a = -mp.log(qq)
        Aq, _ = L_inf_even_derivs(a)
        Mq = M_q_limit(qq)
        return Aq * (1 - Mq) / (1 + Mq) - 1
    return mp.findroot(F, mp.mpf("0.0898"))


qstar = find_qstar()
close(qstar, mp.mpf("0.089801885064821821"), mp.mpf(10) ** -17,
      "q^* agrees with eq:q-star")

# rem:q-edge-P2 reduces P_2 to M_*/(1+M_*^2) at q^*, where A_{q^*} = (1+M_*)/(1-M_*);
# the whole sign argument of cor:q-edge-staircase rests on that being positive.
_Aq, _A4, _Mq, _Eq, _Cinf, _P1, P2_star = constants(qstar)
close(_P1, 0, mp.mpf(10) ** -25, "P_1 vanishes at q^*")
close(_Aq, (1 + _Mq) / (1 - _Mq), mp.mpf(10) ** -25,
      "E_{q^*} = 1 rearranges to A_{q^*} = (1+M_*)/(1-M_*)")
close(P2_star, _Mq / (1 + _Mq ** 2), mp.mpf(10) ** -25,
      "rem:q-edge-P2: P_2 reduces to M_*/(1+M_*^2) at q^*")
check(P2_star > 0, "P_2 > 0 at q^*, which is what makes the affine limit decreasing")

for qv, ks in [(qstar, [1, 3, 5, 7, 9]),
               (mp.mpf(1) / 2, [1, 3, 5, 7, 9, 11]),
               (mp.mpf(1) / 5, [1, 3, 5, 7, 9])]:
    Aq, A4, Mq, Eq, Cinf, P1, P2 = constants(qv)
    c2 = P2 + P1 ** 2 / 2
    residuals = []
    mus = []
    for k in ks:
        Ck, _, _ = edge_constant(qv, k)
        Ck2, _, _ = edge_constant(qv, k + 2)
        muk = 2 * qv ** (k + mp.mpf(1) / 2) / ((1 - qv) * Aq)
        printed = -Cinf * (1 - qv ** 2) * muk * (P1 + c2 * (1 + qv ** 2) * muk)
        R = (Ck2 - Ck) - printed
        residuals.append(R)
        mus.append(muk)
        check(R != 0, "the remainder is not identically zero")

    # log-log slope of |R_k| against mu_k: it converges to 3, monotonically, and stays
    # far from 4.  A remainder that were O(mu^4) would show slope >= 4.
    slopes = []
    for i in range(len(ks) - 1):
        slopes.append((mp.log(abs(residuals[i + 1])) - mp.log(abs(residuals[i]))) /
                      (mp.log(mus[i + 1]) - mp.log(mus[i])))
    for i, sl in enumerate(slopes):
        check(abs(sl - 4) > mp.mpf(1) / 2,
              "log-log slope of the remainder is not 4 (q=%s, k=%d): got %s"
              % (mp.nstr(qv, 8), ks[i], mp.nstr(sl, 12)))
    for i in range(len(slopes) - 1):
        check(abs(slopes[i + 1] - 3) < abs(slopes[i] - 3),
              "the slope approaches 3 monotonically (q=%s)" % mp.nstr(qv, 8))
    check(abs(slopes[-1] - 3) < mp.mpf(1) / 100,
          "the slope reaches 3 to 10^-2 (q=%s): got %s"
          % (mp.nstr(qv, 8), mp.nstr(slopes[-1], 12)))

    # R_k/mu_k^3 tends to a nonzero constant; R_k/mu_k^4 diverges
    r3 = [residuals[i] / mus[i] ** 3 for i in range(len(ks))]
    r4 = [residuals[i] / mus[i] ** 4 for i in range(len(ks))]
    check(abs(r3[-1] - r3[-2]) < abs(r3[-1]) / 100,
          "R_k/mu_k^3 has settled to 1%% (q=%s)" % mp.nstr(qv, 8))
    check(abs(r3[-1]) > mp.mpf(1) / 100,
          "the mu^3 constant is nonzero (q=%s): %s" % (mp.nstr(qv, 8), mp.nstr(r3[-1], 12)))
    check(abs(r4[-1]) > 2 * abs(r4[-2]),
          "R_k/mu_k^4 is diverging like q^{-2} (q=%s)" % mp.nstr(qv, 8))
    close(r4[-1] / r4[-2], 1 / qv ** 2, mp.mpf(1) / 50,
          "R_k/mu_k^4 grows by exactly q^{-2} per rank step (q=%s)" % mp.nstr(qv, 8))

    # cor:q-edge-staircase's conclusion survives the correction: mu_k^3/r_k^2 = O(r_k),
    # so the remainder still vanishes after the division by C_inf r_k^2 that produces
    # eq:q-edge-affine.  Checked at q = q^*, where r_k is defined.
    if qv == qstar:
        seq = [abs(residuals[i]) / (Cinf * (qstar ** (ks[i] + mp.mpf(1) / 2)) ** 2)
               for i in range(len(ks))]
        for i in range(len(seq) - 1):
            check(seq[i + 1] < seq[i] / 2,
                  "R_k/(C_inf r_k^2) is decreasing geometrically to 0")
        check(seq[-1] < mp.mpf(10) ** -8, "R_k/(C_inf r_k^2) is negligible by k=9")

print("check_edge_staircase_order.py: %d checks PASS" % NCHECK)
