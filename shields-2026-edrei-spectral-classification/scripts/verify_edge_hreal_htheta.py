r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- prop:two-cluster,
lem:edge-normal-form, eq:edge-morse.

The two inputs `EdgeUniform.tendstoUniformlyOn_edgeProfile` carries, now closed:

hreal -- the edge ratio is real on the band side.
  From the conjugation symmetry of prop:two-cluster, written in the edgeProfileFn variables
  as Schwarz reflection of the two analytic data:

      A(-z) = conj A(conj z),      Lg(-z) = conj Lg(conj z).

  (1) The profile inherits it: Phi_n(-z) = conj Phi_n(conj z), so for real x
      Phi_n(-x) = conj Phi_n(x).
  (2) Hence Phi_n(x) - Phi_n(-x) is purely imaginary and divSine, which divides by i x, is
      REAL at every real x.
  (3) At x = 0 the value is -2i Phi_n'(0), and Phi_n'(0) is purely imaginary -- checked
      directly, since that is the step that needs the derivative and not just the values.
  (4) So the ratio is real.  Also checked: dropping either symmetry breaks it, so the
      hypotheses are load-bearing.

htheta -- the edge scaling, uniformly.
  (5) edgeParam_sq_mul: u^2 * (kappa p_* P) = P - p_* exactly, where P = edgeParam p_* kappa u.
      With P = p_* - lam/n^2 this is (n u)^2 = -lam/(kappa p_* P).
  (6) tendstoUniformlyOn_of_sq: w_n^2 -> W^2 uniformly with |W| >= m > 0 and
      |w_n - W| <= |w_n + W| gives w_n -> W uniformly.  Also checked: WITHOUT the branch
      condition it is false -- w_n = -W satisfies every other hypothesis -- so the
      hypothesis is not decorative.
  (7) The composite n theta(u_n) -> sigma theta'(0), and the constant lands on
      pi sqrt(lam / C) with C the edge constant of eq:Cpm.

Arbitrary precision (mpmath).  Every claim is an assert.
"""

import mpmath as mp

mp.mp.dps = 30
J = mp.mpc(0, 1)

# The reflection A(-z) = conj A(conj z) says the Taylor coefficients are REAL in even
# degree and PURELY IMAGINARY in odd degree -- it is not "A has real coefficients", which
# would force A even.  So the models below carry i on every odd-degree coefficient; a model
# with real coefficients throughout fails the identity, which is how this was caught.
CASES = [
    # (A0, alpha, beta, gam)  A(z) = A0 exp(i alpha z), Lg(z) = i z + beta z^2 + i gam z^3
    ("1.7", "0.9", "-0.6", "0.4"),
    ("-0.85", "-1.4", "2.3", "-1.1"),
]

# ---------------------------------------------------------------------------
# hreal
# ---------------------------------------------------------------------------
for A0, alpha, beta, gam in CASES:
    A0, alpha, beta, gam = (mp.mpf(x) for x in (A0, alpha, beta, gam))
    # real coefficients => Schwarz reflection A(-z) = conj A(conj z)
    A = lambda z: A0 * mp.exp(J * alpha * z)
    Lg = lambda z: J * z + beta * z ** 2 + J * gam * z ** 3

    # (1) the reflections themselves
    for z in [mp.mpc("0.3", "0.2"), mp.mpc("-0.11", "0.05"), mp.mpf("0.4")]:
        assert abs(A(-z) - mp.conj(A(mp.conj(z)))) < mp.mpf(10) ** (-24), ("A refl", z)
        assert abs(Lg(-z) - mp.conj(Lg(mp.conj(z)))) < mp.mpf(10) ** (-24), ("Lg refl", z)

    for n in [3, 25, 400]:
        Phi = lambda z, n=n: A(z) * mp.exp(-n * Lg(z))
        # (1) inherited by the profile
        for z in [mp.mpc("0.21", "-0.07"), mp.mpf("0.13")]:
            assert abs(Phi(-z) - mp.conj(Phi(mp.conj(z)))) < mp.mpf(10) ** (-20), ("Phi", n, z)

        # (3) Phi'(0) is purely imaginary
        d = mp.diff(Phi, 0)
        assert abs(d.real) < mp.mpf(10) ** (-18), ("Phi'(0) not imaginary", n, d)

        def div_sine(t, n=n, Phi=Phi, d=d):
            if t == 0:
                return -2 * J * d
            return (Phi(t) - Phi(-t)) / (J * t)

        # (2) divSine is real at real t, including t = 0
        for x in [mp.mpf(0), mp.mpf("0.017"), mp.mpf("-0.09")]:
            v = div_sine(x)
            assert abs(v.imag) < mp.mpf(10) ** (-17) * max(1, abs(v)), ("divSine", n, x, v)

        # (4) hence the ratio is real
        for x in [mp.mpf("0.017"), mp.mpf("-0.09")]:
            r = div_sine(x) / div_sine(0)
            assert abs(r.imag) < mp.mpf(10) ** (-17) * max(1, abs(r)), ("ratio", n, x, r)

    # (4) the symmetry is load-bearing: break Lg and the ratio stops being real
    # a REAL cubic coefficient violates the odd-degree rule
    Lgbad = lambda z: J * z + beta * z ** 2 + mp.mpf("0.3") * z ** 3
    Phib = lambda z: A(z) * mp.exp(-25 * Lgbad(z))
    assert abs(Lgbad(-mp.mpf("0.2")) - mp.conj(Lgbad(mp.mpf("0.2")))) > mp.mpf(10) ** (-6)
    db = mp.diff(Phib, 0)
    x0 = mp.mpf("0.05")
    rb = ((Phib(x0) - Phib(-x0)) / (J * x0)) / (-2 * J * db)
    assert abs(rb.imag) > mp.mpf(10) ** (-6), ("broken symmetry still real", rb)

print("hreal (1)-(4): reflection inherited, divSine real, Phi'(0) imaginary, "
      "ratio real, symmetry load-bearing -- OK")

# ---------------------------------------------------------------------------
# htheta
# ---------------------------------------------------------------------------
for pc, kap in [("0.42", "-1.7"), ("0.31", "2.4"), ("0.8", "0.55")]:
    pc, kap = mp.mpf(pc), mp.mpf(kap)
    edgeParam = lambda u: 1 / (1 / pc - kap * u ** 2)

    # (5) the cleared identity, exactly
    for u in [mp.mpf("0.03"), mp.mpc("0.02", "0.011"), mp.mpf("-0.05")]:
        P = edgeParam(u)
        assert abs(u ** 2 * (kap * pc * P) - (P - pc)) < mp.mpf(10) ** (-24), ("cleared", u)

    # and its rescaled form: (n u)^2 = -lam/(kappa p_* P) when P = p_* - lam/n^2
    for n in [40, 300]:
        for lam in [mp.mpf("0.5"), mp.mpf("3.1")]:
            P = pc - lam / n ** 2
            u2 = (P - pc) / (kap * pc * P)                 # u^2 from (5)
            assert abs((n ** 2) * u2 - (-lam / (kap * pc * P))) < mp.mpf(10) ** (-22)

# (6) the branch condition is not decorative
W = mp.mpc("1.3", "0.4")
for n in [10, 100, 1000]:
    w_good = W + mp.mpf(1) / n
    w_bad = -W                                             # w^2 = W^2 exactly, w !-> W
    assert abs(w_bad ** 2 - W ** 2) == 0
    assert abs(w_bad - W) > 1                              # never converges
    assert abs(w_bad - W) > abs(w_bad + W)                 # branch condition FAILS
    assert abs(w_good - W) <= abs(w_good + W)              # and HOLDS for the good branch
    assert abs(w_good - W) <= abs(w_good ** 2 - W ** 2) / abs(W)   # the lemma's bound

print("htheta (5),(6): edgeParam_sq_mul exact; branch condition load-bearing -- OK")

# (7) the composite lands on pi sqrt(lam/C)
for pc, tau, f2 in [("0.42", "1.3", "-0.7"), ("0.31", "-0.8", "1.1")]:
    pc, tau, f2 = mp.mpf(pc), mp.mpf(tau), mp.mpf(f2)
    kap = f2 / 2
    C = mp.pi ** 2 * pc ** 2 * kap * tau ** 2              # scaleConst_div_pi_sq
    for lam in [mp.mpf("0.7"), mp.mpf("2.9")]:
        for n in [200, 800]:
            P = pc - lam / n ** 2
            u2 = (P - pc) / (kap * pc * P)
            nu = mp.sqrt((n ** 2) * u2)                    # a branch of n u
            th = nu / (J * tau)                            # theta'(0) = 1/(i tau)
            target = mp.pi * mp.sqrt(lam / C) if C > 0 else mp.pi * mp.sqrt(lam / C)
            assert abs(abs(th) - abs(target)) < mp.mpf("0.02") * abs(target), \
                (float(abs(th)), float(abs(target)), float(n))

print("htheta (7): n theta -> pi sqrt(lam/C) with C the eq:Cpm constant -- OK")
print("ALL PASS")
