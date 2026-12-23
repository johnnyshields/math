r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.

thm:coalescence concludes only that Phi_s is Laguerre--Polya, which permits negative zeros.
The proof gives more.  It builds

    ~B_N(lambda) = (1 + lambda/N^m)^N B_N^{(N)}(p_N(lambda)),        eq:coalescence-polynomialized

"with zeros N^m(1/p-1) at the zeros p of B_N^{(N)}, all real", and it invokes
thm:first-staircase, which makes each B_N^{(N)} real-rooted IN (0,1).  So p in (0,1) forces
N^m(1/p - 1) > 0: every approximant zero is strictly positive.  cor:appNF-zero-transfer makes
every profile zero a limit of finite-n zeros, so every zero of Phi_s lies in [0, infinity),
and Phi_s(0) = 1 by the normalization in eq:Es excludes 0.

This script measures that conclusion on the profile itself.  Every claim is asserted, not
printed.  mpmath only.

Route.  eq:Es is evaluated two ways and the two are compared:

    (i)  the residue sum  E_s(u) = sum_j e^{z_j} / P'_s(z_j)  over the roots z_j of P_s + u,
    (ii) the contour integral over a circle enclosing every root.

(ii) is the definition and survives coincident nodes and u = 0; (i) is stable at large |u|,
where (ii) suffers the cancellation e^{Re z} / |E_s|.  Each is used where it is accurate.

VALIDATION, on claims the paper already proves, before any of the new ones:

  (V1) eq:two-factor-profile: for m = 2 and s = (-sigma, sigma),
       Phi_sigma(u) = (sigma/sinh sigma) sinh sqrt(sigma^2-u)/sqrt(sigma^2-u), and its
       positive zeros are exactly u_j = sigma^2 + pi^2 j^2 for j >= 1 (eq:two-factor-roots).
  (V2) the last clause of thm:coalescence: at complete coalescence Phi_0 = Phi_m, the
       Mittag-Leffler profile Gamma(m) E_{m,m}(-u) of eq:Phi-m, whose zeros are the w_{m,j}
       of thm:ML-spectrum.  eq:repeated-exterior reads J_1/J_1(0) = Phi_m(lambda/K_+), so the
       same evaluation with the argument rescaled by K_+ is checked as well.
  (V3) Phi_{s+c} = Phi_s for every real shift c: P_{s+c}(z) = P_s(z-c) makes
       E_{s+c}(u) = e^c E_s(u), which the normalization divides out.  So the profile depends
       on m-1 parameters, not m -- an implementation cross-check with no root-finding in it.

THE NEW CLAIMS, per configuration:

  (1) Phi_s(0) = 1 and E_s(0) > 0.
  (2) No nonpositive zero: Phi_s(u) >= 1 on a grid over [-U, 0], strictly decreasing in u
      there.  A zero at u <= 0 would break both.  Scoped to the tested range: a numeric scan
      cannot exclude a zero beyond it, which is why (3) and (4) are also asserted.
  (3) The Taylor coefficients alternate in sign: (-1)^k [u^k] Phi_s(u) > 0 for k = 0..K.
      For a genus-zero product Phi_s(u) = prod (1 - u/a_j) this is exactly positivity of the
      elementary symmetric functions of the reciprocal zeros, so a negative a_j anywhere --
      inside the scan range or beyond it -- is visible here at some k.  Computed from
      [u^k] E_s(u) = (-1)^k (1/2 pi i) int e^z / P_s(z)^{k+1} dz, with no root-finding.
  (4) The located zeros account for the exact first coefficient: with w_1 < ... < w_J the
      first J zeros found by a geometric bracketing scan and bisection, sum_{j<=J} 1/w_j < e_1 = -[u^1] Phi_s(u), the tail
      mass e_1 - sum_{j<=J} 1/w_j is strictly positive and decreasing in J, and the Hadamard
      reconstruction prod_{j<=J}(1 - u/w_j) exp(-tail * u) matches Phi_s on a test range.  A
      negative zero -v would enter e_1 with the opposite sign and drive the tail mass
      negative.  The reconstruction carries the unlocated tail through its first two
      reciprocal power sums, p_1 = -[u^1] Phi_s and p_2 = ([u^1] Phi_s)^2 - 2 [u^2] Phi_s,
      both of which a negative zero would corrupt in a fixed direction.

Computational, not proved: this supports the widened statement, it does not establish it.
The proof is the one quoted at the top of this docstring.
"""

import mpmath as mp

mp.mp.dps = 60

TOL = mp.mpf(10) ** (-30)


def poly_coeffs(svals):
    """Coefficients of P_s(z) = prod (z - s_nu), highest degree first."""
    coeffs = [mp.mpf(1)]
    for s in svals:
        up = coeffs + [mp.mpf(0)]                       # z * P
        down = [mp.mpf(0)] + [-mp.mpf(s) * c for c in coeffs]   # (-s) * P
        coeffs = [a + b for a, b in zip(up, down)]
    return coeffs


def poly_eval(coeffs, z):
    acc = mp.mpc(0)
    for c in coeffs:
        acc = acc * z + c
    return acc


def poly_deriv(coeffs):
    n = len(coeffs) - 1
    return [c * (n - i) for i, c in enumerate(coeffs[:-1])]


def E_residue(svals, u):
    """eq:Es by the residue sum over the roots of P_s + u.

    Valid only where those roots are simple, which fails at the finitely many u equal to
    -P_s(critical point).  Returns None there, and the caller falls back to the contour.
    """
    coeffs = poly_coeffs(svals)
    shifted = list(coeffs)
    shifted[-1] = shifted[-1] + mp.mpf(u)
    roots = mp.polyroots(shifted, maxsteps=200, extraprec=200)
    dP = poly_deriv(coeffs)
    dvals = [poly_eval(dP, r) for r in roots]
    scale = max([abs(v) for v in dvals] + [mp.mpf(1)])
    if min(abs(v) for v in dvals) < mp.mpf(10) ** (-12) * scale:
        return None
    return sum(mp.e ** r / v for r, v in zip(roots, dvals))


def E_contour(svals, u, radius=None):
    """eq:Es by its defining contour integral over a circle enclosing every root."""
    coeffs = poly_coeffs(svals)
    if radius is None:
        radius = max(abs(mp.mpf(s)) for s in svals) + 1 + abs(mp.mpf(u)) ** (
            mp.mpf(1) / len(svals)
        )
    R = mp.mpf(radius)

    def integrand(theta):
        z = R * mp.e ** (mp.mpc(0, 1) * theta)
        return mp.e ** z * z / (poly_eval(coeffs, z) + mp.mpf(u))

    quarters = [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]
    return mp.quad(integrand, quarters) / (2 * mp.pi)


def E_taylor(svals, k):
    """[u^k] E_s(u) = (-1)^k (1/2 pi i) int e^z / P_s(z)^{k+1} dz."""
    coeffs = poly_coeffs(svals)
    R = max(abs(mp.mpf(s)) for s in svals) + 1

    def integrand(theta):
        z = R * mp.e ** (mp.mpc(0, 1) * theta)
        return mp.e ** z * z / poly_eval(coeffs, z) ** (k + 1)

    quarters = [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]
    val = mp.quad(integrand, quarters) / (2 * mp.pi)
    return (-1) ** k * val


_E0_CACHE = {}


def E_zero(svals):
    """E_s(0), by the defining contour integral -- valid at coincident nodes."""
    key = tuple(mp.nstr(mp.mpf(s), 40) for s in svals)
    if key not in _E0_CACHE:
        _E0_CACHE[key] = E_contour(svals, 0)
    return _E0_CACHE[key]


def Phi(svals, u, mode="auto"):
    """eq:Es normalized: Phi_s(u) = E_s(u) / E_s(0)."""
    E0 = E_zero(svals)
    if mode == "contour" or (mode == "auto" and abs(mp.mpf(u)) < 4):
        Eu = E_contour(svals, u)
    else:
        Eu = E_residue(svals, u)
        if Eu is None:
            Eu = E_contour(svals, u)
    return Eu / E0


def real_part(x):
    return mp.re(x)


# ---------------------------------------------------------------------------
# (V1) eq:two-factor-profile and eq:two-factor-roots, m = 2, s = (-sigma, sigma)
# ---------------------------------------------------------------------------
def two_factor_closed(sigma, u):
    s = mp.mpf(sigma)
    r = mp.sqrt(mp.mpc(s ** 2 - mp.mpf(u)))
    return (s / mp.sinh(s)) * mp.sinh(r) / r


for sigma in [mp.mpf("0.5"), mp.mpf(1), mp.mpf("2.5")]:
    for u in [mp.mpf("-3.5"), mp.mpf("-0.25"), mp.mpf(0), mp.mpf("0.75"), mp.mpf(3)]:
        got = Phi([-sigma, sigma], u, mode="contour")
        want = two_factor_closed(sigma, u)
        assert abs(got - want) < TOL * max(1, abs(want)), (
            "V1 closed form", sigma, u, got, want,
        )
    # eq:two-factor-roots: u_j = sigma^2 + pi^2 j^2 is a zero, and u_0 = sigma^2 is not
    for j in range(1, 5):
        uj = sigma ** 2 + mp.pi ** 2 * j ** 2
        assert abs(Phi([-sigma, sigma], uj, mode="residue")) < mp.mpf(10) ** (-30), (
            "V1 root", sigma, j,
        )
    assert abs(Phi([-sigma, sigma], sigma ** 2, mode="contour")
               - sigma / mp.sinh(sigma)) < TOL, ("V1 j=0 excluded", sigma)


# ---------------------------------------------------------------------------
# (V2) Phi_0 = Phi_m of eq:Phi-m, and the K_+ rescaling of eq:repeated-exterior
# ---------------------------------------------------------------------------
def Phi_ML(m, u):
    """eq:Phi-m: Gamma(m) E_{m,m}(-u) = Gamma(m) sum (-u)^j / Gamma(mj+m)."""
    return mp.gamma(m) * mp.nsum(
        lambda j: (-mp.mpf(u)) ** j / mp.gamma(m * j + m), [0, mp.inf]
    )


for m in [2, 3, 4]:
    zeros = [mp.mpf(0)] * m
    for u in [mp.mpf("-2.5"), mp.mpf("-0.5"), mp.mpf(0), mp.mpf("0.5"), mp.mpf(2)]:
        got = Phi(zeros, u, mode="contour")
        want = Phi_ML(m, u)
        assert abs(got - want) < TOL * max(1, abs(want)), ("V2", m, u, got, want)
    # eq:repeated-exterior reads J_1/J_1(0) = Phi_m(lambda/K_+); the rescaling is a change
    # of variable in the same evaluation, checked at a K_+ away from 1
    Kplus = mp.mpf("2.75")
    for lam in [mp.mpf("-1.5"), mp.mpf("0.9"), mp.mpf(3)]:
        assert abs(Phi(zeros, lam / Kplus, mode="contour") - Phi_ML(m, lam / Kplus)) < TOL


# ---------------------------------------------------------------------------
# (V3) shift invariance of the configuration
# ---------------------------------------------------------------------------
for base in [[mp.mpf(0), mp.mpf(0)], [mp.mpf(-1), mp.mpf(0), mp.mpf(2)],
             [mp.mpf("-1.5"), mp.mpf("0.5"), mp.mpf(1), mp.mpf(3)]]:
    for c in [mp.mpf("-2.25"), mp.mpf("1.75")]:
        shifted = [s + c for s in base]
        for u in [mp.mpf("-1.25"), mp.mpf("0.4"), mp.mpf(2)]:
            a = Phi(base, u, mode="contour")
            b = Phi(shifted, u, mode="contour")
            assert abs(a - b) < TOL * max(1, abs(a)), ("V3", base, c, u, a, b)


# ---------------------------------------------------------------------------
# The configurations swept.  Symmetric, asymmetric, and with coincident nodes --
# "coincident s_nu are permitted, Schoenberg--Edrei multisets carrying multiplicity".
# ---------------------------------------------------------------------------
CONFIGS = [
    ("m=2 complete coalescence", [0, 0]),
    ("m=2 symmetric", [-1, 1]),
    ("m=2 asymmetric", [-mp.mpf("0.25"), mp.mpf("3.5")]),
    ("m=3 complete coalescence", [0, 0, 0]),
    ("m=3 symmetric", [-1, 0, 1]),
    ("m=3 asymmetric", [-mp.mpf("0.5"), mp.mpf(1), mp.mpf("4.25")]),
    ("m=3 one repeated node", [0, 0, mp.mpf(2)]),
    ("m=4 complete coalescence", [0, 0, 0, 0]),
    ("m=4 symmetric", [-2, -1, 1, 2]),
    ("m=4 asymmetric", [-mp.mpf("1.5"), -mp.mpf("0.5"), mp.mpf("0.75"), mp.mpf(3)]),
    ("m=4 two repeated pairs", [-1, -1, 1, 1]),
]


def phi_real(svals, u, mode="auto"):
    """Phi_s at real u, taken through whichever route is accurate there."""
    val = Phi(svals, u, mode=mode)
    assert abs(mp.im(val)) < mp.mpf(10) ** (-15) * max(1, abs(val)), (
        "profile not real at real u", svals, u,
    )
    return real_part(val)


def phi_res(svals, u):
    """Phi_s by the residue route alone: exact at every u != 0, and fast enough to bisect."""
    return phi_real(svals, u, mode="residue")


for name, svals in CONFIGS:
    svals = [mp.mpf(s) for s in svals]
    m = len(svals)

    # (1) the normalization
    E0 = E_zero(svals)
    assert abs(mp.im(E0)) < mp.mpf(10) ** (-30), (name, "E_s(0) not real")
    assert real_part(E0) > 0, (name, "E_s(0) not positive", E0)
    assert abs(phi_real(svals, 0) - 1) < TOL, (name, "Phi_s(0) != 1")

    # the two evaluation routes agree, so the fast one may carry the loops below
    for u in [mp.mpf("-2.5"), mp.mpf("-0.3"), mp.mpf("0.6"), mp.mpf("2.5")]:
        a = phi_real(svals, u, mode="contour")
        b = phi_res(svals, u)
        assert abs(a - b) < mp.mpf(10) ** (-20) * max(1, abs(a)), (
            name, "routes disagree", u, a, b,
        )
    assert E_residue(svals, mp.mpf("2.5")) is not None, (name, "residue route unusable")

    # (2) no nonpositive zero on the scanned range, and strict decrease there
    grid = [-mp.mpf(10) ** mp.mpf(e) for e in
            [4, mp.mpf("3.5"), 3, mp.mpf("2.5"), 2, mp.mpf("1.5"), 1,
             mp.mpf("0.5"), 0, -1, -2, -3]]
    grid = sorted(grid) + [mp.mpf(0)]
    prev = None
    for u in grid:
        v = phi_real(svals, u) if u == 0 else phi_res(svals, u)
        assert v >= 1 - TOL, (name, "profile below 1 at u <= 0", u, v)
        if prev is not None:
            assert v < prev, (name, "not strictly decreasing on u <= 0", u, v, prev)
        prev = v

    # (3) alternation of the Taylor coefficients
    K = 10
    d0 = E_taylor(svals, 0)
    assert abs(mp.im(d0)) < mp.mpf(10) ** (-30), (name, "c_0 not real")
    assert abs(real_part(d0) - real_part(E0)) < TOL * max(1, abs(E0)), (
        name, "c_0 disagrees with E_s(0)", d0, E0,
    )
    coeffs = []
    for k in range(K + 1):
        ck = E_taylor(svals, k) / d0
        assert abs(mp.im(ck)) < mp.mpf(10) ** (-25) * max(1, abs(ck)), (name, k, "c_k")
        ck = real_part(ck)
        assert (-1) ** k * ck > 0, (name, "coefficient sign fails", k, ck)
        coeffs.append(ck)
    assert abs(coeffs[0] - 1) < TOL, (name, "c_0 != 1")
    e1 = -coeffs[1]
    assert e1 > 0, (name, "e_1 not positive", e1)

    # (4) locate the first zeros and reconcile them with e_1
    # the zeros of Phi_m grow like j^m, so the bracketing scan is geometric rather than
    # uniform: a uniform step fine enough for the first zero is millions of steps by the
    # fourth when m = 4
    zeros = []
    lo = mp.mpf(1) / 16
    flo = phi_res(svals, lo)
    while len(zeros) < 4:
        step = max(mp.mpf(1) / 16, lo / 24)
        hi = lo + step
        fhi = phi_res(svals, hi)
        if flo * fhi < 0:
            a, b = lo, hi
            for _ in range(140):
                mid = (a + b) / 2
                if phi_res(svals, mid) * flo > 0:
                    a = mid
                else:
                    b = mid
            zeros.append((a + b) / 2)
        lo, flo = hi, fhi
        assert lo < mp.mpf(10) ** 7, (name, "no fourth zero below 1e7")
    for w in zeros:
        assert w > 0, (name, "located a nonpositive zero", w)
    for w1, w2 in zip(zeros, zeros[1:]):
        assert w2 > w1, (name, "zeros not increasing", w1, w2)

    tails = []
    partial = mp.mpf(0)
    for w in zeros:
        partial += 1 / w
        tail = e1 - partial
        assert tail > 0, (name, "tail mass of e_1 went negative", w, tail)
        tails.append(tail)
    for t1, t2 in zip(tails, tails[1:]):
        assert t2 < t1, (name, "tail mass not decreasing", t1, t2)

    # the second reciprocal power sum, from the same coefficients: p_2 = c_1^2 - 2 c_2
    p2 = coeffs[1] ** 2 - 2 * coeffs[2]
    assert p2 > 0, (name, "p_2 not positive", p2)
    tail1 = tails[-1]
    tail2 = p2 - sum(1 / w ** 2 for w in zeros)
    assert tail2 > 0, (name, "tail mass of p_2 went negative", tail2)
    assert e1 ** 2 > p2, (name, "e_1^2 <= p_2, impossible when every zero is positive")

    # the Hadamard reconstruction over the located zeros, the unlocated tail entering through
    # its first two reciprocal power sums.  A negative zero would carry the wrong sign into
    # both, so this is a second reading of the same conclusion.
    for u in [-mp.mpf(1), -mp.mpf(1) / 4, mp.mpf(1) / 4, mp.mpf(1)]:
        rec = mp.e ** (-tail1 * u - tail2 * u ** 2 / 2)
        for w in zeros:
            rec *= 1 - u / w
        got = phi_res(svals, u)
        assert abs(got - rec) < mp.mpf("1e-5") * max(1, abs(got)), (
            name, "Hadamard reconstruction off", u, got, rec,
        )

print("check_coalescence_sign_positive.py: ALL PASS")
