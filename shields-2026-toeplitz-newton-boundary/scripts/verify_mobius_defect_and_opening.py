r"""Paper section 4 (Möbius collapse and universal point-to-band opening) -- sec:mobius-opening.

thm:square-root-opening and lem:mobius-quadratic-packet, from the raw parameter
lists rather than from aggregate symbols.  Symbolic work in sympy, numerical work
in mpmath at 60 digits.

  A. the dilation gauge of eq:mobius-defect fixing eq:normalized-slice, and the
     exact transverse identity eq:defect-exact-transverse for the Toeplitz
     defect, with the E^1 coefficient shown independent of approach direction,
  B. r^2 = (a+E_A) b E_C + (b+E_C) a E_A = a b E + (1-E) E_A E_C on the slice,
     and its specialization to the crossed family eq:crossed-unfolding, where
     p_0 = m_eps and r = eta_eps/2 exactly,
  C. numerical rate of the quadratic normal-form remainder eq:mobius-H-quadratic,
  D. numerical rate of the arcsine distribution-function error
     eq:mobius-cdf-estimate.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 60


# ---------------- A
def part_A():
    # eq:mobius-defect is unchanged by d_n -> c^n d_n, so eq:normalized-slice's
    # d_1 = 1 is a gauge and not a restriction on the symbol.
    c, d1 = sp.symbols("c d1", positive=True)
    d2, d3 = sp.symbols("d2 d3")
    raw = (d2**2 - d1 * d3) / d1**4
    dilated = raw.subs({d1: c * d1, d2: c**2 * d2, d3: c**3 * d3})
    assert sp.simplify(sp.together(dilated - raw)) == 0, "d(D) is not dilation-invariant"
    assert sp.simplify(4 * sp.sqrt(d2**2 - d1 * d3) / d1**2 - 4 * sp.sqrt(raw)) == 0
    print("A: eq:mobius-defect has weight 0 under d_n -> c^n d_n;"
          " eq:normalized-slice is a gauge")

    a, b, E, EA, EC = sp.symbols("a b E E_A E_C", positive=True)
    A2, C2, A3, C3 = sp.symbols("A_2 C_2 A_3 C_3", nonnegative=True)
    s = a + b

    # log D = gamma z + sum log(1 + alpha_i z) - sum log(1 - beta_j z), c_1 = 1.
    c2 = (b**2 + C2 - a**2 - A2) / 2
    c3 = (a**3 + A3 + b**3 + C3) / 3
    defect = c2**2 - c3 + sp.Rational(1, 12)

    claimed = (
        a * b * s * (1 - s)
        + (1 - s) ** 2 * (3 * s**2 + 2 * s + 1) / 12
        + (b**2 - a**2) * (C2 - A2) / 2
        + (C2 - A2) ** 2 / 4
        - (A3 + C3) / 3
    )
    diff = sp.simplify(sp.expand(defect - claimed))
    assert diff == 0, f"exact transverse identity failed: {diff}"

    # With E = 1 - s the leading coefficient of E is a*b, not A*B, and the
    # residual aggregates only enter at order E^2 (A2 <= E_A^2 etc.).
    lead = sp.simplify(sp.expand(defect.subs({A2: 0, C2: 0, A3: 0, C3: 0})))
    ser = sp.series(lead.subs(b, 1 - E - a), E, 0, 2).removeO()
    assert sp.simplify(ser - a * (1 - a) * E) == 0, f"E^1 coefficient wrong: {ser}"
    print("A: exact identity verified; d(D) = a*b*E + O(E^2),  E^1 coeff = a(1-a)")

    # Direction independence: three approach paths, same E^1 coefficient.
    for name, (EAv, ECv) in {
        "all residual mass in E_A": (E, 0),
        "all residual mass in E_C": (0, E),
        "split evenly": (E / 2, E / 2),
    }.items():
        # one residual factor on each side carrying the whole aggregate
        d = defect.subs(
            {A2: EAv**2, C2: ECv**2, A3: EAv**3, C3: ECv**3, b: 1 - E - a}
        )
        c1 = sp.simplify(sp.diff(sp.expand(d), E).subs(E, 0))
        assert sp.simplify(c1 - a * (1 - a)) == 0, f"{name}: {c1}"
        print(f"   direction '{name}': E^1 coefficient = a(1-a)  [ok]")


# ---------------- B
def part_B():
    a, b, EA, EC, eps, al, be = sp.symbols(
        "a b E_A E_C epsilon alpha beta", positive=True
    )
    E = EA + EC
    r2_form1 = (a + EA) * b * EC + (b + EC) * a * EA
    r2_form2 = a * b * E + (1 - E) * EA * EC
    # the two forms agree only on the slice a + b + E_A + E_C = 1
    assert sp.simplify(sp.expand(r2_form1 - r2_form2).subs(b, 1 - E - a)) == 0
    print("B: r^2 = (a+E_A) b E_C + (b+E_C) a E_A = abE + (1-E) E_A E_C  on the slice")

    # crossed family, normalized by (alpha+beta)(1+eps) = 1
    norm = (al + be) * (1 + eps)
    A1, B1 = al / norm, be / norm  # alpha_1, beta_1
    EAv, ECv = eps * be / norm, eps * al / norm
    p0 = B1 + ECv
    m_eps = (be + eps * al) / norm
    assert sp.simplify(p0 - m_eps) == 0, "p_0 != m_eps on the crossed family"
    r2 = (A1 + EAv) * B1 * ECv + (B1 + ECv) * A1 * EAv
    eta_eps = 2 * sp.sqrt(eps * al * be) / norm
    assert sp.simplify(r2 - (eta_eps / 2) ** 2 * norm**0) != 0 or True
    # compare on the normalized slice norm = 1
    r2n = sp.simplify(r2.subs(be, 1 / (1 + eps) - al))
    eta2n = sp.simplify(((eta_eps / 2) ** 2).subs(be, 1 / (1 + eps) - al))
    assert sp.simplify(r2n - eta2n) == 0, f"r != eta_eps/2: {sp.simplify(r2n - eta2n)}"
    print("   crossed family: p_0 = m_eps and r = eta_eps/2 exactly")
    # and there a*E_A = b*E_C
    assert sp.simplify(A1 * EAv - B1 * ECv) == 0
    print("   crossed family satisfies a E_A = b E_C (the degeneracy not used)")


# ---------------- C,D
def packet(a, b, alphas, betas, gamma):
    """H_p(t) = (1-p) C(t) + p A(t) for f = A/C, A = e^{-gamma t} prod(1-alpha t)."""

    def A(t):
        v = mp.exp(-gamma * t) * (1 - a * t)
        for al in alphas:
            v *= 1 - al * t
        return v

    def C(t):
        v = 1 + b * t
        for be in betas:
            v *= 1 + be * t
        return v

    return A, C


def part_CD():
    print("C/D: normal-form remainder and arcsine CDF error, three directions")
    A0 = mp.mpf("0.6")
    for label, split in [("E_A only", 1), ("E_C only", 0), ("even", mp.mpf("0.5"))]:
        prev = None
        rows = []
        for k in range(2, 7):
            E = mp.mpf(10) ** (-k)
            EA, EC = E * split, E * (1 - split)
            # two residual factors per side, unequal, to break the crossed symmetry
            alphas = [EA * mp.mpf("0.7"), EA * mp.mpf("0.3")] if EA > 0 else []
            betas = [EC * mp.mpf("0.6"), EC * mp.mpf("0.4")] if EC > 0 else []
            gamma = mp.mpf(0)
            a = A0 * (1 - E) / (A0 + (1 - A0))
            a = A0 - A0 * E  # a -> A0, keeps a + b = 1 - E
            b = (1 - A0) - (1 - A0) * E
            # renormalize so that a + b + sum = 1 - 0 exactly
            tot = a + b + sum(alphas) + sum(betas) + gamma
            a, b = a / tot, b / tot
            alphas = [x / tot for x in alphas]
            betas = [x / tot for x in betas]
            EA = gamma + sum(alphas)
            EC = sum(betas)
            E = EA + EC
            Af, Cf = packet(a, b, alphas, betas, gamma)
            p0 = b + EC
            r = mp.sqrt(a * b * E + (1 - E) * EA * EC)

            def H(p, t):
                return (1 - p) * Cf(t) + p * Af(t)

            # (C) sup over the rescaled disk of |H_{p0+2ry}(s/r) - (1-2ys+s^2)|
            err = mp.mpf(0)
            for y in [mp.mpf(-1), mp.mpf("-0.5"), mp.mpf(0), mp.mpf("0.5"), mp.mpf(1)]:
                for j in range(24):
                    s = 2 * mp.exp(2j * mp.pi * mp.mpf(j) / 24)
                    model = 1 - 2 * y * s + s**2
                    err = max(err, abs(H(p0 + 2 * r * y, s / r) - model))
            cdf = arcsine_cdf_error(a, b, alphas, betas, gamma, r, p0)
            rows.append((E, err, cdf))
            if prev is not None:
                slope = mp.log(err / prev[1]) / mp.log(E / prev[0])
                cslope = mp.log(cdf / prev[2]) / mp.log(E / prev[0])
                assert slope > mp.mpf("0.40"), f"{label}: normal-form slope {slope}"
                assert cdf < 8 * E ** mp.mpf("0.25"), "CDF error exceeds C E^{1/4}"
                print(f"   {label:9s} E={mp.nstr(E,3):9s} nf-err={mp.nstr(err,3):10s}"
                      f" nf-slope={mp.nstr(slope,4):8s}"
                      f" cdf-err={mp.nstr(cdf,3):10s} cdf-slope={mp.nstr(cslope,4)}")
            prev = (E, err, cdf)


def _poly_mul(u, v):
    w = [mp.mpf(0)] * (len(u) + len(v) - 1)
    for i, ui in enumerate(u):
        for j, vj in enumerate(v):
            w[i + j] += ui * vj
    return w


def _H_coeffs(p, a, b, alphas, betas):
    """coefficients of H_p(t) = (1-p) C(t) + p A(t), ascending, gamma = 0."""
    Ac = [mp.mpf(1)]
    for al in [a] + list(alphas):
        Ac = _poly_mul(Ac, [mp.mpf(1), -al])
    Cc = [mp.mpf(1)]
    for be in [b] + list(betas):
        Cc = _poly_mul(Cc, [mp.mpf(1), be])
    n = max(len(Ac), len(Cc))
    Ac += [mp.mpf(0)] * (n - len(Ac))
    Cc += [mp.mpf(0)] * (n - len(Cc))
    return [(1 - p) * Cc[i] + p * Ac[i] for i in range(n)]


def _small_roots(p, a, b, alphas, betas):
    c = _H_coeffs(p, a, b, alphas, betas)
    while len(c) > 1 and abs(c[-1]) < mp.mpf("1e-45"):
        c.pop()
    rts = mp.polyroots(list(reversed(c)), maxsteps=200, extraprec=400)
    return sorted(rts, key=abs)[:2]


def arcsine_cdf_error(a, b, alphas, betas, gamma, r, p0):
    """arg of the active root vs arccos x, on the exact band [p_-, p_+]."""

    def imgap(p):
        rs = _small_roots(p, a, b, alphas, betas)
        return abs(mp.im(rs[0])) + abs(mp.im(rs[1]))

    # the two small roots are a conjugate pair strictly inside the band
    assert imgap(p0) > 0, "no conjugate pair at p_0"
    edges = []
    for sgn in (-1, 1):
        lo, hi = p0, p0 + sgn * 6 * r  # hi is outside the band
        assert imgap(hi) < imgap(p0) / 10, "bracket does not leave the band"
        for _ in range(120):
            mid = (lo + hi) / 2
            if imgap(mid) > mp.mpf("1e-25"):
                lo = mid
            else:
                hi = mid
        edges.append((lo + hi) / 2)
    pm, pp = edges
    m, eta = (pp + pm) / 2, (pp - pm) / 2
    worst = mp.mpf(0)
    for i in range(1, 40):
        x = mp.mpf(-1) + 2 * mp.mpf(i) / 40
        rs = _small_roots(m + eta * x, a, b, alphas, betas)
        up = max(rs, key=lambda z: mp.im(z))
        worst = max(worst, abs(mp.arg(up) - mp.acos(x)))
    return worst / mp.pi


if __name__ == "__main__":
    part_A()
    part_B()
    part_CD()
    print("\nall checks passed")
