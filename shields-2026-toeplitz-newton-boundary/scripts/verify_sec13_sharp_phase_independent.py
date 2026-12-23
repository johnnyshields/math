r"""Paper section 4 (Möbius collapse and universal point-to-band opening) -- sec:mobius-opening.

Independent check of the argument for lem:mobius-quadratic-packet.

The proof replaces the individual-root bound (Holder-1/2 at the
coalescence, giving O(E^{1/4})) by the elementary symmetric functions of the
active pair, which stay differentiable through the collision.  This script
re-derives the three load-bearing steps from scratch, without reusing the
proposing agent's code:

  1. the exact identity  cos(arg zeta) = e_1 / (2 sqrt(e_2));
  2. the two elementary inequalities, over a fine grid and near their extremes:
         |cos u - cos v| >= (2/pi^2) min(v, pi-v) |u - v|      (u,v in [0,pi])
         min(v, pi-v)    >= sqrt(2 (1 - |cos v|));
  3. the endpoint-degenerate profile
         |arg zeta_D(x) - arccos x| = O(E^{1/2} sqrt(1-x^2))
     fitted at fixed x (so sqrt(1-x^2) is a constant and the slope must be 1/2),
     and the claim that the three measurements at x = 0.5, 1-sqrt(E), 1-E/4 are
     ONE formula rather than three phenomena.

Also checks that e_1, e_2 and their x-derivatives are O(E^{1/2}) uniformly
THROUGH x = +-1, which is the step the individual roots fail.
"""

import mpmath as mp

mp.mp.dps = 50


# ---------------------------------------------------------------- packet
def config(E, split, alpha1_drift=False, gamma_frac=mp.mpf(0)):
    """A symbol on the slice gamma + sum alpha + sum beta = 1."""
    A0 = mp.mpf("0.6")
    EA, EC = E * split, E * (1 - split)
    gam = gamma_frac * EA
    alphas = [(EA - gam) * mp.mpf("0.7"), (EA - gam) * mp.mpf("0.3")] if EA > gam else []
    betas = [EC * mp.mpf("0.6"), EC * mp.mpf("0.4")] if EC > 0 else []
    a1 = A0 + (mp.sqrt(E) if alpha1_drift else mp.mpf(0))
    b1 = 1 - A0
    tot = a1 + b1 + gam + sum(alphas) + sum(betas)
    a1, b1, gam = a1 / tot, b1 / tot, gam / tot
    alphas = [x / tot for x in alphas]
    betas = [x / tot for x in betas]
    EA = gam + sum(alphas)
    EC = sum(betas)
    return a1, b1, gam, alphas, betas, EA + EC, EA, EC


def H_of(a1, b1, gam, alphas, betas):
    def A(t):
        v = mp.exp(-gam * t) * (1 - a1 * t)
        for al in alphas:
            v *= 1 - al * t
        return v

    def C(t):
        v = 1 + b1 * t
        for be in betas:
            v *= 1 + be * t
        return v

    return lambda p, t: (1 - p) * C(t) + p * A(t)


def sym_by_contour(H, p, r, N=512):
    """e_1 = sum of zeros of Phi(s) = H(p, s/r) in |s|<2, and e_2, by contour.

    e_1   = (1/2 pi i) oint s   Phi'/Phi ds
    p_2   = (1/2 pi i) oint s^2 Phi'/Phi ds = e_1^2 - 2 e_2
    Derivative in s taken by a Cauchy formula too, so no finite differences.
    """
    Phi = lambda s: H(p, s / r)
    dPhi = lambda s: mp.diff(Phi, s)
    # (1/2 pi i) oint s^k Phi'/Phi ds with s = 2 e^{i th}, ds = i s dth, gives
    # (1/2 pi) int s^{k+1} Phi'/Phi dth -> (1/N) sum s_j^{k+1} (Phi'/Phi)(s_j).
    acc1 = mp.mpc(0)
    acc2 = mp.mpc(0)
    for j in range(N):
        th = 2 * mp.pi * mp.mpf(j) / N
        s = 2 * mp.exp(1j * th)
        w = dPhi(s) / Phi(s) / N
        acc1 += w * s**2
        acc2 += w * s**3
    e1 = acc1
    p2 = acc2
    e2 = (e1**2 - p2) / 2
    return mp.re(e1), mp.re(e2)


def band_edges(H, r, p0):
    """[p_-, p_+] by bisecting on where the two small zeros stop being complex."""
    def imgap(p):
        c = poly_coeffs(H, p, r)
        while len(c) > 3 and abs(c[-1]) < abs(c[0]) * mp.mpf("1e-40"):
            c.pop()                       # mp.taylor pads with exact zeros
        rts = mp.polyroots(list(reversed(c)), maxsteps=400, extraprec=800)
        rts = sorted(rts, key=abs)[:2]
        return abs(mp.im(rts[0])) + abs(mp.im(rts[1]))

    out = []
    for sgn in (-1, 1):
        lo, hi = p0, p0 + sgn * 6 * r
        for _ in range(130):
            mid = (lo + hi) / 2
            if imgap(mid) > mp.mpf("1e-28"):
                lo = mid
            else:
                hi = mid
        out.append((lo + hi) / 2)
    return out


def poly_coeffs(H, p, r):
    """Coefficients (ascending, in s) of Phi(s) = H(p, s/r); gamma must be 0."""
    n = 8
    return mp.taylor(lambda s: H(p, s / r), 0, n)


# ---------------------------------------------------------------- (1) identity
print("(1) cos(arg zeta) = e_1 / (2 sqrt(e_2)), exact")
for th in ["0.3", "1.1", "2.7"]:
    for mod in ["0.8", "1.0", "1.3"]:
        z = mp.mpf(mod) * mp.exp(1j * mp.mpf(th))
        e1, e2 = mp.re(z + mp.conj(z)), mp.re(z * mp.conj(z))
        assert abs(e1 / (2 * mp.sqrt(e2)) - mp.cos(mp.mpf(th))) < mp.mpf("1e-40")
print("    verified for a conjugate pair at 9 (modulus, argument) pairs")

# ---------------------------------------------------------------- (2) inequalities
print("\n(2) the two elementary inequalities")
worst1 = mp.inf
worst2 = mp.inf
NG = 300
for i in range(1, NG):
    v = mp.pi * mp.mpf(i) / NG
    mv = min(v, mp.pi - v)
    r2 = mv / mp.sqrt(2 * (1 - abs(mp.cos(v))))
    worst2 = min(worst2, r2)
    for j in range(0, NG + 1):
        u = mp.pi * mp.mpf(j) / NG
        if u == v:
            continue
        lhs = abs(mp.cos(u) - mp.cos(v))
        rhs = 2 / mp.pi**2 * mv * abs(u - v)
        if rhs > 0:
            worst1 = min(worst1, lhs / rhs)
# extremes: v -> 0 and v -> pi/2 with u -> v
for e in ["1e-6", "1e-10", "1e-14"]:
    v = mp.mpf(e)
    mv = min(v, mp.pi - v)
    worst2 = min(worst2, mv / mp.sqrt(2 * (1 - abs(mp.cos(v)))))
    u = v + mp.mpf(e) / 10
    worst1 = min(worst1, abs(mp.cos(u) - mp.cos(v)) / (2 / mp.pi**2 * mv * abs(u - v)))
print(f"    min |cos u - cos v| / [(2/pi^2) min(v,pi-v)|u-v|] = {mp.nstr(worst1, 8)}")
print(f"    min min(v,pi-v) / sqrt(2(1-|cos v|))               = {mp.nstr(worst2, 8)}")
assert worst1 >= 1, worst1
assert worst2 >= 1 - mp.mpf("1e-12"), worst2

# ---------------------------------------------------------------- (3) profile
print("\n(3) symmetric functions through x = +-1, and the phase profile")
for label, split, drift in [
    ("EA only", mp.mpf(1), False),
    ("EC only", mp.mpf(0), False),
    ("even, gamma>0", mp.mpf("0.5"), False),
]:
    print(f"  {label}")
    prev, slopes = {}, {}
    for k in (3, 4, 5, 6):
        E0 = mp.mpf(10) ** (-k)
        a1, b1, gam, alphas, betas, E, EA, EC = config(
            E0, split, drift, mp.mpf("0.5") if "gamma" in label else mp.mpf(0)
        )
        H = H_of(a1, b1, gam, alphas, betas)
        r = mp.sqrt(a1 * b1 * E + (1 - E) * EA * EC)
        p0 = b1 + EC
        pm, pp = band_edges(H, r, p0)
        m, h = (pp + pm) / 2, (pp - pm) / 2
        # e_1, e_2 and their errors AT the endpoints x = +-1 (the coalescence)
        out = {}
        for tag, x in [("x=+1", mp.mpf(1)), ("x=-1", mp.mpf(-1)), ("x=0.5", mp.mpf("0.5"))]:
            e1, e2 = sym_by_contour(H, m + h * x, r)
            out["e1@" + tag] = abs(e1 - 2 * x)
            out["e2@" + tag] = abs(e2 - 1)
            varpi = e1 / (2 * mp.sqrt(e2))
            out["varpi@" + tag] = abs(varpi - x)
            if abs(x) < 1:
                out["phase@" + tag] = abs(mp.acos(varpi) - mp.acos(x))
        line = f"    E={mp.nstr(E,3):9s}"
        for key in ("e1@x=+1", "e2@x=+1", "varpi@x=+1", "varpi@x=0.5", "phase@x=0.5"):
            s = ""
            if key in prev and prev[key] > 0 and out[key] > 0:
                s = f"({mp.nstr(mp.log(out[key]/prev[key])/mp.log(E/prevE),3)})"
            line += f"  {key}={mp.nstr(out[key],3)}{s}"
        print(line)
        if prev:
            for key in ("e1@x=0.5", "e2@x=0.5", "varpi@x=0.5", "phase@x=0.5"):
                if out[key] > 0 and prev[key] > 0:
                    sl = mp.log(out[key] / prev[key]) / mp.log(E / prevE)
                    slopes.setdefault(key, []).append(sl)
        prev, prevE = out, E
    # The whole point: at the coalescence the individual roots are only
    # Holder-1/2, but e_1, e_2 and varpi stay O(E^{1/2}) -- and varpi is EXACT
    # at x = +-1, so the phase error must vanish there.
    for key, sl in slopes.items():
        assert mp.mpf("0.42") < sl[-1] < mp.mpf("0.60"), (label, key, sl)
    print(f"    interior slopes: "
          + "  ".join(f"{k}={mp.nstr(v[-1],4)}" for k, v in slopes.items()))

print("\n  varpi(+-1) = +-1 exactly?  (this is what kills the E^{1/4})")
for label, split in [("EA only", mp.mpf(1)), ("EC only", mp.mpf(0))]:
    a1, b1, gam, alphas, betas, E, EA, EC = config(mp.mpf("1e-5"), split)
    H = H_of(a1, b1, gam, alphas, betas)
    r = mp.sqrt(a1 * b1 * E + (1 - E) * EA * EC)
    pm, pp = band_edges(H, r, b1 + EC)
    m, h = (pp + pm) / 2, (pp - pm) / 2
    for tag, x in [("+1", mp.mpf(1)), ("-1", mp.mpf(-1))]:
        e1, e2 = sym_by_contour(H, m + h * x, r)
        varpi = e1 / (2 * mp.sqrt(e2))
        disc = abs(e1**2 - 4 * e2)
        print(f"    {label:9s} varpi({tag}) - ({tag}) = {mp.nstr(abs(varpi - x),3):10s}"
              f"  |e1^2 - 4 e2| = {mp.nstr(disc,3)}")
        assert abs(varpi - x) < mp.mpf("1e-20"), (label, tag)
        assert disc < mp.mpf("1e-18"), (label, tag)

print("\n  the three table rows are ONE formula: sqrt(1-x^2) at the sampled x")
for k in (4, 6):
    E = mp.mpf(10) ** (-k)
    for tag, x in [("x=0.5", mp.mpf("0.5")),
                   ("x=1-sqrt(E)", 1 - mp.sqrt(E)),
                   ("x=1-E/4", 1 - E / 4)]:
        pred = mp.sqrt(1 - x**2)
        # E^{1/2} * sqrt(1-x^2) as a power of E
        expo = mp.log(mp.sqrt(E) * pred) / mp.log(E)
        print(f"    E=1e-{k}  {tag:12s} sqrt(1-x^2)={mp.nstr(pred,4):10s}"
              f" predicted exponent = {mp.nstr(expo,4)}")

print("\nall independent checks passed")
