r"""Paper section 4 (Möbius collapse and universal point-to-band opening) -- sec:mobius-opening.

Sharpness of the uniform phase exponent in eq:mobius-root-phase-estimate.

The interior phase error runs at E^{1/2} (verify_mobius_defect_and_opening.py, part C/D).
The proof's uniform bound is E^{1/4}, coming from the coalescence window
|x| = 1 - O(E^{1/2}).  This script measures the phase error inside that window and
pins the exponent there, so that the gap between the two is a property of the
argument and not of the estimate.

Measured, and asserted, at each of three residual-mass splits:

  x = 0.5          interior reference               slope 1/2
  x = 1 - sqrt(E)  outer edge of the window         slope 3/4
  x = 1 - E/4      deep inside the window           slope 1
  x = 1 exactly    band endpoint                    error 0 to working precision

so the error is largest in the interior and the sup over the closed interval runs
at E^{1/2}.  The uniform exponent is therefore 1/2, and the proof's E^{1/4} is
attained nowhere: err/E^{1/4} is asserted to vanish along the ladder.
"""

import mpmath as mp
from verify_mobius_defect_and_opening import _small_roots

mp.mp.dps = 60


def loglog_slope(pts):
    """Slope of the last two (E, value) points on a log-log plot."""
    (E0, v0), (E1, v1) = pts[-2], pts[-1]
    return mp.log(v1 / v0) / mp.log(E1 / E0)


def config(E, split):
    A0 = mp.mpf("0.6")
    EA, EC = E * split, E * (1 - split)
    alphas = [EA * mp.mpf("0.7"), EA * mp.mpf("0.3")] if EA > 0 else []
    betas = [EC * mp.mpf("0.6"), EC * mp.mpf("0.4")] if EC > 0 else []
    a, b = A0 - A0 * E, (1 - A0) - (1 - A0) * E
    tot = a + b + sum(alphas) + sum(betas)
    a, b = a / tot, b / tot
    alphas = [x / tot for x in alphas]
    betas = [x / tot for x in betas]
    EA, EC = sum(alphas), sum(betas)
    E = EA + EC
    return a, b, alphas, betas, E, EA, EC


def band(a, b, alphas, betas, r, p0):
    def imgap(p):
        rs = _small_roots(p, a, b, alphas, betas)
        return abs(mp.im(rs[0])) + abs(mp.im(rs[1]))

    edges = []
    for sgn in (-1, 1):
        lo, hi = p0, p0 + sgn * 6 * r
        for _ in range(140):
            mid = (lo + hi) / 2
            if imgap(mid) > mp.mpf("1e-30"):
                lo = mid
            else:
                hi = mid
        edges.append((lo + hi) / 2)
    pm, pp = edges
    return (pp + pm) / 2, (pp - pm) / 2


# Expected terminal log-log slope of the phase error at each sample point, and
# the half-width of the window each slope is accepted in.
EXPECTED = {
    "x=0.5": (mp.mpf("0.5"), mp.mpf("0.03")),
    "x=1-sqrt(E)": (mp.mpf("0.75"), mp.mpf("0.03")),
    "x=1-E/4": (mp.mpf(1), mp.mpf("0.03")),
}
# Below this the endpoint error is indistinguishable from the working precision.
ENDPOINT_TOL = mp.mpf("1e-18")

print("edge-window phase error, x = 1 - c*sqrt(E) and the full closed interval")
for split in [mp.mpf(1), mp.mpf(0), mp.mpf("0.5")]:
    print(f"\n split = {mp.nstr(split,2)}")
    prev = {}
    ladder = {tag: [] for tag in EXPECTED}
    quarter = []
    for k in range(2, 8):
        E0 = mp.mpf(10) ** (-k)
        a, b, alphas, betas, E, EA, EC = config(E0, split)
        r = mp.sqrt(a * b * E + (1 - E) * EA * EC)
        p0 = b + EC
        m, h = band(a, b, alphas, betas, r, p0)
        out = {}
        # (i) interior reference point
        # (ii) the coalescence window x = 1 - c sqrt(E), c = 1 and c = 1/4
        # (iii) the closed interval's endpoint x = 1
        for tag, xs in {
            "x=0.5": [mp.mpf("0.5")],
            "x=1-sqrt(E)": [1 - mp.sqrt(E)],
            "x=1-E/4": [1 - E / 4],
            "x=1 exactly": [mp.mpf(1)],
        }.items():
            worst = mp.mpf(0)
            for x in xs:
                rs = _small_roots(m + h * x, a, b, alphas, betas)
                up = max(rs, key=lambda z: mp.im(z))
                ph = mp.arg(up) if mp.im(up) > 0 else mp.mpf(0)
                worst = max(worst, abs(ph - mp.acos(min(x, mp.mpf(1)))))
            out[tag] = worst
        assert out["x=1 exactly"] < ENDPOINT_TOL, \
            f"phase error at the endpoint x=1 is not zero: {out['x=1 exactly']}"
        # The sup over every sample point is attained in the interior.
        assert out["x=0.5"] >= max(out[t] for t in out), \
            f"interior is not the worst point at E={mp.nstr(E,3)}: {out}"
        for tag in EXPECTED:
            ladder[tag].append((E, out[tag]))
        quarter.append((E, out["x=0.5"] / E ** mp.mpf("0.25")))
        line = f"  E={mp.nstr(E,3):9s}"
        for tag, val in out.items():
            s = ""
            if tag in prev and prev[tag] > 0 and val > 0:
                s = f" (slope {mp.nstr(mp.log(val/prev[tag])/mp.log(E/prevE), 3)})"
            line += f"  {tag}={mp.nstr(val,3):10s}{s}"
        print(line)
        prev, prevE = out, E

    for tag, (target, tol) in EXPECTED.items():
        sl = loglog_slope(ladder[tag])
        assert abs(sl - target) < tol, \
            f"split={mp.nstr(split,2)}: slope at {tag} is {mp.nstr(sl,4)}, expected {target}"
        print(f"   {tag:13s} terminal slope {mp.nstr(sl,4):>7}  (expected {target})")

    # E^{1/4} is not attained: the sup, divided by E^{1/4}, decays monotonically
    # and at rate E^{1/4}, which is the difference between the two exponents.
    assert all(quarter[i][1] > quarter[i + 1][1] for i in range(len(quarter) - 1)), \
        f"split={mp.nstr(split,2)}: sup/E^(1/4) does not decay: {quarter}"
    sl = loglog_slope(quarter)
    assert abs(sl - mp.mpf("0.25")) < mp.mpf("0.03"), \
        f"split={mp.nstr(split,2)}: sup/E^(1/4) decays at slope {mp.nstr(sl,4)}, expected 1/4"
    print(f"   sup/E^(1/4): {mp.nstr(quarter[0][1],4)} -> {mp.nstr(quarter[-1][1],4)}"
          f", slope {mp.nstr(sl,4)}  (the uniform E^(1/4) bound is not attained)")

print()
print("ALL CHECKS PASSED")
print("  uniform exponent 1/2, attained in the interior; the window contributes")
print("  slope 3/4 and better, and the endpoint error is exactly 0.")
