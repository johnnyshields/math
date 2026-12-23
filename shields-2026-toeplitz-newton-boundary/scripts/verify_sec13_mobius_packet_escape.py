r"""Paper section 4 (Mobius opening) -- lem:mobius-quadratic-packet.

Where the packet goes as E(D) -> 0, and which clause of hyp:appNF-packet fails.

eq:mobius-edge-expansion asserts tau_pm = +-r^{-1}(1 + O(E^{1/2})) with r^2 of
eq:mobius-p0-r, and the proof of lem:mobius-quadratic-packet states that every
residual zero and pole has modulus at least E^{-1} while |tau_pm| ~ E^{-1/2}.
Both are checked here on an explicit transverse approach, together with

  - the band width identity eq:width-defect, p_+ - p_- = 4 sqrt(d_2^2 - d_1 d_3)/d_1^2;
  - r^2 - mathfrak d of eq:mobius-defect -> 0;
  - the separation ratio min|residual| / |tau_pm|, which DIVERGES like E^{-1/2}.

The last quantity is the one that bears on the wording of sec:conclusion.  The
two active critical points run off to infinity, so no fixed disk V about a fixed
tau != 0 contains them and hyp:appNF-packet(1)-(2) fails; but they stay isolated
from the residual spectrum by a diverging factor, so the failing clause is that
the packet is not at a fixed finite point, not that it fails to be isolated.

Approach used (gamma = 0, one residual parameter on each side, slice
eq:normalized-slice with d_1 = 1):

    alpha_1 = beta_1 = (1-E)/2,  alpha_2 = beta_2 = E/2,
    A(t) = (1 - alpha_1 t)(1 - alpha_2 t),  C(t) = (1 + beta_1 t)(1 + beta_2 t),
    f = A/C,  H_p = (1-p)C + pA.
"""
import mpmath as mp

mp.mp.dps = 50


def family(E):
    """alpha and beta lists for the transverse approach at residual mass E."""
    a1 = (1 - E) / 2
    b1 = (1 - E) / 2
    return [a1, E / 2], [b1, E / 2]


def f_ratio(alphas, betas):
    A = lambda t: (1 - alphas[0] * t) * (1 - alphas[1] * t)
    C = lambda t: (1 + betas[0] * t) * (1 + betas[1] * t)
    return A, C, (lambda t: A(t) / C(t))


def taylor_d(alphas, betas, upto=3):
    """d_n from eq:fAC: f(t) = D(-t), so D(z) = sum d_n z^n with f(t)=D(-t)."""
    A, C, f = f_ratio(alphas, betas)
    return [mp.taylor(lambda z: f(-z), 0, upto)[n] for n in range(upto + 1)]


def critical_points(alphas, betas):
    """Real critical points of f with f < 0, one per half-axis (radial rank one).

    tau_+ lies in the first positive zero gap (1/alpha_1, 1/alpha_2),
    tau_- in the first negative pole gap (-1/beta_2, -1/beta_1).
    """
    A, C, f = f_ratio(alphas, betas)
    # f' = 0 iff A'C - AC' = 0, a polynomial of degree at most 2; solve it exactly
    # rather than by search, since 1/alpha_2 ~ 2/E puts the roots far apart.
    num = lambda t: mp.diff(A, t) * C(t) - A(t) * mp.diff(C, t)
    coeffs = mp.taylor(num, 0, 2)[::-1]
    roots = [mp.re(z) for z in mp.polyroots(coeffs) if abs(mp.im(z)) < mp.mpf("1e-30")]
    tp = min(z for z in roots if z > 0)
    tm = max(z for z in roots if z < 0)
    assert 1 / alphas[0] < tp < 1 / alphas[1], (tp, 1 / alphas[0], 1 / alphas[1])
    assert -1 / betas[1] < tm < -1 / betas[0], (tm, betas)
    assert f(tp) < 0 and f(tm) < 0, (f(tp), f(tm))
    return tp, tm


print("=" * 96)
print("Mobius approach E -> 0:  |tau_pm| ~ E^{-1/2},  residual modulus >= E^{-1}")
print("=" * 96)
hdr = f"{'E':>10} {'tau_+':>14} {'r^-1':>14} {'|tau_+|*sqrt(E)':>17} {'sep ratio':>12} {'p_+-p_-':>12} {'4 sqrt(d)':>12}"
print(hdr)

rows = []
for k in range(2, 15):
    E = mp.mpf(2) ** (-k)
    alphas, betas = family(E)
    A, C, f = f_ratio(alphas, betas)

    E_A, E_C = alphas[1], betas[1]
    r = mp.sqrt(alphas[0] * betas[0] * E + (1 - E) * E_A * E_C)   # eq:mobius-p0-r
    p0 = betas[0] + E_C

    tp, tm = critical_points(alphas, betas)
    pp = 1 / (1 - f(tp))          # q = -f(tau), p = 1/(1+q)
    pm_ = 1 / (1 - f(tm))
    p_plus, p_minus = max(pp, pm_), min(pp, pm_)

    residual = min(1 / alphas[1], 1 / betas[1])
    sep = residual / max(abs(tp), abs(tm))

    d = taylor_d(alphas, betas)
    assert abs(d[1] - 1) < mp.mpf("1e-30"), d[1]        # eq:normalized-slice
    defect = (d[2] ** 2 - d[1] * d[3]) / d[1] ** 4      # eq:mobius-defect
    width_pred = 4 * mp.sqrt(d[2] ** 2 - d[1] * d[3]) / d[1] ** 2   # eq:width-defect

    print(
        f"{mp.nstr(E,4):>10} {mp.nstr(tp,7):>14} {mp.nstr(1/r,7):>14} "
        f"{mp.nstr(abs(tp)*mp.sqrt(E),7):>17} {mp.nstr(sep,7):>12} "
        f"{mp.nstr(p_plus-p_minus,7):>12} {mp.nstr(width_pred,7):>12}"
    )
    rows.append((E, tp, tm, r, p0, p_plus, p_minus, residual, sep, defect, width_pred))

print()

# 1.  tau_pm = +- r^{-1}(1 + O(E^{1/2})) -- eq:mobius-edge-expansion.
for E, tp, tm, r, p0, pP, pM, res, sep, defect, wpred in rows:
    for tau, sign in ((tp, 1), (tm, -1)):
        rel = abs(tau * r - sign) / mp.sqrt(E)
        assert rel < 3, (E, tau, r, rel)
print("eq:mobius-edge-expansion  tau_pm = +-r^{-1}(1+O(E^{1/2})): OK")

# 2.  The packet position DIVERGES: |tau_pm| -> infinity like E^{-1/2}.
Es = [row[0] for row in rows]
tps = [abs(row[1]) for row in rows]
slope = (mp.log(tps[-1]) - mp.log(tps[-2])) / (mp.log(Es[-1]) - mp.log(Es[-2]))
print(f"log|tau_+| / log E slope = {mp.nstr(slope, 8)}  (predicted -1/2)")
assert abs(slope + mp.mpf(1) / 2) < mp.mpf("0.02"), slope
assert tps[-1] > tps[0] * 10, (tps[0], tps[-1])
print("the two active critical points escape to infinity: OK")

# 3.  ... while staying isolated from the residual spectrum by a DIVERGING factor.
seps = [row[8] for row in rows]
for a, b in zip(seps, seps[1:]):
    assert b > a, (a, b)
sep_slope = (mp.log(seps[-1]) - mp.log(seps[-2])) / (mp.log(Es[-1]) - mp.log(Es[-2]))
print(f"separation ratio slope   = {mp.nstr(sep_slope, 8)}  (predicted -1/2)")
assert abs(sep_slope + mp.mpf(1) / 2) < mp.mpf("0.02"), sep_slope
assert seps[-1] > 5, seps[-1]
print("residual/packet modulus ratio diverges: the packet is isolated, not un-isolated")

# 4.  eq:width-defect against the measured band width, and r^2 against mathfrak d.
for E, tp, tm, r, p0, pP, pM, res, sep, defect, wpred in rows:
    assert abs((pP - pM) - wpred) < 4 * E, (E, pP - pM, wpred)
    assert abs((pP - pM) - 4 * r) < 4 * E, (E, pP - pM, 4 * r)
    assert abs(r ** 2 - defect) < 3 * E ** mp.mpf("1.5"), (E, r ** 2, defect)
    assert abs(((pP + pM) / 2) - p0) < 4 * E, (E, (pP + pM) / 2, p0)
print("eq:width-defect, p_pm = p_0 +- 2r + O(E), and r^2 - mathfrak d -> 0: OK")

print()
print("PASS verify_sec13_mobius_packet_escape")
