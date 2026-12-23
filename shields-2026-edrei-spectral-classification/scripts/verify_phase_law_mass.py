#!/usr/bin/env python3
r"""Paper section 8 (Exterior inverse-root envelopes and Riesz measures) -- sec:riesz.

Referee objection to cor:phase-density.  The printed proof deduces
\vartheta_k' < 0 from lem:circular-rigidity, i.e. from

    d/dtheta log|f(r e^{i theta})| > 0      (FIXED radius r),          (A)

but what is needed is the sign of d/dp arg zeta_k(p) ALONG the level curve
f(zeta_k(p)) = 1 - 1/p.  Those are different derivatives, so (A) does not
supply the conclusion.

The repair uses machinery already in the paper.  With

    q(p) = (1-p)/p,        f(zeta) = 1 - 1/p = -q(p),
    R(z) = -z f'(z)/f(z)                          (eq:PickR)

implicit differentiation in p gives

    zeta'/zeta = -(q'/q) * 1/R(zeta).                                  (B)

lem:pick-rigidity already proves Im R > 0 on the upper half-plane, and
q'/q < 0 on (0,1), so

    d/dp arg zeta_k(p) = Im(zeta'/zeta) = -(q'/q) * Im(1/R(zeta)) < 0,  (C)

because Im(1/R) = -Im R/|R|^2 < 0 when Im R > 0.

This script asserts, on the self-dual geometric q-model of thm:q-rank-order
(truncated, so f is a genuine rational Schoenberg-Edrei symbol):

  (1) Im R(z) > 0 strictly on a grid in the open upper half-plane;
  (2) identity (B), against a central finite difference of zeta_k(p);
  (3) d/dp arg zeta_k(p) < 0 across the whole rank-k band, at k = 1 and 3;
  (4) the two derivatives in the referee's objection genuinely differ:
      the fixed-radius derivative (A) is NOT equal to d/dp arg zeta_k, so
      (A) cannot be substituted for (C);
  (5) the phase-law endpoint orientation of cor:phase-density,
      vartheta_k(p_{k,+}) = 0 and vartheta_k(p_{k,-}) = pi;
  (6) total mass one:  (vartheta_k(p_{k,-}) - vartheta_k(p_{k,+}))/pi = 1.

Everything printed is asserted.  Exit 1 on any failure.
"""
import sys

import mpmath as mp

mp.mp.dps = 40

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------------------
# The symbol.  q-model truncated at M factors:
#   f(t) = prod_{m=0}^{M-1} (1 - q^m t) / prod_{m=0}^{M-1} (1 + q^m t).
# Numerator zeros x_i = q^{-i} (i = 0..M-1); poles at -q^{-j}.
# ---------------------------------------------------------------------------
QQ = mp.mpf(1) / 2
M = 14


def alphas():
    return [QQ**m for m in range(M)]


def betas():
    return [QQ**m for m in range(M)]


def f(t):
    num = mp.mpf(1)
    den = mp.mpf(1)
    for a in alphas():
        num *= 1 - a * t
    for b in betas():
        den *= 1 + b * t
    return num / den


def fprime(t):
    # f'/f = -sum a/(1-a t) - sum b/(1+b t)
    s = mp.mpf(0)
    for a in alphas():
        s -= a / (1 - a * t)
    for b in betas():
        s -= b / (1 + b * t)
    return f(t) * s


def Rpick(z):
    """R(z) = -z f'(z)/f(z) of eq:PickR, evaluated from the product form."""
    s = mp.mpf(0)
    for a in alphas():
        s -= a / (1 - a * z)
    for b in betas():
        s -= b / (1 + b * z)
    return -z * s


def poly_from_roots_scaled(coeffsA, coeffsC, p):
    """H_p = (1-p) C + p A, as a coefficient list (highest degree first)."""
    n = max(len(coeffsA), len(coeffsC))
    A = [mp.mpf(0)] * (n - len(coeffsA)) + list(coeffsA)
    C = [mp.mpf(0)] * (n - len(coeffsC)) + list(coeffsC)
    return [(1 - p) * c + p * a for a, c in zip(A, C)]


def expand(roots_lin):
    """Expand prod (1 + c_i t) into coefficients, highest power of t first."""
    coeffs = [mp.mpf(1)]  # constant term only, ascending
    for c in roots_lin:
        new = [mp.mpf(0)] * (len(coeffs) + 1)
        for i, v in enumerate(coeffs):
            new[i] += v
            new[i + 1] += v * c
        coeffs = new
    return list(reversed(coeffs))  # descending


A_COEFFS = expand([-a for a in alphas()])  # prod (1 - a t)
C_COEFFS = expand([b for b in betas()])  # prod (1 + b t)


def level_roots(p):
    """Zeros of H_p, sorted by increasing modulus."""
    co = poly_from_roots_scaled(A_COEFFS, C_COEFFS, p)
    rts = mp.polyroots(co, maxsteps=300, extraprec=400)
    return sorted(rts, key=lambda r: abs(r))


def active_pair(p, k):
    """Ranks k, k+1 (1-based) level roots; return the upper-half-plane member."""
    r = level_roots(p)
    t1, t2 = r[k - 1], r[k]
    return t1 if mp.im(t1) > 0 else t2, t1, t2


def theta_k(p, k):
    z, _, _ = active_pair(p, k)
    return mp.arg(z)


# ---------------------------------------------------------------------------
# critical points tau_{k,pm} and band endpoints p_{k,pm}  (eq:pkpm)
# ---------------------------------------------------------------------------
def _bisect_fprime(lo, hi):
    """Bracketed root of f' in (lo,hi).  A secant solver drifts to a neighboring
    critical point here (f' has one zero in every zero-pole gap), so the bracket
    is mandatory: lem:rank-critical-points pins tau_{k,pm} to a specific gap."""
    flo, fhi = fprime(lo), fprime(hi)
    assert flo * fhi < 0, f"no sign change of f' on ({lo},{hi})"
    for _ in range(200):
        mid = (lo + hi) / 2
        if fprime(mid) * flo <= 0:
            hi = mid
        else:
            lo = mid
            flo = fprime(lo)
    return (lo + hi) / 2


def band_endpoints(k):
    xs = sorted([1 / a for a in alphas()])
    ys = sorted([1 / b for b in betas()])
    eps = mp.mpf(10) ** -20
    # tau_{k,+} in (x_k, x_{k+1}) of lem:rank-critical-points
    tau_p = _bisect_fprime(xs[k - 1] + eps, xs[k] - eps)
    # tau_{k,-} in (-y_{k+1}, -y_k)
    tau_m = _bisect_fprime(-ys[k] + eps, -ys[k - 1] - eps)
    p_p = 1 / (1 - f(tau_p))
    p_m = 1 / (1 - f(tau_m))
    return tau_m, tau_p, p_m, p_p


print("=" * 74)
print(f"symbol: truncated q-model, q={mp.nstr(QQ,4)}, M={M} factors each side")
print("=" * 74)

# ---------------------------------------------------------------------------
# (1) Pick property of R on the upper half-plane
# ---------------------------------------------------------------------------
print("\n-- (1) lem:pick-rigidity:  Im R(z) > 0 on the open upper half-plane --")
worst = None
for xr in [mp.mpf(v) / 4 for v in range(-40, 41, 3)]:
    for yi in [mp.mpf(1) / 100, mp.mpf(1) / 10, mp.mpf(1) / 2, mp.mpf(2), mp.mpf(8)]:
        v = mp.im(Rpick(mp.mpc(xr, yi)))
        if worst is None or v < worst[0]:
            worst = (v, xr, yi)
check(
    "Im R > 0 at every grid point of the open UHP",
    worst[0] > 0,
    f"min Im R = {mp.nstr(worst[0], 10)} at z = {mp.nstr(worst[1],6)}+{mp.nstr(worst[2],6)}i",
)

# ---------------------------------------------------------------------------
# (2),(3),(4) the implicit-differentiation identity and the sign
# ---------------------------------------------------------------------------
for k in (1, 3):
    tau_m, tau_p, p_m, p_p = band_endpoints(k)
    print(f"\n-- rank k={k}:  tau_-={mp.nstr(tau_m,10)}  tau_+={mp.nstr(tau_p,10)}")
    print(f"              p_-={mp.nstr(p_m,12)}   p_+={mp.nstr(p_p,12)}")
    check(f"k={k}: 0 < p_- < p_+ < 1", 0 < p_m < p_p < 1)

    # sample interior of the band
    ts = [mp.mpf(j) / 12 for j in range(1, 12)]
    ps = [p_m + t * (p_p - p_m) for t in ts]

    print("\n-- (2) identity  zeta'/zeta = -(q'/q)/R(zeta)  vs central difference --")
    worst_rel = mp.mpf(0)
    for p in ps[::3]:
        z, _, _ = active_pair(p, k)
        h = mp.mpf(10) ** -12
        zp, _, _ = active_pair(p + h, k)
        zm, _, _ = active_pair(p - h, k)
        num = (zp - zm) / (2 * h) / z  # finite-difference zeta'/zeta
        qp = (1 - p) / p
        qprime = -1 / p**2
        ana = -(qprime / qp) / Rpick(z)  # identity (B)
        rel = abs(num - ana) / abs(ana)
        worst_rel = max(worst_rel, rel)
        print(
            f"     p={mp.nstr(p,8)}  fd={mp.nstr(num,10)}  pick={mp.nstr(ana,10)}"
            f"  rel={mp.nstr(rel,4)}"
        )
    check(f"k={k}: identity (B) holds to 1e-6", worst_rel < mp.mpf(10) ** -6, f"max rel={mp.nstr(worst_rel,4)}")

    print("\n-- (3) d/dp arg zeta_k(p) < 0 across the band --")
    worst_d = None
    for p in ps:
        z, _, _ = active_pair(p, k)
        qp = (1 - p) / p
        qprime = -1 / p**2
        d = mp.im(-(qprime / qp) / Rpick(z))
        if worst_d is None or d > worst_d[0]:
            worst_d = (d, p)
    check(
        f"k={k}: phase derivative strictly negative on the band",
        worst_d[0] < 0,
        f"max d/dp arg zeta_k = {mp.nstr(worst_d[0], 10)} at p={mp.nstr(worst_d[1],8)}",
    )
    # and the density -vartheta'/pi is then positive
    check(f"k={k}: density -vartheta_k'/pi > 0", -worst_d[0] / mp.pi > 0)

    print("\n-- (4) the fixed-radius derivative is NOT the level-curve derivative --")
    p = ps[5]
    z, _, _ = active_pair(p, k)
    r = abs(z)
    th = mp.arg(z)
    hh = mp.mpf(10) ** -12
    fixed_radius = (
        mp.log(abs(f(r * mp.exp(mp.mpc(0, th + hh))))) - mp.log(abs(f(r * mp.exp(mp.mpc(0, th - hh)))))
    ) / (2 * hh)
    qp = (1 - p) / p
    qprime = -1 / p**2
    along_curve = mp.im(-(qprime / qp) / Rpick(z))
    print(f"     p={mp.nstr(p,8)}:  d/dtheta log|f(r e^{{i th}})| = {mp.nstr(fixed_radius,12)}")
    print(f"                  d/dp arg zeta_k(p)          = {mp.nstr(along_curve,12)}")
    check(
        f"k={k}: eq:angular-monotone quantity > 0 (lem:circular-rigidity holds)",
        fixed_radius > 0,
    )
    check(
        f"k={k}: the two derivatives are different quantities",
        abs(fixed_radius - along_curve) > mp.mpf(10) ** -3 * max(abs(fixed_radius), abs(along_curve)),
        "so lem:circular-rigidity cannot be substituted for the level-curve sign",
    )

    print("\n-- (5),(6) endpoint orientation and total mass --")
    eps = (p_p - p_m) * mp.mpf(10) ** -6
    th_hi = theta_k(p_p - eps, k)
    th_lo = theta_k(p_m + eps, k)
    print(f"     vartheta_k(p_+ - eps) = {mp.nstr(th_hi,10)}   (-> 0)")
    print(f"     vartheta_k(p_- + eps) = {mp.nstr(th_lo,10)}   (-> pi)")
    check(f"k={k}: vartheta_k -> 0 at p_+", abs(th_hi) < mp.mpf(1) / 100, f"={mp.nstr(th_hi,6)}")
    check(
        f"k={k}: vartheta_k -> pi at p_-",
        abs(th_lo - mp.pi) < mp.mpf(1) / 100,
        f"={mp.nstr(th_lo,6)}",
    )
    mass = (th_lo - th_hi) / mp.pi
    check(f"k={k}: total mass (vartheta(p_-)-vartheta(p_+))/pi = 1", abs(mass - 1) < mp.mpf(1) / 100, f"={mp.nstr(mass,8)}")

print("\n" + "=" * 74)
if FAIL:
    print(f"FAILED: {len(FAIL)} check(s): {FAIL}")
    sys.exit(1)
print("ALL CHECKS PASSED")
print("Conclusion: cor:phase-density's sign is correct, but the printed route")
print("through lem:circular-rigidity is not the derivative required; the")
print("implicit-differentiation route (B)-(C) through eq:PickR supplies it.")
