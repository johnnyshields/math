r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles.

thm:coalescence's final clause
"large separation resolves the profile into a quadratic sinc edge".

Checks, at 50 dps with mpmath only:

  (A) eq:Es evaluated by direct contour integration equals the residue sum
      sum_j e^{z_j}/P'_s(z_j), i.e. the first divided difference of exp at the
      roots of P_s + u.  Holds identically in u -- no limit involved.
  (B) eq:two-factor-profile: for m=2, s=(-sigma,sigma),
      Phi_sigma(u) = (sigma/sinh sigma) * sinh sqrt(sigma^2-u)/sqrt(sigma^2-u).
  (C) eq:two-factor-roots: the zeros are exactly u_j = sigma^2 + pi^2 j^2, and
      j >= 1 is required -- u_0 = sigma^2 is NOT a zero (the display omits the
      range of j).
  (D) the recentering u = sigma^2 + v gives
      Phi_sigma(sigma^2+v)/Phi_sigma(sigma^2) = sin(sqrt v)/sqrt v
      EXACTLY, for every sigma > 0.  So at m=2 the "quadratic sinc edge" needs
      no large-separation limit at all.
  (E) the general-m content that "large separation" must mean: with m=3 and
      s = (-L, -sigma, sigma), the profile in the RESCALED variable u = L*uhat
      converges to the m=2 profile at rate O(1/L):
          Phi_s(L*uhat) = Phi_sigma(uhat) + O(1/L)
      and only then does (D) apply.  The scaling factor L (the product of the
      separating roots) is what the theorem's sentence omits.
"""

import mpmath as mp

mp.mp.dps = 50

TOL = mp.mpf(10) ** (-30)


def poly_roots_shifted(svals, u):
    """Roots of P_s(z) + u, P_s(z) = prod (z - s_nu)."""
    coeffs = [mp.mpf(1)]
    for s in svals:
        new = [mp.mpf(0)] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            new[i] += c
            new[i + 1] += -s * c
        coeffs = new
    coeffs[-1] += u            # constant term += u
    return mp.polyroots(coeffs, maxsteps=200, extraprec=200)


def E_residues(svals, u):
    """eq:Es by residues: sum_j e^{z_j} / P'_s(z_j)."""
    roots = poly_roots_shifted(svals, u)
    tot = mp.mpc(0)
    for j, zj in enumerate(roots):
        dp = mp.mpc(1)
        for l, zl in enumerate(roots):
            if l != j:
                dp *= zj - zl
        tot += mp.e ** zj / dp
    return tot


def E_contour(svals, u, R):
    """eq:Es by direct contour integration on |z| = R."""
    def integrand(th):
        z = R * mp.e ** (1j * th)
        den = u
        prod = mp.mpc(1)
        for s in svals:
            prod *= z - s
        den = prod + u
        return mp.e ** z / den * (1j * z)
    return mp.quad(integrand, [0, 2 * mp.pi]) / (2j * mp.pi)


def Phi_two_factor_closed(sigma, u):
    """eq:two-factor-profile."""
    w = mp.sqrt(mp.mpf(sigma) ** 2 - u)
    ratio = mp.mpf(1) if w == 0 else mp.sinh(w) / w
    return (mp.mpf(sigma) / mp.sinh(sigma)) * ratio


def Phi_from_Es(svals, u):
    return E_residues(svals, u) / E_residues(svals, mp.mpf(0))


# --- (A) contour integral == residue sum, for m = 2, 3, 4 --------------------
print("(A) eq:Es  contour integral  vs  residue sum (= divided difference of exp)")
worst_A = mp.mpf(0)
for svals in ([mp.mpf(-1), mp.mpf(1)],
              [mp.mpf(-3), mp.mpf("-0.5"), mp.mpf("0.5")],
              [mp.mpf(-4), mp.mpf(-1), mp.mpf("0.25"), mp.mpf(2)]):
    for u in [mp.mpf(0), mp.mpf("0.7"), mp.mpf(3), mp.mpf(-2), mp.mpf("12.5")]:
        a = E_residues(svals, u)
        b = E_contour(svals, u, mp.mpf(30))
        err = abs(a - b) / max(abs(a), mp.mpf(1))
        worst_A = max(worst_A, err)
        assert err < mp.mpf(10) ** (-20), (svals, u, err)
print(f"    m in 2,3,4; 15 (s,u) pairs; worst relative error {mp.nstr(worst_A, 5)}")

# --- (B) eq:two-factor-profile ----------------------------------------------
print("\n(B) eq:two-factor-profile against eq:Es")
worst_B = mp.mpf(0)
for sigma in ["0.3", "1", "2", "5", "10"]:
    sg = mp.mpf(sigma)
    for u in [mp.mpf(0), mp.mpf("0.4"), mp.mpf(-3), sg ** 2 + 7, sg ** 2 - mp.mpf("0.1")]:
        a = Phi_from_Es([-sg, sg], u)
        b = Phi_two_factor_closed(sg, u)
        err = abs(a - b) / max(abs(b), mp.mpf(1))
        worst_B = max(worst_B, err)
        assert err < mp.mpf(10) ** (-20), (sigma, u, err)
print(f"    5 sigma x 5 u; worst relative error {mp.nstr(worst_B, 5)}")

# --- (C) eq:two-factor-roots ------------------------------------------------
print("\n(C) eq:two-factor-roots  u_j = sigma^2 + pi^2 j^2")
for sigma in ["0.3", "1", "2", "5"]:
    sg = mp.mpf(sigma)
    for j in range(1, 6):
        uj = sg ** 2 + mp.pi ** 2 * j ** 2
        val = Phi_two_factor_closed(sg, uj)
        assert abs(val) < TOL, (sigma, j, val)
    # j = 0 is NOT a zero: Phi(sigma^2) = sigma/sinh(sigma) > 0
    v0 = Phi_two_factor_closed(sg, sg ** 2)
    assert abs(v0 - sg / mp.sinh(sg)) < TOL
    assert v0 > mp.mpf("1e-6"), (sigma, v0)
    # no other zeros in (0, sigma^2 + pi^2*6^2): count sign changes on a grid
    lo, hi = mp.mpf("1e-6"), sg ** 2 + mp.pi ** 2 * 36
    N = 4000
    prev = Phi_two_factor_closed(sg, lo)
    changes = 0
    for i in range(1, N + 1):
        u = lo + (hi - lo) * mp.mpf(i) / N
        cur = Phi_two_factor_closed(sg, u)
        if mp.sign(cur) != mp.sign(prev) and cur != 0:
            changes += 1
        prev = cur
    assert changes == 6, (sigma, changes)
    print(f"    sigma={sigma}: u_1..u_5 are zeros; Phi(sigma^2)="
          f"{mp.nstr(v0, 8)} != 0; sign changes on (0, sigma^2+36pi^2) = "
          f"{changes} (= #{{j: 1<=j<=6}})")
print("    => the display eq:two-factor-roots needs j >= 1; u_0 = sigma^2 is not a zero")

# --- (D) exact recentering: no limit needed at m = 2 ------------------------
print("\n(D) Phi_sigma(sigma^2+v) / Phi_sigma(sigma^2) == sin(sqrt v)/sqrt v, EXACTLY")
worst_D = mp.mpf(0)
for sigma in ["0.1", "0.5", "1", "3", "8", "30"]:
    sg = mp.mpf(sigma)
    for v in ["0.25", "2", "9.5", "40", "-3"]:
        vv = mp.mpf(v)
        lhs = Phi_two_factor_closed(sg, sg ** 2 + vv) / Phi_two_factor_closed(sg, sg ** 2)
        w = mp.sqrt(vv)
        rhs = mp.sin(w) / w if vv > 0 else mp.sinh(mp.sqrt(-vv)) / mp.sqrt(-vv)
        err = abs(lhs - rhs) / max(abs(rhs), mp.mpf(1))
        worst_D = max(worst_D, err)
        assert err < mp.mpf(10) ** (-25), (sigma, v, err)
print(f"    6 sigma x 5 v; worst relative error {mp.nstr(worst_D, 5)}")
print("    => independent of sigma; 'large separation' is not what produces the")
print("       sinc edge at m = 2 -- the recentered normalized profile IS sinc")

# --- (E) what 'large separation' must mean for m > 2 -----------------------
print("\n(E) m=3, s=(-L,-sigma,sigma): Phi_s(L*uhat) -> Phi_sigma(uhat), rate O(1/L)")
sg = mp.mpf(1)
errs = {}
for L in [mp.mpf(40), mp.mpf(80), mp.mpf(160), mp.mpf(320), mp.mpf(640)]:
    svals = [-L, -sg, sg]
    worst = mp.mpf(0)
    for uhat in [mp.mpf("-2"), mp.mpf(0), mp.mpf("0.5"), mp.mpf("3.9"), mp.mpf("11")]:
        a = Phi_from_Es(svals, L * uhat)
        b = Phi_two_factor_closed(sg, uhat)
        worst = max(worst, abs(a - b) / max(abs(b), mp.mpf("0.1")))
    errs[L] = worst
    print(f"    L={int(L):4d}  worst |Phi_s(L*uhat) - Phi_sigma(uhat)| (rel) "
          f"= {mp.nstr(worst, 5)}")
Ls = sorted(errs)
for i in range(len(Ls) - 1):
    ratio = errs[Ls[i]] / errs[Ls[i + 1]]
    slope = mp.log(ratio) / mp.log(Ls[i + 1] / Ls[i])
    assert mp.mpf("0.85") < slope < mp.mpf("1.4"), (Ls[i], slope)
    print(f"    log-log slope on [{int(Ls[i])},{int(Ls[i+1])}] = "
          f"{mp.nstr(slope, 4)}   (O(1/L) predicts 1)")
last = mp.log(errs[Ls[-2]] / errs[Ls[-1]]) / mp.log(Ls[-1] / Ls[-2])
assert mp.mpf("0.9") < last < mp.mpf("1.15"), last
assert errs[Ls[-1]] < mp.mpf("0.02"), errs[Ls[-1]]

# and WITHOUT the rescaling the limit is false: Phi_s(uhat) -> 1
print("\n    control: without the L-rescaling the profile degenerates to 1")
for L in [mp.mpf(20), mp.mpf(160), mp.mpf(1280)]:
    a = Phi_from_Es([-L, -sg, sg], mp.mpf("3.9"))
    print(f"    L={int(L):5d}  Phi_s(3.9) = {mp.nstr(a.real, 8)}   "
          f"(Phi_sigma(3.9) = {mp.nstr(Phi_two_factor_closed(sg, mp.mpf('3.9')), 8)})")
assert abs(Phi_from_Es([-mp.mpf(1280), -sg, sg], mp.mpf("3.9")) - 1) < mp.mpf("0.02")

print("\n" + "=" * 72)
print("VERDICT")
print(" * eq:Es = divided difference of exp at the roots of P_s + u, identically.")
print(" * eq:two-factor-profile and eq:two-factor-roots hold with j >= 1; j = 0 is")
print("   a removable singularity of value 1, not a zero.")
print(" * At m = 2 the sinc form is an EXACT recentering identity, valid for every")
print("   sigma, with no separation limit involved -- which is what the closing")
print("   clause of thm:coalescence asserts.")
print(" * For m > 2 the same profile appears only after rescaling u by the product")
print("   of the separating roots (here L): Phi_s(L*uhat) -> Phi_sigma(uhat) at")
print("   O(1/L).  Without that rescaling the limit is 1, not a sinc profile.  The")
print("   theorem's clause is confined to m = 2 and does not reach this regime.")
