"""Coefficient-scale hypothesis in the completeness converse.

Two checks on the one-parameter family

    F(t, u) = 1 / ((1-t)^2 - u),

whose denominator Q(t,u) = (1-t)^2 - u has a double zero at tau = 1 when u = 0
and exactly two zeros 1 -+ sqrt(u) nearby for small u.  The pair is an isolated
finite packet: r = 2, N == 1, and F is holomorphic on |t| <= R off a disk about
tau for any R > 1.  Its Weierstrass polynomial in x, where t = tau(1-x), is

    W(x, u) = x^2 - u,

so the two denominator monomials are x^2 (weight j = 2) and u (weight mu).

CHECK 1.  Sweep the scaling exponent mu across the weight balance.  Along the
regular monomial scaling u_n = lam * n^(-mu) the balance j + <mu,kappa> >= r
holds iff mu >= r = 2.  For mu >= 2 the coefficients satisfy c_n / n ->
J_1(H,P) with H = 1 and P the exposed face; for mu < 2 no exposed face exists
and c_n grows faster than any power of n, so no rank-one profile is attained.
The scaling is regular for every mu > 0, and the packet is isolated and finite
throughout: what separates the two regimes is only whether the packet stays on
the coefficient scale x = O(n^{-1}), i.e. whether n*sqrt(u_n) stays bounded.

CHECK 2.  Pointwise versus identical vanishing of the profile.  With u_n =
-lam * n^(-2) the face is P(z) = z^2 + lam, H = 1, and the effective rank is
r_eff = 2, above k = 1 everywhere.  Yet J_1(lam) = sin(sqrt(lam))/sqrt(lam)
vanishes at lam = pi^2 j^2.  A profile therefore has zeros without the packet
degree ever dropping below k; only identical vanishing on the stratum tracks
the degree condition.

Coefficients are computed by two independent routes -- the partial-fraction
closed form and the three-term recurrence from Q * sum c_n t^n = 1 -- and the
routes are compared before any conclusion is drawn.  mpmath throughout.
"""

import mpmath as mp

mp.mp.dps = 60


def coeff_closed_form(n, u):
    """c_n from partial fractions: 1/((A-t)(B-t)) with A = 1-sqrt(u), B = 1+sqrt(u)."""
    s = mp.sqrt(u)
    a = 1 - s
    b = 1 + s
    return (a ** (-n - 1) - b ** (-n - 1)) / (2 * s)


def coeff_recurrence(n, u):
    """c_n from (1-u) c_n - 2 c_{n-1} + c_{n-2} = 0, c_0 = 1/(1-u), c_1 = 2 c_0/(1-u)."""
    d = 1 - u
    c0 = 1 / d
    if n == 0:
        return c0
    c1 = 2 * c0 / d
    if n == 1:
        return c1
    for _ in range(2, n + 1):
        c0, c1 = c1, (2 * c1 - c0) / d
    return c1


def coeff(n, u):
    """Both routes, agreeing to 30 digits."""
    a = coeff_closed_form(n, u)
    b = coeff_recurrence(n, u)
    scale = max(abs(a), mp.mpf(1))
    assert abs(a - b) / scale < mp.mpf(10) ** (-30), (n, u, a, b)
    return a


def profile_J1(P_roots):
    """J_1(H,P) = sum of residues of e^z / P(z), H = 1, P monic with the given roots."""
    if len(P_roots) == 2 and P_roots[0] == P_roots[1]:
        # double root at rho: Res_{z=rho} e^z/(z-rho)^2 = e^rho
        return mp.e ** P_roots[0]
    r0, r1 = P_roots
    return (mp.e ** r0 - mp.e ** r1) / (r0 - r1)


def face_for(mu, lam):
    """Exposed face of W(x,u) = x^2 - u under u_n = lam n^(-mu), in z = n x.

    Monomial weights: x^2 has weight 2, u has weight mu.  The face is the set of
    monomials of minimal weight; the balance requires that minimum to be r = 2.
    """
    if mu < 2:
        return None            # weight mu < r: balance violated, no exposed face
    if mu == 2:
        return [mp.sqrt(lam), -mp.sqrt(lam)]   # P(z) = z^2 - lam
    return [mp.mpf(0), mp.mpf(0)]              # P(z) = z^2, the u-monomial drops out


print("=" * 74)
print("CHECK 1  scaling exponent mu swept across the weight balance j + <mu,kappa> >= r")
print("         family F(t,u) = 1/((1-t)^2 - u),  tau = 1,  r = 2,  u_n = lam n^(-mu)")
print("=" * 74)

lam = mp.mpf(2)
NS = [200, 400, 800, 1600, 3200]

for mu in [mp.mpf(1), mp.mpf("1.5"), mp.mpf(2), mp.mpf("2.5"), mp.mpf(3)]:
    roots = face_for(mu, lam)
    target = None if roots is None else profile_J1(roots)
    print()
    print("  mu = %s   packet radius n*sqrt(u_n) = %s"
          % (mp.nstr(mu, 3), "O(1)" if mu == 2 else ("-> 0" if mu > 2 else "-> infinity")))
    if target is None:
        print("    balance violated: no exposed face, so the converse claims no profile")
    else:
        print("    exposed face P(z) = %s,  J_1 = %s"
              % ("z^2 - lam" if mu == 2 else "z^2", mp.nstr(target, 12)))
    for n in NS:
        u = lam * mp.mpf(n) ** (-mu)
        c = coeff(n, u)
        ratio = c / n
        if target is None:
            print("      n = %5d   c_n/n = %-14s   log(c_n)/sqrt(n) = %s"
                  % (n, mp.nstr(ratio, 6), mp.nstr(mp.log(c) / mp.sqrt(n), 6)))
        else:
            print("      n = %5d   c_n/n = %-16s   |c_n/n - J_1| = %s"
                  % (n, mp.nstr(ratio, 10), mp.nstr(abs(ratio - target), 4)))

    if target is not None:
        u = lam * mp.mpf(NS[-1]) ** (-mu)
        err = abs(coeff(NS[-1], u) / NS[-1] - target)
        assert err < mp.mpf("1e-2"), (mu, err)
    else:
        # No polynomial limit.  Growth is exp(sqrt(lam) n^(1-mu/2)), superpolynomial
        # for every mu < 2 but slow near mu = 2, so the test is a strictly
        # increasing log-log slope of c_n/n rather than a fixed magnitude.
        vals = [coeff(n, lam * mp.mpf(n) ** (-mu)) / n for n in NS]
        assert vals[-1] > 10 * vals[0], (mu, vals[0], vals[-1])
        slopes = [mp.log(vals[i + 1] / vals[i]) / mp.log(mp.mpf(NS[i + 1]) / NS[i])
                  for i in range(len(NS) - 1)]
        assert all(slopes[i + 1] > slopes[i] for i in range(len(slopes) - 1)), (mu, slopes)
        print("      log-log slopes of c_n/n: %s  (increasing: superpolynomial)"
              % ", ".join(mp.nstr(s, 4) for s in slopes))

print()
print("  mu = 1 is a regular monomial scaling in the sense of eq:appNF-regular-path")
print("  (mu > 0, eps_n == 0) of an isolated finite packet satisfying every clause of")
print("  hyp:appNF-packet, and it determines no exposed face.  The separating")
print("  condition is exactly 'the complete packet remains on the coefficient scale'.")

print()
print("=" * 74)
print("CHECK 1b  the same sweep at r = 3, so the threshold is not an artifact of r = 2")
print("          family F(t,u) = 1/((1-t)^3 - u),  W(x,u) = x^3 - u,  threshold mu = 3")
print("=" * 74)


def coeff3_closed_form(n, u):
    """c_n = sum_j A_j^(-n-1) / prod_{i != j} (A_i - A_j),  A_j = 1 - w_j u^(1/3)."""
    cube = [mp.mpc(1), mp.exp(2j * mp.pi / 3), mp.exp(-2j * mp.pi / 3)]
    a = [1 - w * mp.cbrt(u) for w in cube]
    total = mp.mpc(0)
    for j in range(3):
        denom = mp.mpc(1)
        for i in range(3):
            if i != j:
                denom *= a[i] - a[j]
        total += a[j] ** (-n - 1) / denom
    return total


def coeff3_recurrence(n, u):
    """(1-u) c_n - 3 c_{n-1} + 3 c_{n-2} - c_{n-3} = 0 from (1-t)^3 - u."""
    d = 1 - u
    c = [1 / d]
    c.append(3 * c[0] / d)
    c.append((3 * c[1] - 3 * c[0]) / d)
    for m in range(3, n + 1):
        c.append((3 * c[-1] - 3 * c[-2] + c[-3]) / d)
    return c[n]


def coeff3(n, u):
    a = coeff3_closed_form(n, u)
    b = coeff3_recurrence(n, u)
    scale = max(abs(a), mp.mpf(1))
    assert abs(a - b) / scale < mp.mpf(10) ** (-20), (n, u, a, b)
    return a


lam3 = mp.mpf(2)
for mu in [mp.mpf(2), mp.mpf(3), mp.mpf(4)]:
    if mu < 3:
        roots3, label = None, None
    elif mu == 3:
        roots3 = [mp.cbrt(lam3) * w
                  for w in (mp.mpc(1), mp.exp(2j * mp.pi / 3), mp.exp(-2j * mp.pi / 3))]
        label = "z^3 - lam"
    else:
        roots3, label = [mp.mpc(0)] * 3, "z^3"
    if roots3 is None:
        target3 = None
    elif label == "z^3":
        target3 = mp.mpf(1) / 2          # Res_{z=0} e^z / z^3
    else:
        target3 = sum(mp.e ** r / (3 * r ** 2) for r in roots3)
    print()
    print("  mu = %s   packet radius n*|u_n|^(1/3) = %s"
          % (mp.nstr(mu, 3), "O(1)" if mu == 3 else ("-> 0" if mu > 3 else "-> infinity")))
    if target3 is None:
        print("    weight of the u-monomial is 2 < r = 3: balance violated, no exposed face")
    else:
        print("    exposed face P(z) = %s,  J_1 = %s" % (label, mp.nstr(target3, 12)))
    vals3 = []
    for n in NS:
        u = lam3 * mp.mpf(n) ** (-mu)
        v = coeff3(n, u) / mp.mpf(n) ** 2
        vals3.append(v)
        if target3 is None:
            print("      n = %5d   c_n/n^2 = %s" % (n, mp.nstr(v, 6)))
        else:
            print("      n = %5d   c_n/n^2 = %-18s  |c_n/n^2 - J_1| = %s"
                  % (n, mp.nstr(v, 10), mp.nstr(abs(v - target3), 4)))
    if target3 is None:
        assert abs(vals3[-1]) > 10 * abs(vals3[0]), (mu, vals3[0], vals3[-1])
        slopes = [mp.log(abs(vals3[i + 1] / vals3[i])) / mp.log(mp.mpf(NS[i + 1]) / NS[i])
                  for i in range(len(NS) - 1)]
        assert all(slopes[i + 1] > slopes[i] for i in range(len(slopes) - 1)), (mu, slopes)
        print("      log-log slopes of c_n/n^2: %s  (increasing: superpolynomial)"
              % ", ".join(mp.nstr(s, 4) for s in slopes))
    else:
        assert abs(vals3[-1] - target3) < mp.mpf("1e-2"), (mu, vals3[-1], target3)

print()
print("  The threshold sits at mu = r in both families, which is the statement that")
print("  the packet radius must be O(n^{-1}); it is not an artifact of r = 2 or H = 1.")

print()
print("=" * 74)
print("CHECK 2  a profile has zeros while the effective rank stays above k")
print("         u_n = -lam n^(-2):  face P(z) = z^2 + lam,  H = 1,  r_eff = 2 > k = 1")
print("=" * 74)
print()

for lam2 in [mp.mpf(1), mp.pi ** 2, mp.mpf(20), 4 * mp.pi ** 2]:
    target = mp.sin(mp.sqrt(lam2)) / mp.sqrt(lam2)
    u = -lam2 / mp.mpf(3200) ** 2
    ratio = coeff(3200, u) / 3200
    print("  lam = %-10s J_1 = sin(sqrt(lam))/sqrt(lam) = %-14s  c_n/n (n=3200) = %s"
          % (mp.nstr(lam2, 8), mp.nstr(target, 10), mp.nstr(ratio, 10)))
    assert abs(ratio - target) < mp.mpf("1e-3"), (lam2, ratio, target)

zero_lam = mp.pi ** 2
assert abs(mp.sin(mp.sqrt(zero_lam)) / mp.sqrt(zero_lam)) < mp.mpf("1e-40")
print()
print("  At lam = pi^2 the profile vanishes; gcd(H,P) = gcd(1, z^2+pi^2) = 1, so")
print("  r_eff = 2 and the packet keeps 2 >= k = 1 roots.  Vanishing at a point of")
print("  the stratum therefore does not detect the degree drop; lem:appNF-effective-rank")
print("  is stated for identical vanishing on Sigma, and that is the sharp form.")

print()
print("ALL CHECKS PASSED")
