"""Does eq:potential-identity hold POINTWISE on the segment?

lean/EdreiRecon/PotentialTheory.lean proves eq:potential-identity pointwise for every z
off [0,1]: the normalized log-moduli u_n(z) = (1/m_n) log|prod_j (z - rho_{n,j})| converge
to the logarithmic potential of the weak limit of the empirical zero measures.  This asks
whether the restriction to the exterior is an artifact of that proof.  It is not -- but
what fails on the segment is the POINTWISE form only, and that is the point of the script.

The witness.  Fix z in (0,1) and a constant c > 0.  Take m_n = n roots in [0,1]: one at
distance e^{-cn} from z, and n-1 at the origin.  Then

  * every hypothesis holds -- the roots lie in [0,1], the empirical measures converge
    weakly to delta_0, and the normalized power sums converge to the moments of delta_0;
  * but u_n(z) -> log z - c, for EVERY c > 0, while the potential stays at log z.

So no sharper argument recovers the pointwise identity on the segment.

What this does NOT show is that the paper's identity fails there.  eq:Uk defines the
exterior potential as the closed form -log|X_k(1/z)/a_k|, not as a pointwise limit; what
the approximants characterize is its L^1_loc class.  In these very families the L^1_loc
limit is log|z|, the potential of the weak limit -- only the single point where the stray
root accumulates dips below it, and a point is null in the plane.  The identity therefore
survives on the segment almost everywhere, which is the sense the paper's objects are
defined in, and that is lean/EdreiRecon/PotentialTheory.eq_logPotential_ae_of_l1.

The script is kept because it fixes exactly where the pointwise theorem has to stop.

Run: python3 check_potential_identity_segment.py
"""

import mpmath as mp

mp.mp.dps = 800

Z = mp.mpf("0.5")  # a point ON the segment
NS = [25, 50, 100, 200, 400]
CS = [mp.mpf(1), mp.mpf(3)]  # the gap exponent; the limit should be log z - c


def roots(n, c):
    """n roots in [0,1]: one at distance e^{-cn} from z, the rest at the origin."""
    return [Z + mp.e ** (-c * n)] + [mp.mpf(0)] * (n - 1)


def u(n, c, z=Z):
    """(1/n) log |prod_j (z - rho_j)|, the normalized log-modulus."""
    return sum(mp.log(abs(z - r)) for r in roots(n, c)) / n


def power_sum(n, c, k):
    """(1/n) sum_j rho_j^k."""
    return sum(r**k for r in roots(n, c)) / n


def main():
    failures = []
    target = mp.log(Z)  # logPotential(delta_0)(z)

    for c in CS:
        for n in NS:
            for r in roots(n, c):
                assert 0 <= r <= 1, f"n={n}: root {r} outside [0,1]"

    # the normalized power sums converge to the moments of delta_0 (1 at k=0, 0 for k >= 1)
    print("normalized power sums, c=1 (moments of delta_0 are 0 for k >= 1):")
    for k in range(1, 5):
        vals = [power_sum(n, CS[0], k) for n in NS]
        print(f"  k={k}: {[mp.nstr(v, 5) for v in vals]}")
        if not vals[-1] < mp.mpf("1e-2"):
            failures.append(f"power sum k={k} did not approach 0")
        if not all(vals[i] > vals[i + 1] for i in range(len(vals) - 1)):
            failures.append(f"power sum k={k} not decreasing")

    print(f"\nlogPotential(delta_0) at z={mp.nstr(Z, 4)} = {mp.nstr(target, 12)}")

    for c in CS:
        vals = [u(n, c) for n in NS]
        print(f"\nc={mp.nstr(c,3)}: u_n(z), predicted limit log z - c = {mp.nstr(target - c, 12)}")
        for n, v in zip(NS, vals):
            print(f"  n={n:4d}:  u_n = {mp.nstr(v, 12)}")
        # the claim: u_n -> log z - c, NOT to log z
        if not abs(vals[-1] - (target - c)) < mp.mpf("1e-2"):
            failures.append(f"c={c}: u_n did not approach log z - c")
        if not abs(vals[-1] - target) > c / 2:
            failures.append(f"c={c}: u_n came too close to log z")

    # control: OFF the segment the same families converge to the potential, as proved
    zc = mp.mpf(2)
    print("\ncontrol at z=2 (off the segment), u_n - log 2:")
    for c in CS:
        off = [u(n, c, zc) - mp.log(zc) for n in NS]
        print(f"  c={mp.nstr(c,3)}: {[mp.nstr(v, 5) for v in off]}")
        if not abs(off[-1]) < mp.mpf("1e-2"):
            failures.append(f"c={c}: off-segment control did not converge")

    print()
    if failures:
        for f in failures:
            print(f"  {f}")
        raise SystemExit("FAIL")
    print("on the segment: u_n(z) -> log z - c, for every c > 0, while the potential is log z")
    print("off the segment: u_n(z) -> logPotential(delta_0)(z), as proved")
    print("so the hypothesis z not in [0,1] is necessary, not an artifact of the proof")
    print("PASS")


if __name__ == "__main__":
    main()
