#!/usr/bin/env python3
r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles,
and appendix A (Finite Newton-face classification) -- app:Newton-proof.

Two arithmetic claims: the m=2 recentering, and the termination step.  Part A runs
in mpmath at 40 digits, so sinh(sigma) neither overflows nor loses the removable
singularity of sinh(w)/w; part B is exact integer enumeration.

A. thm:coalescence -- the m=2 recentering.  The zeros of eq:two-factor-profile are
   u_j = sigma^2 + pi^2 j^2 (j >= 1), so the shift u -> u - sigma^2 sends them to
   exactly pi^2 j^2 -- the quadratic sinc pattern -- for EVERY separation sigma,
   not only in a large-separation limit.  Checked here against the sinc reference
   pattern, with the large-sigma limit checked separately to show that it is a
   different statement, in which no edge appears at all.

B. lem:appNF-termination -- case (B) forces a strict drop.  Case (B) supplies
   r_eff < k, and the enclosing theorem supplies k <= r, so r_eff < r and
   deg gcd >= 1.  Enumerated here, with the failure mode (a constant gcd, giving
   no decrease and hence no termination) shown to be exactly what k <= r rules out.
"""

import sys

import mpmath as mp

mp.mp.dps = 40


def phi_sigma(sigma, u):
    """Phi_sigma(u) = (sigma/sinh sigma) * sinh(sqrt(sigma^2-u))/sqrt(sigma^2-u).

    The prefactor and the ratio are formed separately so that the removable
    singularity at u = sigma^2 is taken as the limit sinh(w)/w -> 1.
    """
    sigma, u = mp.mpf(sigma), mp.mpf(u)
    w = mp.sqrt(mp.mpc(sigma * sigma - u))
    pref = sigma / mp.sinh(sigma)
    if abs(w) < mp.mpf(10) ** -30:
        return pref
    return pref * (mp.sinh(w) / w)


def part_a():
    print("A. thm:coalescence, m=2: the recentering u -> u - sigma^2")
    print("-" * 70)
    # sinc(pi*sqrt(v/C)) vanishes at v = C j^2 ; with C = pi^2 that is pi^2 j^2.
    print("  reference quadratic sinc pattern: zeros at v = pi^2 j^2, j >= 1")
    for sigma in (mp.mpf("0.25"), mp.mpf(1), mp.mpf(3), mp.mpf(12)):
        shifted = []
        for j in range(1, 7):
            u = sigma * sigma + mp.pi ** 2 * j * j
            v = u - sigma * sigma                     # the recentering
            assert abs(phi_sigma(sigma, u)) < mp.mpf(10) ** -28, "u_j must be a zero"
            assert abs(v - mp.pi ** 2 * j * j) < mp.mpf(10) ** -30, \
                "recentering must be exact"
            shifted.append(v)
        ratios = [shifted[j] / shifted[0] for j in range(6)]
        squares = [mp.mpf((j + 1) ** 2) for j in range(6)]
        assert all(abs(r - s) < mp.mpf(10) ** -30 for r, s in zip(ratios, squares)), \
            "recentred zeros must scale like j^2"
        print(f"  sigma={mp.nstr(sigma, 5):<7} recentred zeros / first = "
              + ", ".join(mp.nstr(r, 3) for r in ratios)
              + "   (j^2 exactly)")
    print("  => exact for every sigma, including sigma=0.25.  The pattern does")
    print("     NOT require large separation.\n")

    # The large-sigma limit is a DIFFERENT statement: at fixed u the profile
    # tends to 1, so large separation alone yields no sinc edge.
    print("  fixed u=2, sigma -> infinity: Phi_sigma(u) ->")
    for sigma in (1, 4, 16, 64, 256):
        print(f"    sigma={sigma:<7} Phi={mp.nstr(mp.re(phi_sigma(sigma, 2)), 10)}")
    vals = [mp.re(phi_sigma(s, 2)) for s in (16, 64, 256, 1024)]
    assert abs(vals[-1] - 1) < mp.mpf("1e-3"), "at fixed u the profile tends to 1"
    assert all(vals[i] < vals[i + 1] for i in range(len(vals) - 1)), \
        "and increases toward it"
    print("  => at fixed u it tends to 1, so no edge is produced in that limit.\n")


def part_b():
    print("B. lem:appNF-termination, case (B): why r_eff < r")
    print("-" * 70)
    print("  hypotheses: 1 <= k <= r (enclosing theorem); case (B) gives r_eff < k")
    print()
    print(f"  {'r':>3} {'k':>3} {'r_eff<k':>8} {'=> r_eff<r':>11} {'deg gcd>=1':>11}")
    checked = 0
    for r in range(1, 9):
        for k in range(1, r + 1):                 # 1 <= k <= r
            for r_eff in range(0, k):             # case (B): r_eff < k
                assert r_eff < r, "k <= r must force r_eff < r"
                assert r - r_eff >= 1, "deg gcd = r - r_eff must be >= 1"
                checked += 1
            if r <= 4:
                print(f"  {r:>3} {k:>3} {'r_eff<'+str(k):>8} "
                      f"{'r_eff<'+str(r):>11} {'yes':>11}")
    print(f"\n  {checked} admissible (r, k, r_eff) triples: r_eff < r in every one,")
    print("  so deg gcd >= 1 and the packet degree strictly drops.")

    # The failure mode: without k <= r, a constant gcd is possible and the
    # recursion would not terminate.
    bad = [(r, k, r_eff) for r in range(1, 6) for k in range(r + 1, r + 4)
           for r_eff in range(0, k) if r_eff >= r]
    assert bad, "there should be non-terminating triples once k > r is allowed"
    print(f"  Drop k <= r and {len(bad)} triples appear with r_eff >= r, e.g."
          f" {bad[0]}: no")
    print("  decrease, hence no termination.  So k <= r is the load-bearing bound.\n")


if __name__ == "__main__":
    part_a()
    part_b()
    print("=" * 70)
    print("all assertions passed")
    sys.exit(0)
