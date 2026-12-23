#!/usr/bin/env python3
r"""Paper section 3 (Finite Newton-face classification of local profiles) -- sec:profiles,
and section 5 (Boundaries of the finite-packet theorem) -- sec:beyond-finite-packets.

Two numeric claims: the two-factor zero lattice, and the a(r) limit.  mpmath at
40 digits throughout, so sinh(sigma) neither overflows nor loses the cancellation
in sinh(w)/w near the removable singularity.

A. eq:two-factor-roots -- the positive zeros of

       Phi_sigma(u) = (sigma/sinh sigma) * sinh(sqrt(sigma^2-u)) / sqrt(sigma^2-u)

   are u_j = sigma^2 + pi^2 j^2 for j >= 1, and j=0 is NOT a zero: at u=sigma^2 the
   quotient has a removable singularity with value 1, so Phi_sigma(sigma^2) =
   sigma/sinh(sigma) != 0.

B. eq:ar-growth -- with a(r) = r (d/dr) log f_0(-r) = gamma*r + sum_nu r/(r+x_nu),
   the left side of the critical equation increases strictly from 0.  Its limit is
   infinity only when gamma > 0 or the zeros are infinite in number: for gamma = 0
   and finitely many zeros the limit is their number counted with multiplicity,
   which is what makes a(eps^{-1}) an index counting competing pole pairs rather
   than a quantity that always diverges.
"""

import sys

import mpmath as mp

mp.mp.dps = 40


def phi_sigma(sigma, u):
    """Phi_sigma(u), with the removable singularity at u=sigma^2 handled."""
    sigma, u = mp.mpf(sigma), mp.mpf(u)
    w = mp.sqrt(mp.mpc(sigma * sigma - u))
    pref = sigma / mp.sinh(sigma)
    if abs(w) < mp.mpf(10) ** -30:
        return pref                      # sinh(w)/w -> 1
    return pref * (mp.sinh(w) / w)


def part_a():
    print("A. eq:two-factor-roots -- positive zeros of Phi_sigma")
    print("-" * 68)
    for sigma in (mp.mpf("0.5"), mp.mpf(1), mp.mpf("2.3")):
        print(f"  sigma={mp.nstr(sigma, 4)}")
        # j = 0 must NOT be a zero, and must equal sigma/sinh(sigma)
        v0 = phi_sigma(sigma, sigma * sigma)
        expect0 = sigma / mp.sinh(sigma)
        print(f"    j=0: u=sigma^2={mp.nstr(sigma**2, 6)}  Phi={mp.nstr(mp.re(v0), 10)}  "
              f"expected {mp.nstr(expect0, 10)}")
        assert abs(v0 - expect0) < mp.mpf(10) ** -30, "removable value wrong at u=sigma^2"
        assert abs(v0) > mp.mpf("1e-3"), "u=sigma^2 must NOT be a zero"
        # j >= 1 must be zeros
        for j in range(1, 6):
            u = sigma * sigma + mp.pi ** 2 * j * j
            v = phi_sigma(sigma, u)
            assert abs(v) < mp.mpf(10) ** -30, f"u_{j} should be a zero, got {v}"
        print("    j=1..5: |Phi(u_j)| all < 1e-30  -> zeros, as claimed")
        # and there are no OTHER positive zeros: scan between consecutive u_j
        for j in range(1, 5):
            lo = sigma * sigma + mp.pi ** 2 * j * j
            hi = sigma * sigma + mp.pi ** 2 * (j + 1) ** 2
            mids = [lo + (hi - lo) * mp.mpf(f) for f in ("0.13", "0.37", "0.61", "0.89")]
            for u in mids:
                assert abs(phi_sigma(sigma, u)) > mp.mpf("1e-6"), f"spurious zero near {u}"
        # and none below u_1
        for u in [sigma * sigma * mp.mpf(f) for f in ("0.05", "0.4", "0.8")] + \
                 [sigma * sigma + mp.pi ** 2 / 2]:
            assert abs(phi_sigma(sigma, u)) > mp.mpf("1e-6"), f"spurious zero at u={u}"
        print("    no other positive zeros found by scan")
    print("  => j >= 1 is required and sufficient.\n")


def a_of_r(gamma, zeros, r):
    return gamma * r + mp.fsum(r / (r + x) for x in zeros)


def part_b():
    print("B. eq:ar-growth, a(r) = gamma*r + sum r/(r+x_nu): what is the limit?")
    print("-" * 68)
    cases = [
        ("gamma=0, one zero at 1",          mp.mpf(0), [mp.mpf(1)],                      mp.mpf(1)),
        ("gamma=0, three zeros",            mp.mpf(0), [mp.mpf(1), mp.mpf(2), mp.mpf(5)], mp.mpf(3)),
        ("gamma=0, zero of multiplicity 2", mp.mpf(0), [mp.mpf(2), mp.mpf(2)],           mp.mpf(2)),
        ("gamma=0.7, one zero",             mp.mpf("0.7"), [mp.mpf(1)],                  mp.inf),
    ]
    for tag, gamma, zeros, limit in cases:
        vals = [a_of_r(gamma, zeros, mp.mpf(10) ** e) for e in (1, 3, 5, 7)]
        print(f"  {tag:<34} a(10^1..10^7) = "
              + ", ".join(mp.nstr(v, 6) for v in vals))
        # strictly increasing
        assert all(vals[i] < vals[i + 1] for i in range(len(vals) - 1)), \
            "a must increase strictly"
        # a(0+) = 0
        assert a_of_r(gamma, zeros, mp.mpf(10) ** -30) < mp.mpf(10) ** -28, \
            "a(0+) must be 0"
        if limit == mp.inf:
            assert vals[-1] > mp.mpf(10) ** 5, f"{tag}: should diverge"
            print("     -> limit infinity")
        else:
            assert abs(vals[-1] - limit) < mp.mpf("1e-3"), \
                f"{tag}: limit should be {limit}, got {vals[-1]}"
            assert vals[-1] < limit, "must not exceed the zero count"
            print(f"     -> limit {mp.nstr(limit, 4)} = number of zeros with"
                  " multiplicity, NOT infinity")
    # infinitely many zeros with gamma=0: limit is infinity
    zeros = [mp.mpf(j) ** 2 for j in range(1, 20001)]
    vals = [a_of_r(mp.mpf(0), zeros, mp.mpf(10) ** e) for e in (2, 6, 10)]
    print(f"  {'gamma=0, 20000 zeros at j^2':<34} a = "
          + ", ".join(mp.nstr(v, 6) for v in vals))
    assert vals[-1] > mp.mpf(10) ** 4, "many zeros should push a(r) up"
    print("     -> grows toward the zero count, i.e. infinity in the limit")
    print("  => a(r) increases strictly from 0, but its limit is the number of")
    print("     zeros counted with multiplicity, infinite only when they are.\n")


if __name__ == "__main__":
    part_a()
    part_b()
    print("=" * 68)
    print("all assertions passed")
    sys.exit(0)
