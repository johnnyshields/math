r"""Paper section 9 -- thm:compact-band, eq:band-support, reverse containment.

Checks the statements of the Lean module `EdreiClass.BandSupport`, which reduces the
containment [p_{k,-},p_{k,+}] subset supp mu -- carried by `MainTheorems` as `hbandSupp` --
to the interface dichotomy of prop:collision-filter, with no subharmonic function theory and
no Riesz decomposition.

The mechanism is one identity and its contrapositive.

  circleAverage_logPotential_eq
      For a finite measure mu carried by a compact T, and a circle of radius R about c with
      R < |c - p| for every p in T,

          circleAverage (logPotential mu) c R = logPotential mu c,

      where logPotential mu z = int log|z - p| dmu(p).  Fubini exchanges the circle average
      with the measure integral and the mean-value property of log|. - p| evaluates the inner
      average.  So OFF the carrier the mean-value defect is exactly zero.

  mem_of_lt_circleAverage
      Contrapositive: a point at which the defect is strictly positive on every small circle
      lies in the carrier.  InterfaceCharge supplies that strict positivity at every interior
      point of the band, so the band lies in the support.

Checked here:

1.  The identity, on Dirac, discrete, and continuous carriers, at several centers and radii --
    the defect is zero to machine precision whenever the disc misses the carrier.
2.  It is sharp: once the disc REACHES the carrier the defect turns strictly positive, which
    is what makes the contrapositive non-vacuous.  For the uniform measure on [0,1] and a
    center inside it the defect grows with R.
3.  The Fubini step itself, checked directly: the circle average of the potential and the
    measure integral of the circle averages agree.
4.  The kernel bound the Lean integrability argument uses -- log|circleMap c R theta - p| is
    bounded between log(delta - R) and log(D + R) on the product of the circle with the
    carrier -- holds on every tested configuration.

Arbitrary precision (mpmath).
"""

import mpmath as mp

mp.mp.dps = 30


def log_potential(nodes, weights, z):
    """int log|z - p| dmu(p) for a discrete measure with the given nodes and weights."""
    return mp.fsum(w * mp.log(abs(z - p)) for p, w in zip(nodes, weights))


def circle_average(f, c, r, n=1024):
    """(1/2pi) int_0^{2pi} f(c + r e^{i th}) d th."""
    return mp.fsum(f(c + r * mp.exp(2j * mp.pi * j / n)) for j in range(n)) / n


def uniform_measure(a, b, m):
    """A midpoint discretization of the uniform probability measure on [a, b]."""
    a, b = mp.mpf(a), mp.mpf(b)
    nodes = [a + (b - a) * (mp.mpf(2 * i + 1) / (2 * m)) for i in range(m)]
    return nodes, [mp.mpf(1) / m] * m


CARRIERS = [
    ("Dirac at 0.3", [mp.mpf("0.3")], [mp.mpf(1)]),
    ("three atoms in [0.2,0.8]", [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.8")],
     [mp.mpf(1) / 3] * 3),
    ("uniform on [0.2,0.8], 240 nodes", *uniform_measure("0.2", "0.8", 240)),
]


def check_identity_off_carrier():
    print("=" * 74)
    print("1. circleAverage_logPotential_eq: zero defect off the carrier")
    print("=" * 74)
    for label, nodes, weights in CARRIERS:
        U = lambda z, nd=nodes, w=weights: log_potential(nd, w, z)
        lo, hi = min(nodes), max(nodes)
        for c in [mp.mpc("-0.5", 0), mp.mpc(2, 0), mp.mpc("0.5", "1.5"), mp.mpc(3, -2)]:
            dmin = min(abs(c - p) for p in nodes)
            for frac in ("0.1", "0.5", "0.9"):
                r = mp.mpf(frac) * dmin
                # the Lean hypothesis: R < |c - p| for every carrier point
                assert all(r < abs(c - p) for p in nodes), (label, c, r)
                defect = circle_average(U, c, r) - U(c)
                assert abs(defect) < mp.mpf("1e-18"), \
                    ("nonzero defect off the carrier", label, c, r, defect)
        print("  [ok] %-34s defect = 0 to 1e-18 at 4 centers x 3 radii"
              % label)
        _ = lo, hi
    print()


def check_sharpness():
    print("=" * 74)
    print("2. Sharpness: the defect turns strictly positive once the disc meets the carrier")
    print("=" * 74)
    nodes, weights = uniform_measure("0.2", "0.8", 240)
    U = lambda z: log_potential(nodes, weights, z)
    c = mp.mpc("0.5", 0)
    rows = []
    for frac in ("0.02", "0.05", "0.1", "0.2"):
        r = mp.mpf(frac)
        defect = circle_average(U, c, r) - U(c)
        rows.append((r, defect))
        assert defect > 0, ("no charge inside the carrier", r, defect)
    assert rows[-1][1] > rows[0][1], ("defect not growing with R", rows)
    print("  [ok] uniform measure on [0.2,0.8], center 0.5 -- the disc meets the carrier at")
    print("       every radius, and the defect is strictly positive and increasing:")
    for r, d in rows:
        print("         R = %-6s defect = %s" % (mp.nstr(r, 4), mp.nstr(d, 8)))
    print("       So `mem_of_lt_circleAverage` is not vacuous: its hypothesis is exactly")
    print("       what holds at a point of the carrier and fails off it.")
    print()


def check_fubini():
    print("=" * 74)
    print("3. The Fubini step, checked directly")
    print("=" * 74)
    for label, nodes, weights in CARRIERS:
        U = lambda z, nd=nodes, w=weights: log_potential(nd, w, z)
        c, r = mp.mpc("-0.4", "0.25"), mp.mpf("0.15")
        assert all(r < abs(c - p) for p in nodes), (label, c, r)
        lhs = circle_average(U, c, r)
        # exchanged: the measure integral of the per-point circle averages
        rhs = mp.fsum(w * circle_average(lambda z, q=p: mp.log(abs(z - q)), c, r)
                      for p, w in zip(nodes, weights))
        assert abs(lhs - rhs) < mp.mpf("1e-20"), ("Fubini mismatch", label, lhs, rhs)
        # and each per-point average is the kernel at the center
        for p in nodes:
            avg = circle_average(lambda z, q=p: mp.log(abs(z - q)), c, r)
            assert abs(avg - mp.log(abs(c - p))) < mp.mpf("1e-20"), \
                ("kernel mean-value property", label, p, avg)
        print("  [ok] %-34s exchange agrees to 1e-20, and every inner average"
              % label)
        print("       %-34s equals the kernel at the center." % "")
    print()


def check_kernel_bound():
    print("=" * 74)
    print("4. The kernel bound used by the Lean integrability argument")
    print("=" * 74)
    for label, nodes, weights in CARRIERS:
        c, r = mp.mpc("-0.4", "0.25"), mp.mpf("0.15")
        delta = min(abs(c - p) for p in nodes)
        D = max(abs(c - p) for p in nodes)
        assert r < delta
        M = max(abs(mp.log(delta - r)), abs(mp.log(D + r)))
        worst = mp.mpf(0)
        for j in range(720):
            z = c + r * mp.exp(2j * mp.pi * j / 720)
            for p in nodes:
                val = abs(mp.log(abs(z - p)))
                assert val <= M + mp.mpf("1e-20"), ("kernel bound exceeded", label, p, val, M)
                worst = max(worst, val)
        print("  [ok] %-34s sup|log| = %s <= M = %s"
              % (label, mp.nstr(worst, 8), mp.nstr(M, 8)))
    print()


def main():
    check_identity_off_carrier()
    check_sharpness()
    check_fubini()
    check_kernel_bound()
    print("=" * 74)
    print("VERDICT: off its carrier a logarithmic potential satisfies the mean-value")
    print("  equality exactly, and the defect turns strictly positive as soon as the disc")
    print("  meets the carrier.  So a strictly positive defect -- which the interface")
    print("  dichotomy supplies on the band -- forces the point into the support, and the")
    print("  reverse containment of eq:band-support needs no Riesz decomposition.")
    print("  ALL PASS")
    print("=" * 74)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
