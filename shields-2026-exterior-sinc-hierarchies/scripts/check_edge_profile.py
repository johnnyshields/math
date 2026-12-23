"""Independent check of the limiting profile in the parameter `lam`.

`ExtSinc.EdgeProfile` carries §7 `thm:hierarchy`'s change of variable: `SincComplex` counts zeros
in the variable `s`, where the lattice sits at `j pi`, while the paper counts in the parameter,
where the limit is `lam -> sinc(pi sqrt(lam/C))` and the zeros are the `j^2 C`.  Four things are
checked.

1. **Branch independence.**  `csinc(pi s)` depends on `s` only through `s^2`, so the profile is
   single-valued whatever square root is taken.  Checked by evaluating with both roots at complex
   `lam` off the positive axis, where the two roots genuinely differ.  What a branch buys is
   analyticity, not the value, and the principal branch is used for exactly that reason.

2. **The zeros are the `j^2 C`, and nothing else.**  The profile is scanned along the positive
   axis at fine resolution; every sign change is located and matched against `j^2 C`, and the
   count is checked to be exactly the number of `j^2 C` in range.  A spurious zero or a missing
   one would both show.

3. **Each zero is simple, with the derivative the chain rule predicts.**  The paper's clause is
   "`sinc` has simple zeros at the `j pi` and `lam -> pi sqrt(lam/C)` has nonvanishing derivative
   there".  The derivative is compared against `csinc'(j pi) * pi / (2 sqrt(lam C))` at each zero,
   which is the product the Lean proof forms; agreement to `10^-20` confirms both factors.

4. **The window radius is sharp.**  `edgeProfile_ne_zero_of_mem_closedBall` isolates the zero at
   `j^2 C` in any disk of radius below `(2j-1)C`.  The distance from `j^2 C` to the nearest other
   zero is computed and confirmed to be exactly `(2j-1)C` -- so the bound is the true one, not a
   conservative choice, and any larger radius would swallow `(j-1)^2 C`.  At `j = 1` the same
   number is the distance to the excluded origin, which is why one bound serves both.
"""

import mpmath as mp

mp.mp.dps = 30


def csinc(z):
    """The entire sinc, `sin z / z` with the removable value 1 at the origin."""
    if z == 0:
        return mp.mpf(1)
    return mp.sin(z) / z


def csinc_deriv(z):
    """`(cos z * z - sin z)/z^2`, the derivative away from the origin."""
    return (mp.cos(z) * z - mp.sin(z)) / z ** 2


def edge_profile(C, lam):
    """`csinc(pi * sqrt(lam/C))`, with mpmath's principal root."""
    return csinc(mp.pi * mp.sqrt(lam / C))


def check_branch_independence(C):
    """Point 1: the value does not depend on which square root is taken."""
    worst = mp.mpf(0)
    pts = [mp.mpc(-1, 0), mp.mpc(2, 3), mp.mpc(-mp.mpf(1) / 2, mp.mpf(1) / 7),
           mp.mpc(0, 5), mp.mpc(mp.mpf(9) / 4, -1)]
    for lam in pts:
        s = mp.sqrt(lam / C)
        a = csinc(mp.pi * s)
        b = csinc(mp.pi * (-s))
        assert abs(s - (-s)) > mp.mpf(10) ** (-20), (
            f"the two roots coincide at lam = {lam}, so the test is vacuous there")
        worst = max(worst, abs(a - b))
    assert worst < mp.mpf(10) ** (-25), (
        f"the profile depends on the branch, by {mp.nstr(worst, 6)}")
    return worst


def check_zeros(C, jmax=6, samples=40000):
    """Point 2: the sign changes on the positive axis are exactly the `j^2 C`."""
    hi = (jmax + mp.mpf(1) / 2) ** 2 * C
    xs = [hi * mp.mpf(i) / samples for i in range(1, samples + 1)]
    vals = [edge_profile(C, x) for x in xs]
    crossings = []
    for (x0, v0), (x1, v1) in zip(zip(xs, vals), zip(xs[1:], vals[1:])):
        if v0 == 0:
            crossings.append(x0)
        elif v0 * v1 < 0:
            crossings.append(mp.findroot(lambda t: edge_profile(C, t), (x0, x1),
                                         solver='bisect', tol=mp.mpf(10) ** (-40)))
    expected = [mp.mpf(j) ** 2 * C for j in range(1, jmax + 1)]
    assert len(crossings) == len(expected), (
        f"found {len(crossings)} zeros below {mp.nstr(hi, 6)}, expected {len(expected)} "
        f"(the j^2 C with 1 <= j <= {jmax})")
    worst = mp.mpf(0)
    for got, want in zip(crossings, expected):
        worst = max(worst, abs(got - want))
    assert worst < mp.mpf(10) ** (-18), (
        f"a zero sits {mp.nstr(worst, 6)} away from its predicted j^2 C")
    return crossings, expected, worst


def check_simplicity(C, jmax=6):
    """Point 3: the derivative at each zero is the chain rule's product, and nonzero."""
    worst = mp.mpf(0)
    smallest = mp.inf
    for j in range(1, jmax + 1):
        lam = mp.mpf(j) ** 2 * C
        num = mp.diff(lambda t: edge_profile(C, t), lam)
        # chain rule: csinc'(pi s) * pi * d/dlam sqrt(lam/C), s = j
        chart = 1 / (2 * mp.sqrt(lam * C))
        pred = csinc_deriv(mp.pi * mp.mpf(j)) * mp.pi * chart
        worst = max(worst, abs(num - pred))
        smallest = min(smallest, abs(pred))
    assert worst < mp.mpf(10) ** (-20), (
        f"the derivative disagrees with the chain rule's product by {mp.nstr(worst, 6)}")
    assert smallest > mp.mpf(10) ** (-6), (
        f"a zero came out non-simple: smallest |derivative| = {mp.nstr(smallest, 6)}")
    return worst, smallest


def check_window_radius(C, jmax=6):
    """Point 4: the nearest other zero to `j^2 C` is at distance exactly `(2j-1)C`."""
    rows = []
    for j in range(1, jmax + 1):
        lam = mp.mpf(j) ** 2 * C
        others = [mp.mpf(m) ** 2 * C for m in range(1, jmax + 3) if m != j]
        # the origin is excluded from the domain, so it bounds the window too
        dist = min([abs(lam - o) for o in others] + [abs(lam)])
        pred = (2 * mp.mpf(j) - 1) * C
        assert abs(dist - pred) < mp.mpf(10) ** (-25), (
            f"j = {j}: nearest obstruction at {mp.nstr(dist, 12)}, expected (2j-1)C = "
            f"{mp.nstr(pred, 12)} -- the Lean window bound would then be wrong")
        rows.append((j, dist, pred))
    return rows


def main():
    for C in (mp.mpf(1), mp.mpf(9) / 4, mp.mpf(1) / 3):
        print(f"C = {mp.nstr(C, 8)}")
        w = check_branch_independence(C)
        print(f"  branch independence: the two roots agree to {mp.nstr(w, 4)}")
        crossings, expected, wz = check_zeros(C)
        print(f"  zeros: found {len(crossings)}, matching the j^2 C to {mp.nstr(wz, 4)}")
        print(f"    {', '.join(mp.nstr(c, 10) for c in crossings)}")
        wd, smallest = check_simplicity(C)
        print(f"  simplicity: derivative = chain rule to {mp.nstr(wd, 4)}; smallest "
              f"|derivative| at a zero {mp.nstr(smallest, 6)}")
        rows = check_window_radius(C)
        vals = ', '.join(f"j={j}: {mp.nstr(d, 8)}" for j, d, _ in rows)
        print(f"  window radius (2j-1)C is exact: {vals}")

    print("PASS check_edge_profile")


if __name__ == "__main__":
    main()
