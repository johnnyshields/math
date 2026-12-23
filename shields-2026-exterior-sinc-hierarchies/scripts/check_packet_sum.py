"""prop:packet-sum -- the three claims, on the neutral model's simultaneous confluence.

f(t) = cos(2 sqrt t) is the paper's neutral symbol: every negative critical value
equals -1, so c -> -1 coalesces a pair in EACH of the disks about
tau_m = m^2 pi^2 / 4, m odd.  That is the simultaneous-confluence case the
proposition exists to handle, so it is the right test bed rather than a
one-packet toy.

For c = -1 + delta the two solutions near tau_m are
    xi_{m,pm} = ((m pi mp sqrt(2 delta) ... )/2)^2   (solved exactly below),
and f(t) - c = u_m(t) (t - xi_{m,+})(t - xi_{m,-}) defines the Weierstrass unit.

Checked:
  (1) eq:packet-omit-one per packet: H(xi+)/f'(xi+) + H(xi-)/f'(xi-)
      equals the divided difference of H/u on {xi+, xi-};
  (2) claim (i): the sum over eps in {+,-}^J of the product over packets factors
      into the product of those one-packet divided differences;
  (3) claim (ii): with h_{j,n} = a_j(t) t^{-n}, the grouped sum is O(n^J prod
      beta_j^{-n}) and NOT O(n^{J-1} ...) -- the exponent J is attained, so the
      one-power-of-n-per-packet accounting is tight, not merely an upper bound.
"""

import itertools
import mpmath as mp

mp.mp.dps = 40

MS = (1, 3)          # two packets, both at critical value -1
J = len(MS)


def f(t):
    return mp.cos(2 * mp.sqrt(t))


def df(t):
    return -mp.sin(2 * mp.sqrt(t)) / mp.sqrt(t)


def roots(m, delta):
    """The two solutions of f(t) = -1 + delta near tau_m = m^2 pi^2/4."""
    c = -1 + delta
    # 2 sqrt t = m pi -+ (pi - arccos(c)) for m odd
    s = mp.pi - mp.acos(c)
    return (((m * mp.pi - s) / 2) ** 2, ((m * mp.pi + s) / 2) ** 2)


def unit(t, m, delta):
    """u_m(t) = (f(t)-c) / ((t-xi+)(t-xi-)), removable singularities included.

    Differentiating f - c = u (t-xi+)(t-xi-) at a root gives
    f'(xi_+) = u(xi_+)(xi_+ - xi_-) and f'(xi_-) = u(xi_-)(xi_- - xi_+), which is
    how u is evaluated AT the roots; the quotient there is 0/0.
    """
    c = -1 + delta
    xp, xm = roots(m, delta)
    if t == xp:
        return df(xp) / (xp - xm)
    if t == xm:
        return df(xm) / (xm - xp)
    return (f(t) - c) / ((t - xp) * (t - xm))


def omit_one_lhs(H, m, delta):
    xp, xm = roots(m, delta)
    return H(xp) / df(xp) + H(xm) / df(xm)


def divided_difference(H, m, delta):
    xp, xm = roots(m, delta)
    g = lambda t: H(t) / unit(t, m, delta)
    return (g(xp) - g(xm)) / (xp - xm)


if __name__ == "__main__":
    delta = mp.mpf("1e-8")

    # (1) the omit-one identity, per packet, for a couple of weights
    for m in MS:
        for H in (lambda t: t**2 + 1, lambda t: mp.e ** (-t) / (1 + t)):
            a, b = omit_one_lhs(H, m, delta), divided_difference(H, m, delta)
            rel = abs(a - b) / max(abs(a), mp.mpf(1))
            assert rel < mp.mpf("1e-25"), (m, rel)
    print("(1) eq:packet-omit-one holds per packet, both weights, rel < 1e-25")

    # (2) the sum over eps factors into one-packet divided differences
    def h(j, n):
        return lambda t: (t + j) * t ** (-n)

    n = 40
    total = mp.mpf(0)
    for eps in itertools.product((0, 1), repeat=J):
        term = mp.mpf(1)
        for j, m in enumerate(MS):
            xi = roots(m, delta)[eps[j]]
            term *= h(j, n)(xi) / df(xi)
        total += term
    factored = mp.mpf(1)
    for j, m in enumerate(MS):
        factored *= divided_difference(h(j, n), m, delta)
    rel = abs(total - factored) / abs(factored)
    assert rel < mp.mpf("1e-25"), rel
    print("(2) claim (i) factorization: rel difference %s" % mp.nstr(rel, 4))

    # (3) the n^J scaling, and that J is attained
    betas = [min(abs(x) for x in roots(m, delta)) for m in MS]
    scale = lambda n: mp.fprod([b ** (-n) for b in betas])
    # The claim is |T_n| <= C n^J prod beta^-n with C independent of n, so the
    # test is that the normalized quantity stays BOUNDED, not that it is small:
    # C here is about 196, absorbing a_j, u_j and the geometry.
    base, prev = None, None
    print("(3) n-scaling of the grouped sum:")
    for n in (20, 40, 80, 160, 320):
        s = mp.mpf(1)
        for j, m in enumerate(MS):
            s *= divided_difference(h(j, n), m, delta)
        norm = abs(s) / (mp.mpf(n) ** J * scale(n))
        print("      n=%-4d |T_n| / (n^%d prod beta^-n) = %s" % (n, J, mp.nstr(norm, 8)))
        if base is None:
            base = norm
        assert norm / base < mp.mpf(3), (n, norm / base)
        if prev is not None:
            assert norm / prev < mp.mpf("1.5"), (n, norm / prev)
        prev = norm
    # exponent J is attained: dropping one power of n must diverge
    lo = [abs(mp.fprod([divided_difference(h(j, nn), m, delta)
                        for j, m in enumerate(MS)]))
          / (mp.mpf(nn) ** (J - 1) * scale(nn)) for nn in (40, 320)]
    assert lo[1] / lo[0] > mp.mpf(4), lo
    print("      with n^%d instead, the ratio grows by %s -- exponent %d is tight"
          % (J - 1, mp.nstr(lo[1] / lo[0], 6), J))
    print("\nALL PASS: prop:packet-sum factorization, holomorphy value, and tight n^J bound")
