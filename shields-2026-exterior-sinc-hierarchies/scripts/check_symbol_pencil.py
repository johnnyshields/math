"""Independent check of the wiring between the paper's symbol and the pencil machinery.

`ExtSinc.SymbolPencil` instantiates the abstract cluster results at the paper's own symbol, and
the whole instantiation rests on three identifications.  Each is a sign convention, which is
exactly the kind of claim that reads as obvious and is wrong:

1. **`h = 1 - f`.**  `eq:GF-intro` writes `F_p = 1/(1-p+pf)`, and the cluster machinery wants a
   resolvent `(1-ph)^{-1}`.  These agree iff `h = 1-f`.
2. **`d` is the coefficient sequence of `f(-t)`**, the Polya-frequency sequence
   `eq:product-intro` names.  `hSeries` carries an alternation `(-1)^(j+1) d_j`, and the Taylor
   coefficients of `1-f` are `-c_j`; the two agree only for `d_j = (-1)^j c_j`, and at `j = 0`
   only because `f(0) = 1` makes both vanish.
3. **The level is `w = 1 - 1/p`.**  A solution of `h(t) = 1/p` is a solution of `f(t) = w`, and
   `p` in the paper's range `(0,1)` is exactly `w < 0`.

Getting any of the three backwards produces a chain that still typechecks against *some* symbol
and computes the wrong coefficients, so all three are measured here rather than read off.  The
test symbol is `f(t) = prod_{n=1}^{N}(1 - t/n)`: a finite Laguerre-Polya function with positive
zeros, so `f(-t) = prod(1 + t/n)` has nonnegative coefficients and `d` really is a PF sequence --
which is checked, not assumed.

Finally the rank-one count: for a small negative level the disk of radius between the first and
second solution moduli contains **exactly one** solution of `f(t) = w`, by the argument
principle.  That is the `ZeroCountOn ... 1` hypothesis of
`exists_geometric_asymptotic_rankOne_of_count`, and it is the reason rank one needs no
distinctness assumption.
"""

import mpmath as mp

mp.mp.dps = 30

N = 6          # zeros at t = 1, ..., N
ORDER = 12     # Taylor order checked
TOL = mp.mpf(10) ** (-18)


def f(t):
    """The test symbol: a finite Laguerre-Polya function with zeros 1..N, f(0) = 1."""
    out = mp.mpf(1) if not isinstance(t, mp.mpc) else mp.mpc(1)
    for n in range(1, N + 1):
        out = out * (1 - t / n)
    return out


def h(t):
    """The paper's pencil symbol."""
    return 1 - f(t)


def coeffs(fn, order):
    """Taylor coefficients of `fn` at the origin, to `order`."""
    return mp.taylor(fn, 0, order)


def check_symbol_normalization(c):
    """f(0) = 1, without which nothing below lines up at j = 0."""
    assert abs(c[0] - 1) < TOL, f"f(0) = {mp.nstr(c[0], 12)}, expected 1"


def check_pf_sequence(c):
    """`d_j = (-1)^j c_j` are the coefficients of f(-t), and are nonnegative."""
    d = [(-1) ** j * c[j] for j in range(len(c))]
    direct = coeffs(lambda t: f(-t), len(c) - 1)
    for j, (dj, ej) in enumerate(zip(d, direct)):
        assert abs(dj - ej) < TOL, (
            f"d_{j} = {mp.nstr(dj, 12)} is not the coefficient of f(-t), {mp.nstr(ej, 12)}")
    assert all(dj > -TOL for dj in d), "the coefficients of f(-t) must be nonnegative (PF)"
    assert sum(1 for dj in d if dj > TOL) >= 2, "the sequence must not be trivial"
    return d


def check_hseries(c, d):
    """`taylorCoeff (1-f) j` equals `hSeries d` at `j`, both `0` at `j = 0`."""
    hc = coeffs(h, len(c) - 1)
    for j in range(len(c)):
        want = mp.mpf(0) if j == 0 else (-1) ** (j + 1) * d[j]
        assert abs(hc[j] - want) < TOL, (
            f"coefficient {j}: 1-f gives {mp.nstr(hc[j], 12)}, hSeries d gives "
            f"{mp.nstr(want, 12)}")
    assert abs(hc[0]) < TOL, "h(0) must vanish"
    # And the alternation is real: some coefficient of 1-f differs in sign from d.
    flips = sum(1 for j in range(1, len(c)) if abs(d[j]) > TOL and hc[j] * d[j] < 0)
    assert flips > 0, "the check is vacuous unless the alternation actually flips a sign"
    return hc, flips


def check_resolvent(ps):
    """`1 - p + p f(t) = 1 - p h(t)` identically, which is what makes the resolvent match."""
    worst = mp.mpf(0)
    for p in ps:
        for t in [mp.mpf(s) / 10 for s in range(-15, 16)]:
            lhs = 1 - p + p * f(t)
            rhs = 1 - p * h(t)
            worst = max(worst, abs(lhs - rhs))
    assert worst < TOL, f"the two forms of the pencil denominator differ by {mp.nstr(worst, 6)}"
    return worst


def gap_critical():
    """The interior minimum of f on the first gap (1, 2), which bounds the levels it reaches."""
    tau = mp.findroot(lambda t: mp.diff(f, t), mp.mpf(3) / 2)
    assert 1 < tau < 2, f"the critical point {mp.nstr(tau, 12)} left the first gap"
    crit = f(tau)
    assert crit < 0, "f must be negative on the first gap"
    return tau, crit


def solve_on_gap(w, tau):
    """The first crossing of the level `w` on (1, tau)."""
    t0 = mp.findroot(lambda t: f(t) - w, (1 + mp.mpf(10) ** (-8), tau), solver="bisect",
                     tol=mp.mpf(10) ** (-24), maxsteps=400)
    assert abs(f(t0) - w) < mp.mpf(10) ** (-16)
    return t0


def check_level(ws, extra_ps, tau):
    """A solution of `h(t) = 1/p` is one of `f(t) = w` at `w = 1 - 1/p`, and `p in (0,1)`
    is exactly `w < 0`."""
    rows = []
    for w in ws:
        p = 1 / (1 - w)
        assert abs((1 - 1 / p) - w) < TOL, "the parametrization must invert"
        assert (0 < p < 1) == (w < 0), (
            f"p = {mp.nstr(p, 8)} and w = {mp.nstr(w, 8)} disagree on the regime")
        t0 = solve_on_gap(w, tau)
        assert abs(h(t0) - 1 / p) < mp.mpf(10) ** (-16), (
            f"p = {mp.nstr(p, 8)}: t solves f = w but not h = 1/p")
        rows.append((p, w, t0))
    for p in extra_ps:
        w = 1 - 1 / p
        assert (0 < p < 1) == (w < 0), (
            f"p = {mp.nstr(p, 8)} and w = {mp.nstr(w, 8)} disagree on the regime")
        rows.append((p, w, None))
    solved = [r for r in rows if r[2] is not None]
    assert solved, "no level in the paper's regime was exercised"
    assert len(solved) < len(rows), "a level outside the regime must be exercised too"
    return rows


def count_solutions(w, R):
    """Solutions of f(t) = w with |t| < R, by the argument principle."""
    g = lambda t: f(t) - w

    def integrand(theta):
        t = R * mp.expj(theta)
        return mp.diff(g, t) / g(t) * mp.j * t

    n = mp.quad(integrand, [0, 2 * mp.pi]) / (2 * mp.pi * mp.j)
    m = int(mp.nint(n.real))
    assert abs(n - m) < mp.mpf(1) / 100, f"argument principle did not return an integer: {n}"
    return m


def check_rank_one_count(ws, tau):
    """For a level the first gap reaches, the first solution is isolated: exactly one inside."""
    rows = []
    for w in ws:
        t0 = solve_on_gap(w, tau)
        R = (t0 + tau) / 2
        m = count_solutions(w, R)
        assert m == 1, (
            f"w = {mp.nstr(w, 8)}: {m} solutions inside R = {mp.nstr(R, 8)}, expected exactly 1")
        bigger = count_solutions(w, mp.mpf(N) + mp.mpf(1) / 2)
        assert bigger > 1, "the level must have more solutions further out, or the count is trivial"
        rows.append((w, t0, R, m, bigger))
    return rows


def main():
    c = coeffs(f, ORDER)
    check_symbol_normalization(c)
    print(f"symbol f(t) = prod_(n=1..{N})(1 - t/n), f(0) = 1")

    d = check_pf_sequence(c)
    print(f"  d_j = (-1)^j c_j are the coefficients of f(-t) and are nonnegative (PF), "
          f"orders 0-{ORDER}")

    hc, flips = check_hseries(c, d)
    print(f"  taylorCoeff(1-f) matches hSeries d at every order, and h(0) = 0; "
          f"the alternation flips {flips} of {ORDER} signs, so the convention is load-bearing")

    ps = [mp.mpf(1) / 10, mp.mpf(1) / 3, mp.mpf(1) / 2, mp.mpf(9) / 10, mp.mpf(3) / 2]
    worst = check_resolvent(ps)
    print(f"  1 - p + p f = 1 - p h at every tested (p, t), worst error {mp.nstr(worst, 4)}")

    tau, crit = gap_critical()
    print(f"  first gap (1, 2): critical point {mp.nstr(tau, 10)}, minimum {mp.nstr(crit, 10)}")
    ws = [crit * mp.mpf(s) / 10 for s in (2, 5, 8)]

    rows = check_level(ws, [mp.mpf(3) / 2, mp.mpf(2)], tau)
    inreg = [r for r in rows if r[2] is not None]
    print(f"  w = 1 - 1/p: the regime 0 < p < 1 and w < 0 agree at all {len(rows)} parameters, "
          f"and h(t) = 1/p solves f(t) = w at {len(inreg)} of them")
    for p, w, t0 in inreg:
        print(f"    p = {mp.nstr(p, 8):>12}, w = {mp.nstr(w, 8):>12}, "
              f"first solution t = {mp.nstr(t0, 12)}")

    cnt = check_rank_one_count(ws, tau)
    print("  rank-one count: exactly one solution inside the first radius, more further out")
    for w, t0, R, m, bigger in cnt:
        print(f"    w = {mp.nstr(w, 6):>10}: t_1 = {mp.nstr(t0, 12)}, "
              f"count inside {mp.nstr(R, 6)} is {m}, inside {N}.5 is {bigger}")

    print("PASS check_symbol_pencil")


if __name__ == "__main__":
    main()
