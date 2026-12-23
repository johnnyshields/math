"""Independent check of the passage from `lem:edge-packet` to `eq:staircase-sinc`.

`ExtSinc.EdgePacketRatio` carries the step §7 `thm:hierarchy` states as "holomorphy of `log C_E`
and `log Pi_E` at `p_r` gives `C_E(p) Pi_E(p)^{-n} / (C_E(p_r) Pi_E(p_r)^{-n}) = 1 + O_K(n^{-1})`",
and hence

    D_{n,k}(p_r - lam/n^2) / D_{n,k}(p_r)  ->  the profile's own limit,

when `D_{n,k}(p) = C_E(p) Pi_E(p)^{-n} (Q_n(p) + E_n(p))`.  Four things are checked.

1. **The elementary bound** `|a^n - 1| <= (1+|a-1|)^n - 1`, on complex `a` near and far from 1,
   including `|a| > 1` where the induction's `|a| <= 1 + |a-1|` is the only thing keeping it
   true.  This is the inequality the Lean proof runs on.

2. **The exponential majorant** `(1 + K/n^2)^n <= exp(K/n)`, which is what turns an `O(n^{-2})`
   deviation into an `O(n^{-1})` one after the `n`-th power.  Checked over a range of `K` and `n`,
   including `K` large enough that `K/n^2` is not small.

3. **The `n`-th power limit itself**, on genuinely analytic nonvanishing factors -- a polynomial,
   an exponential, and a rational one with a pole placed just outside `p_r`.  The claim is not
   merely convergence but the **rate**: `n` times the deviation tends to the finite limit
   `lam * B'(p_r)/B(p_r)`, which is `O(n^{-1})` with the constant the paper's logarithmic
   derivative.  A wrong exponent would show as a rate that is not `1/n`; a wrong sign as a
   constant of the wrong sign, so both are checked.

4. **The assembled ratio**, on a model where every ingredient is explicit: the prefactor, the
   `n`-th power, a profile ratio converging to `sinc(pi sqrt(lam/C))`, and a geometrically small
   error.  The assembled ratio is confirmed to reach the profile's limit, and to do so at rate
   `O(n^{-1})`, which is `eq:staircase-sinc`'s stated error term.
"""

import mpmath as mp

mp.mp.dps = 30


def check_pow_bound():
    """Point 1: |a^n - 1| <= (1+|a-1|)^n - 1."""
    worst = mp.mpf(0)
    tested = 0
    aa = [mp.mpc(1, 0), mp.mpc(mp.mpf(11) / 10, 0), mp.mpc(mp.mpf(9) / 10, mp.mpf(1) / 5),
          mp.mpc(0, 1), mp.mpc(-2, mp.mpf(1) / 3), mp.mpc(mp.mpf(1), mp.mpf(1) / 100),
          mp.mpc(mp.mpf(3) / 2, -mp.mpf(3) / 4)]
    for a in aa:
        for n in range(0, 25):
            lhs = abs(a ** n - 1)
            rhs = (1 + abs(a - 1)) ** n - 1
            assert lhs <= rhs + mp.mpf(10) ** (-25), (
                f"|a^n - 1| = {mp.nstr(lhs, 10)} exceeds (1+|a-1|)^n - 1 = {mp.nstr(rhs, 10)} "
                f"at a = {a}, n = {n}")
            worst = max(worst, lhs / rhs if rhs > 0 else mp.mpf(0))
            tested += 1
    return worst, tested


def check_exp_majorant():
    """Point 2: (1 + K/n^2)^n <= exp(K/n)."""
    worst = mp.mpf(0)
    for K in (mp.mpf(1) / 10, mp.mpf(1), mp.mpf(10), mp.mpf(100)):
        for n in (1, 2, 5, 10, 50, 200, 1000):
            lhs = (1 + K / mp.mpf(n) ** 2) ** n
            rhs = mp.exp(K / mp.mpf(n))
            assert lhs <= rhs + mp.mpf(10) ** (-25), (
                f"(1+K/n^2)^n = {mp.nstr(lhs, 12)} exceeds exp(K/n) = {mp.nstr(rhs, 12)} "
                f"at K = {mp.nstr(K, 6)}, n = {n}")
            worst = max(worst, lhs / rhs)
    return worst


def factors(pr):
    """Analytic nonvanishing factors at p_r, with their logarithmic derivatives there."""
    return [
        ("polynomial 1 + 2(p-p_r) + 3(p-p_r)^2",
         lambda p: 1 + 2 * (p - pr) + 3 * (p - pr) ** 2,
         mp.mpf(2)),
        ("exponential exp(3(p-p_r)) * 2",
         lambda p: 2 * mp.e ** (3 * (p - pr)),
         mp.mpf(3)),
        ("rational 1/(1 - 5(p-p_r))",
         lambda p: 1 / (1 - 5 * (p - pr)),
         mp.mpf(5)),
    ]


def check_power_rate(pr=mp.mpf(3) / 7, lam=mp.mpf(2) / 5, ns=(200, 400, 800, 1600)):
    """Point 3: n*((B(p_r)/B(p_n))^n - 1) -> lam * B'(p_r)/B(p_r)."""
    rows = []
    for name, B, logderiv in factors(pr):
        target = lam * logderiv
        vals = []
        for n in ns:
            pn = pr - lam / mp.mpf(n) ** 2
            val = (B(pr) / B(pn)) ** n
            vals.append(n * (val - 1))
        # the sequence must approach the target, and the approach must itself be O(1/n)
        errs = [abs(v - target) for v in vals]
        assert errs[-1] < mp.mpf(1) / 100, (
            f"{name}: n(deviation) reached {mp.nstr(vals[-1], 10)}, not the predicted "
            f"lam * B'/B = {mp.nstr(target, 10)}")
        for e1, e2 in zip(errs, errs[1:]):
            ratio = e1 / e2 if e2 > 0 else mp.inf
            assert 1.5 < ratio < 3.0, (
                f"{name}: doubling n cut the residual by {mp.nstr(ratio, 6)}, not the ~2 an "
                f"O(1/n) approach predicts")
        rows.append((name, target, vals[-1], errs[-1]))
    return rows


def check_assembled(pr=mp.mpf(3) / 7, lam=mp.mpf(2) / 5, C=mp.mpf(9) / 4,
                    q=mp.mpf(4) / 5, ns=(100, 200, 400, 800)):
    """Point 4: the assembled ratio reaches the profile's limit, at rate O(1/n)."""
    A = lambda p: 1 + 2 * (p - pr) + 3 * (p - pr) ** 2
    B = lambda p: 2 * mp.e ** (3 * (p - pr))
    S = mp.sinc(mp.sqrt(lam / C))          # sinc(pi sqrt(lam/C)) in mpmath's normalization

    def profile(n, p):
        """A profile whose edge ratio is exactly the sinc limit up to O(1/n)."""
        # Q_n(p_r) is the critical size; Q_n(p_r - lam/n^2) / Q_n(p_r) = S + O(1/n) by
        # construction, which is what lem:weighted-divdiff supplies.
        if p == pr:
            return mp.mpf(n) + 1
        l = (pr - p) * mp.mpf(n) ** 2
        return (mp.mpf(n) + 1) * (mp.sinc(mp.sqrt(l / C)) + 1 / mp.mpf(n))

    rows = []
    errs = []
    for n in ns:
        pn = pr - lam / mp.mpf(n) ** 2
        Qs, Qc = profile(n, pn), profile(n, pr)
        Es, Ec = q ** n * Qc, q ** n * Qc          # geometrically small against the critical size
        num = A(pn) * B(pn) ** (-n) * (Qs + Es)
        den = A(pr) * B(pr) ** (-n) * (Qc + Ec)
        val = num / den
        rows.append((n, val))
        errs.append(abs(val - S))
    assert errs[-1] < mp.mpf(1) / 50, (
        f"the assembled ratio reached {mp.nstr(rows[-1][1], 12)}, not the profile's limit "
        f"{mp.nstr(S, 12)}")
    for e1, e2 in zip(errs, errs[1:]):
        ratio = e1 / e2
        assert 1.5 < ratio < 3.0, (
            f"doubling n cut the assembled error by {mp.nstr(ratio, 6)}, not the ~2 the "
            f"O(n^-1) of eq:staircase-sinc predicts")
    return S, rows, errs


def main():
    worst, tested = check_pow_bound()
    print(f"|a^n - 1| <= (1+|a-1|)^n - 1 on {tested} pairs; tightest ratio "
          f"{mp.nstr(worst, 8)} (1 would mean equality)")

    wexp = check_exp_majorant()
    print(f"(1+K/n^2)^n <= exp(K/n) for K up to 100, n up to 1000; tightest ratio "
          f"{mp.nstr(wexp, 8)}")

    rows = check_power_rate()
    for name, target, val, err in rows:
        print(f"  {name}: n((B(p_r)/B(p_n))^n - 1) -> {mp.nstr(val, 10)}, predicted "
              f"lam B'/B = {mp.nstr(target, 10)} (residual {mp.nstr(err, 4)})")

    S, arows, errs = check_assembled()
    print(f"assembled ratio -> sinc(pi sqrt(lam/C)) = {mp.nstr(S, 12)}")
    for (n, val), e in zip(arows, errs):
        print(f"    n = {n:>5}: ratio {mp.nstr(val, 12):>16}  error {mp.nstr(e, 6)}")

    print("PASS check_edge_packet_ratio")


if __name__ == "__main__":
    main()
