"""Second differences of the rank-`k` power sums, and the affine law they force.

`thm:riesz` needs the normalized power sums of the zeros of `P_{n,k}` from `eq:Pnk` to
converge.  `check_rank_k_power_sums.py` measures the law they obey,

    p_l(n, k) = n m_l^{(k)} + gamma_l^{(k)} + O(theta^n),

which is what `RankKPowerSums.exists_tendsto_empirical_of_affine_add_geometric` consumes.
That law names two constants, and an algebraic proof of it has to produce both: `m_l^{(k)}`
is a branch-product coefficient and `gamma_l^{(k)}` is whatever the expansion leaves behind.

The convergence does not need either constant.  Taking the second difference in `n` kills
them both, so the whole of the law follows from

    |p_l(n + 2, k) - 2 p_l(n + 1, k) + p_l(n, k)| <= C theta^n,

a statement about the determinant sequence alone with no constant to identify.  Summing
twice recovers `m_l^{(k)}` and `gamma_l^{(k)}` as limits, with the geometric tail intact and
a constant inflated by `(1 - theta)^{-2}`.  That implication is
`EdreiRecon.SecondDifference.exists_affine_of_geometric_secondDiff`; what is measured here is
its hypothesis, and its conclusion at the constants the construction produces.

Three claims, each an assertion:

  (i)   the second differences decay geometrically, at a rate below one, and for the
        Plancherel symbol at rank 3 at the branch ratio `theta = 1/2` that
        `check_rank_k_power_sums.py` predicts for the residual itself;
  (ii)  the first differences obey `|d(n) - A| <= C theta^n / (1 - theta)`, the intermediate
        bound of the construction, with `A = m_l^{(k)}`;
  (iii) the power sums obey `|p_l(n) - (A n + B)| <= C theta^n / (1 - theta)^2`, the
        conclusion, at the `A` and `B` the construction produces.

One case is degenerate and is asserted as such rather than fitted: for the Plancherel symbol
at rank 3, `l = 1` has second differences identically zero over the whole window, so
`p_1(n, 3)` is affine in `n` exactly.  That is the hypothesis at `C = 0`, and the conclusion
is then an exact identity, which is what gets checked.  The degeneracy is not special to
`e^z`: it holds for every self-reciprocal symbol, `f(t) f(-t) = 1`, at every rank, and
`check_reflection_symmetry.py` isolates the criterion and its scope.

`thm:riesz` asks for a nonrational `D` and an odd surviving rank, and the cases run here are
exactly that: the Plancherel symbol at ranks 3 and 5, and `e^{z/2}(1 + z)/(1 - z/2)` at rank
3.  A rational symbol is out of scope twice over, and measurably so: it carries only finitely
many surviving ranks, `check_rank_ceiling` asserting that `D_{n,k}` vanishes identically for
`a = b = 1` at `k = 2` and for `a = b = 2` at `k = 3`; and at `a = b = 2, k = 2`, the last
rank it does carry, `P_{n,2}` has every coefficient positive, so none of its zeros is in
`[0, 1]` and the empirical measures of `eq:weak-exterior` are not supported where the theorem
places them.  That case is checked as a negative, not fitted.

The power sums are exact over `Q` throughout, from `check_rank_k_power_sums.measure`; only
the least-squares rate fit and the final comparisons run in `mpmath`.
"""

from fractions import Fraction as Fr

import mpmath as mp

from check_rank_k_power_sums import (h_powers, h_series, measure, plancherel_d,
                                    rank_k_poly, staircase_at, sym_d)

mp.mp.dps = 40


def to_mp(q):
    """A Fraction as an mpmath float, without going through float64."""
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)


def first_differences(table, ns, l):
    """d(n) = p_l(n + 1) - p_l(n), exact over Q."""
    return [(n, table[n + 1][l] - table[n][l]) for n in ns if n + 1 in table]


def second_differences(table, ns, l):
    """Delta^2 p_l(n) = p_l(n + 2) - 2 p_l(n + 1) + p_l(n), exact over Q."""
    return [(n, table[n + 2][l] - 2 * table[n + 1][l] + table[n][l])
            for n in ns if n + 2 in table]


def geometric_fit(pairs):
    """Least squares of log|v| against n: returns theta with |v(n)| ~ C theta^n.

    A subdominant conjugate pair of branches makes the sequence oscillate inside its
    envelope, so consecutive ratios are meaningless near a sign change and the slope of the
    fit is what carries the rate.  Exact zeros are dropped rather than clamped.
    """
    nz = [(n, abs(to_mp(v))) for n, v in pairs if v != 0]
    assert len(nz) >= 4, f"only {len(nz)} nonzero values, too few to fit a rate"
    xs = [mp.mpf(n) for n, _ in nz]
    ys = [mp.log(r) for _, r in nz]
    nn = len(xs)
    xb = sum(xs) / nn
    yb = sum(ys) / nn
    num = sum((x - xb) * (y - yb) for x, y in zip(xs, ys))
    den = sum((x - xb) ** 2 for x in xs)
    return mp.e ** (num / den)


def envelope_constant(pairs, theta):
    """The smallest C with |v(n)| <= C theta^n on the whole window."""
    best = mp.mpf(0)
    for n, v in pairs:
        best = max(best, abs(to_mp(v)) / theta ** n)
    return best


def check_exactly_affine(table, ns, l):
    """The `C = 0` case: assert p_l(n) = A n + B as an identity over Q."""
    d1 = first_differences(table, ns, l)
    A = d1[-1][1]
    nlast = max(table)
    B = table[nlast][l] - A * nlast
    for n in ns:
        assert table[n][l] == A * n + B, (
            f"l={l}: second differences vanish but p({n}) = {table[n][l]} "
            f"is not {A} * {n} + {B}"
        )
    print(f"  l={l}: second differences identically zero; "
          f"p_l(n) = {A} n + {B} exactly")


def check_rank_ceiling(cap, n=12):
    """A rational symbol carries finitely many ranks: `D_{n,k}` is identically zero past it.

    Measured at `n = 12`: one alpha and one beta leave only `k = 1`, two of each leave
    `k <= 2`.  This is what decides the rank the rational case below is run at.
    """
    for al, be, klast, kdead in [
        ([Fr(1)], [Fr(1, 2)], 1, 2),
        ([Fr(1), Fr(1, 3)], [Fr(1, 2), Fr(1, 4)], 2, 3),
    ]:
        H = h_powers(h_series(sym_d(cap, Fr(0), al, be), cap), cap)
        live = [staircase_at(H, n, klast, Fr(p)) for p in range(1, 5)]
        dead = [staircase_at(H, n, kdead, Fr(p)) for p in range(1, 5)]
        assert any(v != 0 for v in live), (
            f"a = {len(al)}, b = {len(be)}: D_{{{n},{klast}}} vanishes at every test point"
        )
        assert all(v == 0 for v in dead), (
            f"a = {len(al)}, b = {len(be)}: D_{{{n},{kdead}}} is not identically zero"
        )
        print(f"  a = {len(al)}, b = {len(be)}: rank {klast} survives, rank {kdead} is zero")


def check_no_unit_zeros(cap, n=12):
    """At `a = b = 2, k = 2` every coefficient of `P_{n,2}` is positive, so no zero is real
    and nonnegative.  A rational symbol is outside `thm:riesz` by hypothesis; this is what
    goes wrong if the hypothesis is dropped.
    """
    H = h_powers(h_series(sym_d(cap, Fr(0), [Fr(1), Fr(1, 3)], [Fr(1, 2), Fr(1, 4)]), cap), cap)
    P = rank_k_poly(H, n, 2)
    assert all(c > 0 for c in P), f"P_{{{n},2}} has a nonpositive coefficient: {P}"
    print(f"  a = b = 2, k = 2: every coefficient of P_{{{n},2}} is positive, "
          f"so no zero lies in [0, 1]")


def report(label, dcoef, k, ns, L, theta_pred=None, theta_bound=mp.mpf("0.95")):
    print()
    print("=" * 78)
    print(f"{label}, rank k = {k}, n in [{ns[0]}, {ns[-1]}]")
    print("=" * 78)
    table = measure(dcoef, k, ns, L)

    for l in range(1, L + 1):
        d2 = second_differences(table, ns, l)
        if all(v == 0 for _, v in d2):
            check_exactly_affine(table, ns, l)
            continue

        theta = geometric_fit(d2)
        C = envelope_constant(d2, theta)

        assert theta < theta_bound, (
            f"l={l}: second differences decay at {theta}, not below {theta_bound}"
        )
        if theta_pred is not None:
            assert 0.7 * theta_pred < theta < 1.4 * theta_pred, (
                f"l={l}: second-difference rate {theta} away from the branch ratio "
                f"{theta_pred}"
            )

        # (ii) the intermediate bound.  A is the limit of the first differences; the last
        # available one stands in for it, and the bound is checked well below that index.
        d1 = first_differences(table, ns, l)
        A = to_mp(d1[-1][1])
        cut = len(d1) - 4
        bound1 = C / (1 - theta)
        worst1 = mp.mpf(0)
        for n, v in d1[:cut]:
            worst1 = max(worst1, abs(to_mp(v) - A) / theta ** n)
        assert worst1 <= bound1, (
            f"l={l}: |d(n) - A| needs {worst1} theta^n, above C/(1-theta) = {bound1}"
        )

        # (iii) the conclusion, at the B the construction produces.
        nlast = max(table)
        B = to_mp(table[nlast][l]) - A * nlast
        bound2 = C / (1 - theta) ** 2
        worst2 = mp.mpf(0)
        for n in ns[:cut]:
            worst2 = max(worst2, abs(to_mp(table[n][l]) - (A * n + B)) / theta ** n)
        assert worst2 <= bound2, (
            f"l={l}: |p(n) - (An + B)| needs {worst2} theta^n, above "
            f"C/(1-theta)^2 = {bound2}"
        )

        print(f"  l={l}: theta={mp.nstr(theta, 6)}  C={mp.nstr(C, 6)}  "
              f"A={mp.nstr(A, 10)}  B={mp.nstr(B, 10)}")
        print(f"        |d - A|: needs {mp.nstr(worst1, 6)} <= {mp.nstr(bound1, 6)}   "
              f"|p - (An+B)|: needs {mp.nstr(worst2, 6)} <= {mp.nstr(bound2, 6)}")


def main():
    L = 3

    # Plancherel, D(z) = e^z.  Nonrational, and the branch ratio at rank 3 is 1/2.
    report("D(z) = e^z", plancherel_d(60), 3, list(range(8, 29)), L,
           theta_pred=mp.mpf("0.5"), theta_bound=mp.mpf("0.80"))

    report("D(z) = e^z", plancherel_d(60), 5, list(range(12, 31)), L,
           theta_pred=mp.mpf("2") / 3, theta_bound=mp.mpf("0.90"))

    # Nonrational with both a finite alpha and a finite beta.
    cap = 40
    dE = sym_d(cap, Fr(1, 2), [Fr(1)], [Fr(1, 2)])
    report("D(z) = e^(z/2)(1 + z)/(1 - z/2)", dE, 3, list(range(9, 29)), L)

    # Why no rational case: finitely many surviving ranks, and the zeros of the last one
    # leave `[0, 1]`.
    print()
    print("=" * 78)
    print("Rational symbols: the rank ceiling, and the zeros of the last surviving rank")
    print("=" * 78)
    check_rank_ceiling(cap)
    check_no_unit_zeros(cap)

    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
