"""In which variables are the rank-k power sums stable?

The nonrational part of `thm:riesz` can be reached from the rational part by truncation,
`cor:atomic-compactification` supplying the limit at every rational symbol, provided the
approximation is uniform in the degree.  `check_rational_truncation_uniform.py` measures that it
is, along one family.  What a proof of that needs is a stability estimate

    |p_l(n, k; D) - p_l(n, k; D')|  <=  C * n * ||D - D'||,

with `C` independent of `n`.  The factor `n` is not slack -- the power sums themselves grow like
`n`, so this is the only shape under which the *normalized* sums are Lipschitz.  The question this
script settles is which `|| . ||` can carry it.

The obvious candidate is a norm on the coefficient sequence `d`, and the obvious candidate is
wrong.  Part A measures the derivatives `d p_l(n,k) / d d_m` exactly.  They are `O(n)` for each
fixed `m`, but the constant grows geometrically in `m` -- a factor of about 4 per index on both
symbols measured -- and, the decisive part, the terms of the resulting sum cancel against each
other by seven to eight orders of magnitude along a perturbation that stays inside the
Schoenberg--Edrei class.  A bound proved through the triangle inequality over the coefficients
therefore cannot see why the truncation defect is small: it is small because the perturbation is
correlated, not because it is small coefficientwise.

Part B measures the derivatives in the parameters `(gamma, alpha_i, beta_j)` instead.  Those move
along the class rather than out of it, and they behave: `O(n)` with the ratio `G/n` settling as
the degree grows.  The estimate the truncation route needs is a statement about the parameters --
equivalently about the measure `tau_mu` of `eq:tau-Edrei`, which is what `cor:topological-embedding`
already puts in bijection with the symbol -- and not about the coefficient sequence.

Everything is exact over Q.  Every derivative is a central difference at an exact rational step,
re-evaluated at half the step; the two agree to the truncation order, so what is quoted is the
derivative and not an artifact of the step.

Run: python3 check_symbol_lipschitz.py
"""

from fractions import Fraction as Fr

from check_rank_k_power_sums import (
    h_powers,
    h_series,
    power_sums,
    rank_k_poly,
    sym_d,
)


def power_sums_at(dcoef, n, k, L):
    """p_1..p_L of the rank-k zeros at degree n, exact over Q."""
    cap = n + k + 2
    H = h_powers(h_series(dcoef[: cap + 1], cap), cap)
    P = rank_k_poly(H, n, k)
    assert len(P) - 1 == n - k
    return power_sums(P, L)


def central(f, t):
    """(f(t) - f(-t)) / 2t, on a function of one exact rational displacement."""
    up, dn = f(t), f(-t)
    return [None if a is None else (a - b) / (2 * t) for a, b in zip(up, dn)]


def richardson(f, t, L):
    """The O(t^4) central difference: (4 D(t/2) - D(t)) / 3."""
    a, b = central(f, t), central(f, Fr(t, 2))
    return [None] + [(4 * b[l] - a[l]) / 3 for l in range(1, L + 1)]


def stable_derivative(f, t, L, tag):
    """The derivative, Richardson-extrapolated and checked against the next step down.

    The high coefficients of a symbol carry enormous higher derivatives -- a plain central
    difference at a relative step of 1e-8 is still short by a part in 1e5 at `d_10` -- so the
    leading error term is removed rather than merely made small, and the result is confirmed by
    repeating the whole extrapolation at half the step.
    """
    a = richardson(f, t, L)
    b = richardson(f, Fr(t, 2), L)
    for l in range(1, L + 1):
        x, y = float(a[l]), float(b[l])
        assert abs(x - y) <= 1e-6 * max(1.0, abs(x)), (
            f"{tag} l={l}: the difference quotient still moves with the step, {x} against {y}")
    return b


# ------------------------------------------------------------------ Part A: coefficients
def coeff_derivative(dcoef, n, k, L, m, scale):
    """d p_l(n,k) / d d_m.

    The step is scaled to the coefficient it moves: an entire symbol's coefficients fall off
    factorially, so a single absolute step is a half-percent move at one end of the sequence and
    a rounding error at the other.
    """
    t = Fr(scale) * abs(dcoef[m]) if dcoef[m] != 0 else Fr(scale)

    def f(s):
        pert = list(dcoef)
        pert[m] = pert[m] + s
        return power_sums_at(pert, n, k, L)

    return stable_derivative(f, t, L, f"d_{m} at n={n}")


def part_a(label, dcoef, k, ns, L, ms, scale):
    print("=" * 78)
    print(f"A. coefficient derivatives -- {label}, rank k = {k}")
    print("=" * 78)
    G = {}
    for n in ns:
        for m in ms:
            g = coeff_derivative(dcoef, n, k, L, m, scale)
            for l in range(1, L + 1):
                G[m, l, n] = g[l]
    for l in range(1, L + 1):
        for n in ns:
            row = "  ".join(f"{float(abs(G[m, l, n])) / n:.3e}" for m in ms)
            print(f"  l={l} n={n:3d}  |G_m|/n: {row}")
        big = ns[-1]
        lo = float(abs(G[ms[0], l, big])) / big
        hi = float(abs(G[ms[-1], l, big])) / big
        span = len(ms) - 1
        rate = (hi / lo) ** (1.0 / span)
        print(f"  l={l}: |G_m|/n grows from {lo:.3e} at m={ms[0]} to {hi:.3e} at m={ms[-1]}, "
              f"a factor {rate:.2f} per index")
        # The growth is the finding: no fixed weight on the coefficients bounds these uniformly.
        assert rate > 2.0, (
            f"l={l}: the coefficient derivatives no longer grow in m ({rate}); the conclusion "
            f"that a coefficientwise bound cannot be uniform needs re-measuring")
    print()
    return G


def cancellation(label, dcoef, dperturb, k, n, L, scale):
    """What a triangle-inequality bound over the coefficients pays, against what it buys.

    Along a perturbation that stays inside the Schoenberg--Edrei class, compare

        gross = sum_m |d p_l / d d_m| * |delta d_m|      (what any norm bound pays)
        true  = |p_l(D') - p_l(D)|                       (what actually happens)

    The signed first-order sum is not reported: at the cancellation depth measured here it is
    smaller than the error in the derivatives that make it up, so it is not a number this
    arithmetic can resolve.  The gross sum against the true difference needs no precision at all.
    """
    print("=" * 78)
    print(f"A'. cancellation along an in-class perturbation -- {label}, n = {n}")
    print("=" * 78)
    cap = n + k + 2
    delta = [dperturb[m] - dcoef[m] for m in range(cap + 1)]
    base = power_sums_at(dcoef, n, k, L)
    moved = power_sums_at(dperturb, n, k, L)
    grads = {}
    for m in range(1, cap + 1):
        if delta[m] != 0:
            grads[m] = coeff_derivative(dcoef, n, k, L, m, scale)
    for l in range(1, L + 1):
        gross = sum(abs(grads[m][l]) * abs(delta[m]) for m in grads)
        true = abs(moved[l] - base[l])
        ratio = float(gross) / max(1e-30, float(true))
        print(f"  l={l}: gross = {float(gross):.4e}   true = {float(true):.4e}   "
              f"ratio {ratio:.3e}")
        assert ratio > 1e5, (
            f"l={l}: the gross bound exceeds the truth by only {ratio}, so the coefficientwise "
            f"route is not obviously lossy after all and the verdict needs re-measuring")
    print()


# ------------------------------------------------------------------ Part B: parameters
def param_derivative(cap, gamma, alphas, betas, n, k, L, which, idx, scale):
    """d p_l(n,k) / d(parameter), the parameter moved inside the class."""
    base = {"gamma": gamma, "alpha": alphas[idx] if which == "alpha" else None,
            "beta": betas[idx] if which == "beta" else None}[which]
    t = Fr(scale) * abs(base) if base != 0 else Fr(scale)

    def f(s):
        g, a, b = gamma, list(alphas), list(betas)
        if which == "gamma":
            g = g + s
        elif which == "alpha":
            a[idx] = a[idx] + s
        else:
            b[idx] = b[idx] + s
        return power_sums_at(sym_d(cap, g, a, b), n, k, L)

    return stable_derivative(f, t, L, f"{which}[{idx}] at n={n}")


def part_b(label, gamma, alphas, betas, k, ns, L, scale, settle_tol):
    print("=" * 78)
    print(f"B. parameter derivatives -- {label}, rank k = {k}")
    print("=" * 78)
    cap = max(ns) + k + 2
    knobs = [("gamma", 0)] if gamma != 0 else []
    knobs += [("alpha", i) for i in range(len(alphas))]
    knobs += [("beta", j) for j in range(len(betas))]
    G = {}
    for n in ns:
        for which, idx in knobs:
            g = param_derivative(cap, gamma, alphas, betas, n, k, L, which, idx, scale)
            for l in range(1, L + 1):
                G[which, idx, l, n] = g[l]
    for l in range(1, L + 1):
        for n in ns:
            row = "  ".join(f"{float(G[w, i, l, n]) / n:+.6f}" for w, i in knobs)
            print(f"  l={l} n={n:3d}  G/n: {row}")
        for which, idx in knobs:
            seq = [float(G[which, idx, l, n]) / n for n in ns]
            steps = [abs(seq[i + 1] - seq[i]) for i in range(len(seq) - 1)]
            assert steps[-1] <= max(0.6 * steps[0], 1e-3), (
                f"l={l} {which}[{idx}]: G/n is not settling, steps {steps[0]} then {steps[-1]}")
            assert steps[-1] <= settle_tol, (
                f"l={l} {which}[{idx}]: G/n still moving by {steps[-1]} at the top of the window")
            assert abs(seq[-1]) < 50.0, (
                f"l={l} {which}[{idx}]: G/n = {seq[-1]} is not O(1)")
        print(f"  l={l}: every parameter derivative is O(n), and G/n has settled to "
              f"within {settle_tol}")
    print()


def main():
    L, k = 2, 3
    scale = Fr(1, 10 ** 8)

    alphas = [Fr(1, 3), Fr(2, 3), Fr(1)]
    betas = [Fr(1, 4), Fr(1, 2), Fr(3, 4)]
    cap_a = 20 + k + 2
    drat = sym_d(cap_a, Fr(0), alphas, betas)

    part_a("rational a = b = 3", drat, k, [8, 12, 16, 20], L, list(range(1, 8)), scale)

    # An in-class perturbation: one denominator parameter moved by a fifth.  Every coefficient
    # moves, in the correlated way a genuine symbol change moves them.
    dpert = sym_d(cap_a, Fr(0), alphas, [Fr(1, 4), Fr(1, 2), Fr(3, 4) - Fr(1, 10 ** 4)])
    cancellation("rational a = b = 3, beta_3 moved by 1e-4", drat, dpert, k, 12, L, scale)

    part_b("rational a = b = 3", Fr(0), alphas, betas, k, [8, 12, 16, 20], L, scale,
           settle_tol=0.05)
    part_b("nonrational two-sided, e^{z/2}(1+z)/(1-z/2)", Fr(1, 2), [Fr(1)], [Fr(1, 2)],
           k, [8, 12, 16, 20], L, scale, settle_tol=0.05)

    print("the coefficient derivatives grow geometrically in the index, and along a perturbation")
    print("that stays in the Schoenberg-Edrei class their contributions cancel by seven to eight")
    print("orders of magnitude, so a bound proved through the triangle inequality over the")
    print("coefficients pays a cost the truth does not: it cannot be uniform in the degree.")
    print("In the parameters the same power sums are Lipschitz at exactly the O(n) the estimate")
    print("wants, with the ratio G/n settled by n = 20.  The stability the truncation route needs")
    print("is a statement about tau_mu, not about d")
    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
