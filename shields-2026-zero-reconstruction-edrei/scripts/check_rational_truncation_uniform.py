"""Does the rational-to-nonrational truncation converge uniformly in the degree?

`cor:functor-limit` already reaches the limit measure on the rational part of its domain, so
the only part of `thm:riesz` still quoted is the nonrational one.  One route to it approximates a
nonrational symbol by rational ones: with

    D_N(z) = (1 + z/N)^N  ->  e^z = D(z)   coefficientwise,

each `D_N` is a Schoenberg-Edrei symbol with `a = N`, `b = 0`, `gamma = 0`, `R = N`, so for
`k < N` the rank-`k` limit measure of `D_N` is supplied by the rational route.  Passing to
`N -> infinity` needs the approximation to hold *uniformly in `n`*: the interchange

    lim_n lim_N  p_l(n, k; D_N) / n  =  lim_N lim_n  p_l(n, k; D_N) / n

is exactly what the route consumes and is not free.  For fixed `n` the left inner limit is
automatic, since `P_{n,k}` depends polynomially on `d_0, ..., d_{n+k}` alone.

This script measures the defect

    E(N) = max_{n in ns} |p_l(n, k; D_N) - p_l(n, k; D)| / n,

in exact rational arithmetic, over a range of `n` at fixed `k`.  If `E(N) -> 0` the interchange
is plausible and the route is worth building; if `E(N)` stalls while the pointwise differences at
each fixed `n` go to zero, the route fails at exactly the uniformity step and the failure is the
finding.

Measured: `E(N)` falls as `1/N`, with `N * E(N)` constant at 1.3125 across `N = 6, 12, 24, 48`,
and `E` over the upper half of the degree window equal to `E` over the whole of it.  The defect is
the gap between the two limiting first moments rather than an error accumulating with `n`, so
nonuniformity in the degree is not what blocks the route.  What is still missing is a proof of the
bound: a stability estimate for the staircase determinants of two symbols close in coefficient
norm, with a constant independent of `n`.

Run: python3 check_rational_truncation_uniform.py
"""

from fractions import Fraction as Fr

from check_rank_k_power_sums import measure, plancherel_d, sym_d


def truncation_d(cap, N):
    """d_n of D_N(z) = (1 + z/N)^N: a rational symbol with R = N."""
    return sym_d(cap, Fr(0), [Fr(1, N)] * N, [])


def defect(table_N, table_ref, ns, L):
    """max over n of |p_l(N) - p_l(ref)| / n, per l, and the pointwise value at the largest n."""
    out = {}
    for l in range(1, L + 1):
        worst = max((abs(table_N[n][l] - table_ref[n][l]) / n, n) for n in ns)
        out[l] = (float(worst[0]), worst[1], float(abs(table_N[ns[-1]][l] - table_ref[ns[-1]][l])))
    return out


def main():
    k, L = 3, 3
    ns = list(range(8, 25))
    late = [n for n in ns if n >= 16]
    cap = max(ns) + k + 2

    dref = plancherel_d(cap)
    table_ref = measure(dref, k, ns, L)

    print("=" * 78)
    print(f"D(z) = e^z against D_N(z) = (1 + z/N)^N, rank k = {k}, n in {ns[0]}..{ns[-1]}")
    print("=" * 78)

    scaled = []
    for N in [6, 12, 24, 48]:
        table_N = measure(truncation_d(cap, N), k, ns, L)
        rows = defect(table_N, table_ref, ns, L)
        rows_late = defect(table_N, table_ref, late, L)
        worst = max(rows[l][0] for l in range(1, L + 1))
        worst_late = max(rows_late[l][0] for l in range(1, L + 1))
        parts = []
        for l in range(1, L + 1):
            e, nworst, tip = rows[l]
            parts.append(f"l={l}: E={e:.4e} (worst n={nworst})")
        print(f"N={N:3d}  " + "; ".join(parts))
        print(f"       E over the full window {ns[0]}..{ns[-1]}: {worst:.6e}   "
              f"over {late[0]}..{late[-1]}: {worst_late:.6e}   N*E = {N * worst:.6f}")
        # Uniformity in n is the whole question: the defect on the later window is the defect on
        # the full one, so restricting to larger degrees does not make the approximation worse.
        assert abs(worst_late - worst) <= 0.05 * worst, (
            f"N={N}: defect {worst_late} on the later window differs from {worst} on the full one")
        scaled.append((N, worst, N * worst))

    # The defect is O(1/N) with a constant that does not move: the truncation converges at a rate
    # independent of the degree, which is what the interchange of limits needs.
    base = scaled[0][2]
    for N, worst, prod in scaled:
        assert abs(prod - base) <= 0.01 * base, (
            f"N={N}: N*E = {prod} is not the constant {base}, so the defect is not O(1/N)")
    for (_, e1, _), (_, e2, _) in zip(scaled, scaled[1:]):
        assert e2 < e1, "the defect did not fall as the truncation improved"

    print()
    print(f"N * E is constant at {base:.6f} across N = {[N for N, _, _ in scaled]}")
    print("the defect in the normalized power sums is O(1/N) uniformly over the degree window,")
    print("so the rational-truncation route is not blocked at the interchange of limits")
    print()
    print("ALL PASS")


if __name__ == "__main__":
    main()
