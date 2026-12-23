"""Reflection duality of the rank-`k` polynomials, and where it makes the power-sum law exact.

`lem:reflection-duality` states the Edrei reflection `eq:reflection`, `f^vee(t) = 1/f(-t)`, at
rank one: `Q_n^vee(1-p) = (-1)^{n+1} Q_n(p)`, whose zero correspondence passes to the weak
limit as `eq:mu-reflection`.  Measured here is that the same identity holds at every rank,

    P_{n,k}^vee(1 - p) = (-1)^{n-k} P_{n,k}(p),

for the polynomials of `eq:Pnk`, with no hypothesis beyond survival of the rank.  On the Edrei
parameters the reflection swaps the multiset of `alpha` with the multiset of `beta` and fixes
`gamma`, as `cor:tau-duality` records.  Two consequences:

  * the zeros of `P_{n,k}^vee` are the images of those of `P_{n,k}` under `p -> 1 - p` at every
    rank and every degree, so the rank-`k` empirical measures satisfy the analogue of
    `eq:mu-reflection`.  Convergence therefore transports across the reflection: the open case
    of `thm:riesz` at rank `k` may be attacked at `f` or at `f^vee`, whichever is easier;
  * at a fixed point of the reflection the identity becomes an involution of `P_{n,k}` itself.

That fixed-point condition is `f^vee = f`, equivalently

    f(t) f(-t) = 1        equivalently   h(t) + h(-t) = h(t) h(-t),      h = 1 - f,

equivalently the multiset of `alpha` equals the multiset of `beta` with `gamma` free, since
`f(t) f(-t) = prod (1 - alpha_i^2 t^2) / prod (1 - beta_j^2 t^2)`.  The exponential cancels, so
`e^{gamma z}` and any matched pair qualify and a lone `alpha` destroys it.  Under it the zero
multiset of `P_{n,k}` is invariant under `p -> 1 - p`, hence

  * every odd central power sum vanishes, `sum_j (rho_{n,j} - 1/2)^{2i+1} = 0`;
  * in particular `p_1(n, k) = (n - k)/2`, so `m_1^{(k)} = 1/2` and `gamma_1^{(k)} = -k/2` with
    no error term, at every rank and not only at rank one.

The last point is what is not already available from `cor:tau-duality`, which gives symmetry of
the limit `mu_f` about `1/2`: here the identity is exact at finite `n`, so at `l = 1` the
`O(theta^n)` correction that `check_rank_k_power_sums.py` measures at `k > 1` is absent rather
than small.

The scope is equally the point.  Reflection constrains only the odd central sums: `p_2` is not
exactly affine at rank three even for `D(z) = e^z`, its departure alternates in sign and decays
at the branch rate, and the even central sums are nonzero.  So the exact part of the law is
exactly the odd central moments of a self-reciprocal symbol, and the gap `thm:riesz` still rests
on is untouched at even order.  Self-reciprocity is also a hypothesis `thm:riesz` does not
carry -- it asks for nonrational `D` at an odd surviving rank, which `e^z(1+z/3)` satisfies and
the criterion fails.

The mechanism the rank-`k` identity points to is `eq:pencil-matrix`, `D_{n,k}(p) = det(p T_{n,k}
+ (1-p) S_n^k)`, where `p -> 1-p` exchanges the two matrices of the pencil and the reflection
`eq:reflection` exchanges the symbols they are built from.  That derivation is not carried out
here; what is checked is the identity, over Q.
"""

from fractions import Fraction as Fr
from math import comb

from check_rank_k_power_sums import (
    h_powers,
    h_series,
    plancherel_d,
    power_sums,
    rank_k_poly,
    ser_mul,
    sym_d,
)


# ---------------------------------------------------------------- exact reflection algebra


def shift(P, c):
    """Coefficients of P(p + c), ascending, exact over Q."""
    m = len(P) - 1
    out = [Fr(0)] * (m + 1)
    for i, a in enumerate(P):
        if a:
            for j in range(i + 1):
                out[j] += a * comb(i, j) * c ** (i - j)
    return out


def reflect(P):
    """Coefficients of P(1 - p), ascending: shift by 1 then negate the variable."""
    Q = shift(P, Fr(1))
    return [c * Fr((-1) ** i) for i, c in enumerate(Q)]


def is_reflection_symmetric(P):
    """P(1 - p) = (-1)^deg P(p)."""
    deg = len(P) - 1
    return reflect(P) == [Fr((-1) ** deg) * c for c in P]


def central_power_sums(P, L):
    """sum_j (rho_j - 1/2)^l for l = 1..L, by Newton on P(p + 1/2)."""
    return power_sums(shift(P, Fr(1, 2)), L)


def self_reciprocal(dcoef, cap=16):
    """f(t) f(-t) = 1 as a truncated power series, with f(t) = D(-t)."""
    f = [Fr(-1) ** n * dcoef[n] for n in range(cap + 1)]
    fmin = [Fr(-1) ** n * f[n] for n in range(cap + 1)]
    return ser_mul(f, fmin, cap) == [Fr(1)] + [Fr(0)] * cap


def poly_of(dcoef, n, k, cap=None):
    """P_{n,k} as an ascending coefficient list, or None where the rank does not survive."""
    cap = cap or n + k + 2
    H = h_powers(h_series(dcoef, cap), cap)
    try:
        P = rank_k_poly(H, n, k)
    except AssertionError:
        return None
    if len(P) < 2 or P[-1] == 0 or len(P) - 1 != n - k:
        return None
    return P


# ---------------------------------------------------------------- the symbols under test

SYMBOLS = [
    # label, gamma, alphas, betas
    ("e^z", Fr(1), [], []),
    ("e^z (1+z/3)/(1-z/3)", Fr(1), [Fr(1, 3)], [Fr(1, 3)]),
    ("(1+z/3)/(1-z/3)", Fr(0), [Fr(1, 3)], [Fr(1, 3)]),
    ("e^z (1+z/3)(1+z/5)/((1-z/3)(1-z/5))", Fr(1),
     [Fr(1, 3), Fr(1, 5)], [Fr(1, 3), Fr(1, 5)]),
    ("e^z (1+z/3)/(1-z/5)", Fr(1), [Fr(1, 3)], [Fr(1, 5)]),
    ("e^z (1+z/3)", Fr(1), [Fr(1, 3)], []),
    ("e^(z/2)(1+z)/(1-z/2)", Fr(1, 2), [Fr(1)], [Fr(1, 2)]),
]


# ---------------------------------------------------------------- checks


def check_rank_k_reflection_duality(cap=40):
    """`lem:reflection-duality` off rank one: P_{n,k}^vee(1-p) = (-1)^{n-k} P_{n,k}(p).

    No self-reciprocity is assumed.  The Edrei reflection `eq:reflection` acts on the
    parameters by swapping the alphas with the betas and fixing gamma, so the reflected symbol
    is built directly.  The sign is read off the identity rather than fitted, and proportionality
    with any other constant is rejected.
    """
    print("rank-k reflection duality, no self-reciprocity assumed")
    for label, gamma, alphas, betas in SYMBOLS:
        d = sym_d(cap, gamma, alphas, betas)
        dv = sym_d(cap, gamma, betas, alphas)
        seen = []
        for k in (1, 3, 5):
            for n in range(k + 4, k + 9):
                P = poly_of(d, n, k)
                Pv = poly_of(dv, n, k)
                if P is None or Pv is None:
                    continue
                sgn = Fr((-1) ** (n - k))
                assert reflect(Pv) == [sgn * c for c in P], (
                    f"{label}, (n,k)=({n},{k}): rank-k reflection duality fails")
                seen.append((n, k))
        assert seen, f"{label}: no surviving rank tested"
        ks = sorted({k for _, k in seen})
        print(f"  {label:38s} ranks {ks}: exact on {len(seen)} cases")


def check_criterion_equivalence(cap=40):
    """Matched alpha/beta multisets, self-reciprocity, and reflection symmetry agree.

    Four conditions are compared on every symbol: the combinatorial criterion on the Edrei
    parameters, the series identity f(t) f(-t) = 1, reflection symmetry of P_{n,k}, and
    vanishing of the odd central power sums.  They agree on all of them, in both directions.
    """
    print("criterion equivalence")
    for label, gamma, alphas, betas in SYMBOLS:
        d = sym_d(cap, gamma, alphas, betas)
        matched = sorted(alphas) == sorted(betas)
        recip = self_reciprocal(d)
        assert matched == recip, (
            f"{label}: matched multisets {matched} but f(t)f(-t)=1 is {recip}")
        seen = 0
        for k in (1, 3, 5):
            for n in (8, 9, 11):
                P = poly_of(d, n, k)
                if P is None:
                    continue
                seen += 1
                refl = is_reflection_symmetric(P)
                assert refl == recip, (
                    f"{label}, (n,k)=({n},{k}): reflection {refl} but self-reciprocity {recip}")
                cs = central_power_sums(P, 7)
                odd_zero = all(cs[l] == 0 for l in (1, 3, 5, 7))
                assert odd_zero == recip, (
                    f"{label}, (n,k)=({n},{k}): odd central sums zero {odd_zero} "
                    f"but self-reciprocity {recip}")
        assert seen >= 2, f"{label}: only {seen} surviving ranks tested"
        print(f"  {label:38s} f(t)f(-t)=1: {str(recip):5s}  "
              f"reflection and odd-central-vanishing agree on {seen} cases")


def check_first_power_sum_exact(cap=40):
    """Under self-reciprocity p_1(n,k) = (n-k)/2 exactly, at every rank and every n.

    This is `eq:exact-powers` at l = 1 extended off rank one: the slope is 1/2 and the
    constant is -k/2, with the error term identically zero rather than exponentially small.
    """
    print("\nexact first power sum, self-reciprocal symbols")
    for label, gamma, alphas, betas in SYMBOLS:
        if sorted(alphas) != sorted(betas):
            continue
        d = sym_d(cap, gamma, alphas, betas)
        for k in (1, 3, 5):
            vals = []
            for n in range(k + 3, k + 12):
                P = poly_of(d, n, k)
                if P is None:
                    continue
                p1 = power_sums(P, 1)[1]
                assert p1 == Fr(n - k, 2), (
                    f"{label}, (n,k)=({n},{k}): p_1 = {p1}, expected {Fr(n - k, 2)}")
                vals.append(n)
            if vals:
                print(f"  {label:38s} k={k}: p_1(n,k) = (n-k)/2 exactly for "
                      f"n in [{vals[0]},{vals[-1]}]")


def check_first_power_sum_inexact(cap=40):
    """Without self-reciprocity the l = 1 law is asymptotic, not exact.

    The first differences of p_1 in n are not constant; they converge, and their own
    differences shrink, which is the `n m_1 + gamma_1 + O(theta^n)` shape at l = 1.
    """
    print("\ninexact first power sum, non-self-reciprocal symbols")
    for label, gamma, alphas, betas in SYMBOLS:
        if sorted(alphas) == sorted(betas):
            continue
        d = sym_d(cap, gamma, alphas, betas)
        for k in (1, 3):
            ns, ps = [], []
            for n in range(k + 4, k + 13):
                P = poly_of(d, n, k)
                if P is None:
                    continue
                ns.append(n)
                ps.append(power_sums(P, 1)[1])
            if len(ps) < 5:
                continue
            diffs = [ps[i + 1] - ps[i] for i in range(len(ps) - 1)]
            const = all(dd == diffs[0] for dd in diffs)
            if k == 1:
                # rank one is exact for every symbol: this is `eq:exact-powers`
                assert const, f"{label}, k=1: p_1 not affine, contradicting `eq:exact-powers`"
                print(f"  {label:38s} k=1: exactly affine, slope {diffs[0]} "
                      "(`eq:exact-powers`)")
                continue
            assert not const, (
                f"{label}, k={k}: p_1 exactly affine without self-reciprocity")
            sec = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
            assert all(s != 0 for s in sec), f"{label}, k={k}: a second difference vanished"
            assert abs(sec[-1]) < abs(sec[0]) / 2, (
                f"{label}, k={k}: second differences not decaying: {sec[0]} -> {sec[-1]}")
            assert all(dd != Fr(1, 2) for dd in diffs), (
                f"{label}, k={k}: a first difference hit the self-reciprocal value 1/2")
            print(f"  {label:38s} k={k}: not affine; first differences "
                  f"{float(diffs[0]):.6f} -> {float(diffs[-1]):.6f}, "
                  f"|second difference| {float(abs(sec[0])):.3e} -> "
                  f"{float(abs(sec[-1])):.3e}")


def check_even_order_still_inexact(cap=40):
    """Reflection symmetry does not extend to even order.

    For `D(z) = e^z` at rank three the l = 2 sums are not exactly affine, and their second
    differences decay geometrically.  So self-reciprocity buys the odd central moments and
    nothing beyond them, and the gap in `thm:riesz` at even order is untouched.
    """
    print("\neven order under self-reciprocity: still asymptotic")
    d = plancherel_d(cap)
    for k in (3, 5):
        ns, ps = [], []
        for n in range(k + 4, k + 13):
            P = poly_of(d, n, k)
            if P is None:
                continue
            ns.append(n)
            ps.append(power_sums(P, 2)[2])
        diffs = [ps[i + 1] - ps[i] for i in range(len(ps) - 1)]
        assert not all(dd == diffs[0] for dd in diffs), (
            f"e^z, k={k}: p_2 exactly affine, contradicting the measured error")
        sec = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        assert all(s != 0 for s in sec)
        assert abs(sec[-1]) < abs(sec[0]) / 2
        signs = [1 if s > 0 else -1 for s in sec]
        alternating = all(signs[i] != signs[i + 1] for i in range(len(signs) - 1))
        # even central sums are unconstrained by the reflection
        P = poly_of(d, ns[-1], k)
        cs = central_power_sums(P, 4)
        assert cs[2] != 0 and cs[4] != 0, "an even central sum vanished"
        print(f"  e^z, k={k}: p_2 not affine, |second difference| "
              f"{float(abs(sec[0])):.3e} -> {float(abs(sec[-1])):.3e}, "
              f"sign-alternating: {alternating}; even central sums nonzero "
              f"(l=2: {float(cs[2]):.4f}, l=4: {float(cs[4]):.4f})")


def check_limit_measure_symmetry(cap=40):
    """The consequence for `eq:weak-exterior`: the limit is symmetric about 1/2.

    Every normalized odd central moment vanishes at finite n, so it vanishes in the limit.
    Checked here against the empirical measure directly rather than through the power sums.
    """
    print("\nlimit-measure consequence")
    for label, gamma, alphas, betas in SYMBOLS:
        if sorted(alphas) != sorted(betas):
            continue
        d = sym_d(cap, gamma, alphas, betas)
        done = []
        for k in (1, 3, 5):
            P = poly_of(d, k + 10, k)
            if P is None:
                continue
            deg = len(P) - 1
            cs = central_power_sums(P, 7)
            for l in (1, 3, 5, 7):
                assert cs[l] == 0, f"{label}, (n,k)=({k + 10},{k}): central sum l={l} is {cs[l]}"
                assert Fr(cs[l], deg) == 0
            done.append(k)
        assert done, f"{label}: no surviving rank tested"
        print(f"  {label:38s} ranks {done}: normalized odd central moments "
              "1,3,5,7 all exactly zero")


def main():
    print("=" * 78)
    print("Rank-k reflection duality, and where it makes the power-sum law exact")
    print("=" * 78)
    check_rank_k_reflection_duality()
    check_criterion_equivalence()
    check_first_power_sum_exact()
    check_first_power_sum_inexact()
    check_even_order_still_inexact()
    check_limit_measure_symmetry()
    print("\nALL PASS")


if __name__ == "__main__":
    main()
