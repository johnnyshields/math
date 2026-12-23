#!/usr/bin/env python3
r"""Appendix A: the simultaneous contour deformation of \eqref{eq:app-packet-extraction}.

The formal statement of Proposition \ref{prop:app-local-extraction} at general rank turns
one contour deformation into a sum over selections: each of the \(k\) variables is either
pushed out to the large circle \(|t| = R\) or replaced by a small circle of radius
\(\varepsilon\) about one of the \(N\) marked points \(\zeta_i\), and a term carries a
factor \(-1\) for each variable that took a residue.  The Lean development states this as

    torusIntegral G 0 (fun _ => rho)
      = sum over s : Fin k -> Option (Fin N) of
          mixSign s * torusIntegral G (center of s) (radius of s),

with `mixSign s = (-1)^(number of a with s a ≠ none)`.  Three things are checked here on a
concrete meromorphic integrand of the shape \eqref{eq:app-andreief}:

  (a) the one-variable primitive, in the exact orientation the induction consumes,
      \(\oint_{|t|=\rho} = \oint_{|t|=R} - \sum_i \oint_{|t-\zeta_i|=\varepsilon}\), and
      that it continues to hold when the *other* variables sit on small circles about
      roots rather than on a circle centered at the origin --- which is what makes the
      \(k\) deformations independent, and which relies on \(\Delta(t)^2\) sitting in the
      numerator so that no pole at \(t_a = t_b\) is crossed;
  (b) the full expansion at \(k = 2\) and \(k = 3\), against its \((N+1)^k\) terms and the
      alternating sign;
  (c) the two regroupings: the \(2^k\) term types indexed by which variables were left
      outside, and the split into the all-residue term \((-1)^k \sum_{v}\) over
      assignments \(v \colon \{1,\dots,k\} \to \{1,\dots,N\}\) plus a remainder every term
      of which leaves at least one variable on the outer circle.

The integrand is
\[
  G(t_1,\dots,t_k) = \Delta(t)^2 \prod_a t_a^{-m} F(t_a), \qquad
  F(t) = P(t) \prod_{i=1}^{N} (1 - t/\zeta_i)^{-1},
\]
with \(P\) a polynomial, so its only poles in each variable are the origin (inside
\(|t| = \rho\), untouched) and the \(\zeta_i\) (inside the annulus).  Expanding
\(\Delta(t)^2\) into monomials makes every \(k\)-fold torus integral a finite sum of
products of one-variable contour integrals, which are evaluated by the trapezoidal rule on
the circle --- spectrally accurate for an analytic periodic integrand, and exact to working
precision at the point counts used here.

The numerator \(P\) is what keeps the test non-degenerate, and its degree is not free.
Without it, \(t^d F(t) \sim C t^{d-m-N}\) at infinity carries no \(t^{-1}\) term whenever
\(d < m + N - 1\), so its residue at infinity vanishes and with it every integral over the
outer circle: all the terms that leave a variable outside would be zero, and the check
would never exercise the minus signs it exists to test.  Taking \(\deg P \ge m + N - 1\)
makes the outer integrals nonzero while \(m > \deg_{\max} \Delta^2\) keeps the residue at
the origin, hence the left-hand side, nonzero too.  The negative control at the end asserts
both.
"""

import itertools

import mpmath as mp

mp.mp.dps = 40

TOL = mp.mpf(10) ** (-25)

# Geometry: rho < |zeta_i| < R, and the small circles of radius eps about the zeta_i are
# pairwise disjoint, miss the origin, and stay strictly inside the annulus.
RHO = mp.mpf(1)
R_OUT = mp.mpf(4)
EPS = mp.mpf(3) / 10
ZETA = [mp.mpc(2, 0), mp.mpc(-5, 0) / 2, mp.mpc(0, 3)]

# Pole order at the origin, standing in for t^{-n-k}: strictly above the top degree of
# Delta^2, which is k(k-1) = 6 at the largest rank tested.
M_POLE = 7
# Numerator degree, at least M_POLE + len(ZETA) - 1, so no outer integral degenerates.
P_COEFFS = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23]

NPTS = 1200


def check_geometry():
    for z in ZETA:
        assert RHO < abs(z) < R_OUT, f"zeta {z} not in the annulus"
        assert abs(z) - EPS > RHO, f"small circle at {z} meets the inner circle"
        assert abs(z) + EPS < R_OUT, f"small circle at {z} meets the outer circle"
        assert abs(numerator(z)) > mp.mpf(10) ** (-6), f"P vanishes at {z}: pole canceled"
    for z, w in itertools.combinations(ZETA, 2):
        assert abs(z - w) > 2 * EPS, f"small circles at {z} and {w} overlap"
    assert len(P_COEFFS) - 1 >= M_POLE + len(ZETA) - 1, "numerator too small: outer terms vanish"


def contour(g, centre, radius, npts=NPTS):
    r"""\(\oint_{C(center, radius)} g(t)\,dt\) by the trapezoidal rule in the angle."""
    total = mp.mpc(0)
    h = 2 * mp.pi / npts
    for j in range(npts):
        e = mp.expj(j * h)
        total += g(centre + radius * e) * mp.mpc(0, 1) * radius * e
    return total * h


def numerator(t):
    r"""\(P(t)\), by Horner."""
    out = mp.mpc(0)
    for c in reversed(P_COEFFS):
        out = out * t + c
    return out


def symbol(t):
    r"""\(F(t) = P(t) \prod_i (1 - t/\zeta_i)^{-1}\): simple poles at the marked points."""
    out = numerator(t)
    for z in ZETA:
        out /= 1 - t / z
    return out


def weight(t):
    r"""The one-variable factor \(t^{-m} F(t)\) of the Andreief integrand."""
    return symbol(t) / t**M_POLE


_ONE_VARIABLE = {}


def one_variable(degree, centre, radius):
    r"""\(\oint_{C(center, radius)} t^{degree} \, t^{-m} F(t)\,dt\), memoized.

    Only five contours occur across the whole expansion --- the inner circle, the outer
    circle, and one small circle per marked point --- so caching on the contour collapses
    the work from one integral per selection to one per (degree, contour) pair.
    """
    key = (degree, mp.nstr(centre, 30), mp.nstr(radius, 30))
    if key not in _ONE_VARIABLE:
        _ONE_VARIABLE[key] = contour(lambda t: t**degree * weight(t), centre, radius)
    return _ONE_VARIABLE[key]


def vandermonde_squared(k):
    r"""\(\Delta(t)^2 = \prod_{a<b}(t_a - t_b)^2\) as {exponent tuple: coefficient}."""
    poly = {tuple([0] * k): 1}
    for a in range(k):
        for b in range(a + 1, k):
            for _ in range(2):
                new = {}
                for exps, coeff in poly.items():
                    hi = list(exps)
                    hi[a] += 1
                    new[tuple(hi)] = new.get(tuple(hi), 0) + coeff
                    lo = list(exps)
                    lo[b] += 1
                    new[tuple(lo)] = new.get(tuple(lo), 0) - coeff
                poly = new
    return {e: c for e, c in poly.items() if c != 0}


def torus_integral(poly, centres, radii):
    r"""\(\oint\cdots\oint G\) over the torus with the given centers and radii.

    `poly` is \(\Delta(t)^2\) in monomials, so the integral separates variable by variable.
    """
    k = len(centres)
    total = mp.mpc(0)
    for exps, coeff in poly.items():
        term = mp.mpc(coeff)
        for a in range(k):
            term *= one_variable(exps[a], centres[a], radii[a])
        total += term
    return total


def selection_config(sel):
    """Centers and radii of the contour a selection puts each variable on."""
    centres = [mp.mpc(0) if s is None else ZETA[s] for s in sel]
    radii = [R_OUT if s is None else EPS for s in sel]
    return centres, radii


def selection_sign(sel):
    return (-1) ** sum(1 for s in sel if s is not None)


def selections(k):
    return list(itertools.product([None] + list(range(len(ZETA))), repeat=k))


def close(a, b, scale):
    return abs(a - b) <= TOL * max(mp.mpf(1), abs(scale))


def check_one_variable_primitive():
    """(a) The deformation in one variable, in the orientation the induction consumes."""
    poly = vandermonde_squared(1)
    inner = torus_integral(poly, [mp.mpc(0)], [RHO])
    outer = torus_integral(poly, [mp.mpc(0)], [R_OUT])
    residues = sum(
        (torus_integral(poly, [z], [EPS]) for z in ZETA), mp.mpc(0)
    )
    assert close(inner, outer - residues, outer), (
        f"one-variable deformation failed: {inner} vs {outer - residues}"
    )
    print(f"  one variable: |inner - (outer - residues)| = {abs(inner - (outer - residues))}")


def check_step_at_mixed_configuration(k=3, coord=1):
    """(a) The same step with the other variables already moved off the origin.

    The deformation in variable `coord` must not depend on where the remaining contours
    sit.  This is the independence the simultaneous expansion rests on, and it holds
    because the Vandermonde factor is in the numerator: the integrand has no pole at
    t_a = t_b to cross.
    """
    poly = vandermonde_squared(k)
    # variable 0 already on a small circle about a root, variable 2 already pushed out
    base_centres = [ZETA[0], mp.mpc(0), mp.mpc(0)]
    base_radii = [EPS, RHO, R_OUT]

    def with_coord(centre, radius):
        c = list(base_centres)
        r = list(base_radii)
        c[coord] = centre
        r[coord] = radius
        return torus_integral(poly, c, r)

    inner = with_coord(mp.mpc(0), RHO)
    outer = with_coord(mp.mpc(0), R_OUT)
    residues = sum((with_coord(z, EPS) for z in ZETA), mp.mpc(0))
    assert close(inner, outer - residues, outer), (
        f"mixed-configuration step failed: {inner} vs {outer - residues}"
    )
    print(
        f"  mixed configuration, k={k}: "
        f"|inner - (outer - residues)| = {abs(inner - (outer - residues))}"
    )


def expansion_terms(k):
    """Every term of the expansion, keyed by selection."""
    poly = vandermonde_squared(k)
    return {sel: torus_integral(poly, *selection_config(sel)) for sel in selections(k)}


def check_expansion(k):
    """(b) The full expansion, its term count and its sign pattern."""
    poly = vandermonde_squared(k)
    lhs = torus_integral(poly, [mp.mpc(0)] * k, [RHO] * k)
    terms = expansion_terms(k)
    assert len(terms) == (len(ZETA) + 1) ** k, "wrong number of terms"
    rhs = sum((selection_sign(s) * v for s, v in terms.items()), mp.mpc(0))
    assert close(lhs, rhs, lhs), f"expansion failed at k={k}: {lhs} vs {rhs}"
    print(f"  k={k}: {len(terms)} terms, |lhs - rhs| = {abs(lhs - rhs)}")
    return terms, lhs


def check_two_written_out(terms, lhs):
    """(b) The k=2 case in the four-type form the Lean statement displays."""
    both_out = terms[(None, None)]
    first_res = sum((terms[(i, None)] for i in range(len(ZETA))), mp.mpc(0))
    second_res = sum((terms[(None, i)] for i in range(len(ZETA))), mp.mpc(0))
    all_res = sum(
        (terms[(i, j)] for i in range(len(ZETA)) for j in range(len(ZETA))), mp.mpc(0)
    )
    rhs = both_out - first_res - second_res + all_res
    assert close(lhs, rhs, lhs), f"k=2 four-type form failed: {lhs} vs {rhs}"
    print(f"  k=2 four types: |lhs - rhs| = {abs(lhs - rhs)}")


def check_bool_grouping(k, terms, lhs):
    """(c) The 2^k term types, indexed by which variables took a residue."""
    groups = {}
    for sel, value in terms.items():
        key = tuple(s is not None for s in sel)
        groups.setdefault(key, mp.mpc(0))
        groups[key] += selection_sign(sel) * value
    assert len(groups) == 2**k, f"expected {2 ** k} types, got {len(groups)}"
    rhs = sum(groups.values(), mp.mpc(0))
    assert close(lhs, rhs, lhs), f"bool grouping failed at k={k}: {lhs} vs {rhs}"
    print(f"  k={k}: {len(groups)} term types, |lhs - rhs| = {abs(lhs - rhs)}")


def check_split(k, terms, lhs):
    """(c) All-residue term plus a remainder that always leaves a variable outside."""
    n = len(ZETA)
    assignments = [s for s in terms if all(x is not None for x in s)]
    assert len(assignments) == n**k, "wrong number of all-residue selections"
    for s in assignments:
        assert selection_sign(s) == (-1) ** k, "all-residue sign is not (-1)^k"
    head = (-1) ** k * sum((terms[s] for s in assignments), mp.mpc(0))
    rest = [s for s in terms if any(x is None for x in s)]
    for s in rest:
        assert any(x is None for x in s), "remainder term has no outer variable"
    tail = sum((selection_sign(s) * terms[s] for s in rest), mp.mpc(0))
    assert close(lhs, head + tail, lhs), f"split failed at k={k}: {lhs} vs {head + tail}"
    print(
        f"  k={k}: all-residue term over {len(assignments)} assignments, "
        f"{len(rest)} remainder terms, |lhs - (head + tail)| = {abs(lhs - head - tail)}"
    )


def repeats_a_root(sel):
    """Does the selection send two variables to the same marked point?"""
    taken = [s for s in sel if s is not None]
    return len(taken) != len(set(taken))


def check_repeated_root_terms_vanish(k, terms):
    r"""Terms that send two variables to one root are zero.

    Each \(\zeta_i\) is a simple pole, so a variable placed on the small circle about it is
    evaluated at \(\zeta_i\); two variables on the same circle therefore evaluate
    \(\Delta(t)^2\) on the diagonal, where its factor \((t_a - t_b)^2\) vanishes.  This is
    the analytic content of `Deformation.vandermondeProd_comp_eq_zero_of_not_injective`,
    and it is why the all-residue head of the split is supported on injective assignments.
    """
    scale = max(abs(v) for v in terms.values())
    degenerate = [s for s in terms if repeats_a_root(s)]
    assert degenerate, "no degenerate selections at this rank: nothing tested"
    worst = max(abs(terms[s]) for s in degenerate)
    assert worst <= TOL * scale, f"a repeated-root term is nonzero: {worst}"
    survivors = [s for s in terms if all(x is not None for x in s) and not repeats_a_root(s)]
    print(
        f"  k={k}: {len(degenerate)} repeated-root terms, max |term| = {mp.nstr(worst, 6)} "
        f"against scale {mp.nstr(scale, 6)}; "
        f"{len(survivors)} injective assignments survive in the head"
    )


def check_signs_are_load_bearing(k, terms, lhs):
    """Negative control: the sign pattern is what makes the identity hold.

    Every term type contributes, every nondegenerate term is far from zero, and the
    alternating sign cannot be replaced by a constant one --- so the checks above are not
    passing on an integrand that makes them vacuous.
    """
    floor = mp.mpf(10) ** (-6)
    assert abs(lhs) > floor, f"the left-hand side is numerically zero: {abs(lhs)}"
    # Every one of the 2^k term types must contribute, or some sign goes untested.
    for key in itertools.product([False, True], repeat=k):
        group = [s for s in terms if tuple(x is not None for x in s) == key]
        mass = sum((abs(terms[s]) for s in group), mp.mpf(0))
        assert mass > floor, f"term type {key} is numerically zero: {mass}"
    smallest = min(abs(terms[s]) for s in terms if not repeats_a_root(s))
    assert smallest > floor, f"a nondegenerate term is numerically zero: {smallest}"
    unsigned = sum((v for v in terms.values()), mp.mpc(0))
    assert not close(lhs, unsigned, lhs), "all-plus signs also work: the check is vacuous"
    flipped = dict(terms)
    worst = max(terms, key=lambda s: abs(terms[s]))
    flipped[worst] = -flipped[worst]
    perturbed = sum((selection_sign(s) * v for s, v in flipped.items()), mp.mpc(0))
    assert not close(lhs, perturbed, lhs), "flipping a term changes nothing: the check is vacuous"
    print(
        f"  k={k}: all {2 ** k} term types nonzero, smallest |term| = {mp.nstr(smallest, 6)}, "
        f"|lhs| = {mp.nstr(abs(lhs), 6)}, "
        f"all-plus residual = {mp.nstr(abs(lhs - unsigned), 6)}, "
        f"one-flip residual = {mp.nstr(abs(lhs - perturbed), 6)}"
    )


def main():
    check_geometry()
    print(f"rho = {RHO}, R = {R_OUT}, eps = {EPS}, roots = {[str(z) for z in ZETA]}")

    print("(a) one-variable deformation, in the orientation the induction consumes")
    check_one_variable_primitive()
    check_step_at_mixed_configuration()

    print("(b) the full expansion")
    terms2, lhs2 = check_expansion(2)
    check_two_written_out(terms2, lhs2)
    terms3, lhs3 = check_expansion(3)

    print("(c) the two regroupings")
    check_bool_grouping(2, terms2, lhs2)
    check_bool_grouping(3, terms3, lhs3)
    check_split(2, terms2, lhs2)
    check_split(3, terms3, lhs3)

    print("(d) repeated roots kill a term")
    check_repeated_root_terms_vanish(2, terms2)
    check_repeated_root_terms_vanish(3, terms3)

    print("(e) negative control")
    check_signs_are_load_bearing(2, terms2, lhs2)
    check_signs_are_load_bearing(3, terms3, lhs3)

    print("PASS verify_lean_deform_expansion")


if __name__ == "__main__":
    main()
