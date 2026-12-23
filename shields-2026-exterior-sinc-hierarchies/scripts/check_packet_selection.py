"""Independent check of the packet's residue selection, without distinctness.

`ExtSinc.PacketSelection` proves, for every `V` differentiable at `alpha`, every nonzero
`alpha, beta` and every integer `e`,

    [a,b](V z^e) * [a,b](V z^{e+2}) - [a,b](V z^{e+1})^2  =  - V(a) V(b) a^e b^e,

where `[a,b]f` is the first divided difference (`dslope`), the derivative when `a = b`.  This is
`ClusterResidue.permPairSum_residue`'s `Delta(a)^2 prod b_i a_i^e` at a packet, written so that
**nothing divides by `a - b`** -- which is what makes it survive the collision that
`thm:exterior-cluster` (iii) has to pass through.

Four things are checked, and they fail in different ways.

1. **Off the diagonal**, on weights with no symmetry and on both signs of `e` -- the paper's own
   exponent is `e = -n-k`, so negative `e` is the case that matters and it is included.  A wrong
   power or a wrong sign in the identity shows immediately here.

2. **On the diagonal**, where the divided differences are derivatives.  This is the case a proof
   by continuity would leave unexamined, and the one the Lean proof handles separately: the
   identity there rests on `(e+2) + e - 2(e+1) = 0` killing the `V'V` term and
   `e(e+2) - (e+1)^2 = -1` producing the `-V^2`.  **Both coefficient sums are checked directly**,
   so a failure would say which cancellation broke.

3. **The approach to the collision is continuous and the limit is the diagonal value**, checked
   by shrinking `b - a` through five halvings: the determinant stays bounded (it is not a `0/0`
   that happens to cancel numerically) and converges to `-V(a)^2 a^{2e}` at the linear rate the
   identity predicts.

4. **Three slots at one packet contribute nothing.**  The sequence `m -> [a,b](V z^m)` spans
   only two dimensions, so its Hankel matrix has rank at most two and every `3x3` minor
   vanishes -- the collision-safe form of "a repeated pole is annihilated".  Checked with the
   nodes merged as well as separated, and paired with the check that the `2x2` minor is *never*
   zero, so the rank is exactly two: without that, the vanishing would be a degeneracy of the
   whole table rather than a statement about three slots.

5. **Consistency with the distinct-node formula.**  For `a != b` the residue form is
   `Delta^2 prod b_i a_i^e` with `b_i = V(a_i)/(a_i - a_j)`; that expression is computed
   independently and matched, confirming the collision-safe statement is the *same* quantity and
   not merely some other finite one.
"""

import mpmath as mp

mp.mp.dps = 30


def weights():
    """Weights with no symmetry, and their derivatives in closed form."""
    return [
        ("V(z) = 2 + 3z - z^2",
         lambda z: 2 + 3 * z - z ** 2,
         lambda z: 3 - 2 * z),
        ("V(z) = exp(z)/(1+z)",
         lambda z: mp.e ** z / (1 + z),
         lambda z: mp.e ** z / (1 + z) - mp.e ** z / (1 + z) ** 2),
        ("V(z) = 1/(z - 5) + 2z",
         lambda z: 1 / (z - 5) + 2 * z,
         lambda z: -1 / (z - 5) ** 2 + 2),
    ]


def dslope(V, Vp, a, b, m):
    """[a,b](V z^m): the difference quotient, or the derivative when a == b."""
    if a == b:
        return Vp(a) * a ** m + m * V(a) * a ** (m - 1)
    return (V(a) * a ** m - V(b) * b ** m) / (a - b)


def determinant(V, Vp, a, b, e):
    return (dslope(V, Vp, a, b, e) * dslope(V, Vp, a, b, e + 2)
            - dslope(V, Vp, a, b, e + 1) ** 2)


def target(V, a, b, e):
    return -(V(a) * V(b) * a ** e * b ** e)


def check_off_diagonal(exps=(-8, -3, -1, 0, 1, 4)):
    """Point 1."""
    pairs = [(mp.mpc(2, 1), mp.mpc(-1, mp.mpf(1) / 2)),
             (mp.mpc(mp.mpf(1) / 3, 0), mp.mpc(0, 2)),
             (mp.mpc(-3, -1), mp.mpc(mp.mpf(7) / 4, mp.mpf(1) / 5))]
    worst = mp.mpf(0)
    n = 0
    for name, V, Vp in weights():
        for a, b in pairs:
            for e in exps:
                lhs = determinant(V, Vp, a, b, e)
                rhs = target(V, a, b, e)
                scale = max(mp.mpf(1), abs(rhs))
                worst = max(worst, abs(lhs - rhs) / scale)
                n += 1
                assert abs(lhs - rhs) < mp.mpf(10) ** (-20) * scale, (
                    f"{name}: off the diagonal at a={a}, b={b}, e={e} the determinant is "
                    f"{mp.nstr(lhs, 12)}, not {mp.nstr(rhs, 12)}")
    return worst, n


def check_on_diagonal(exps=(-8, -3, -1, 0, 1, 4)):
    """Point 2, plus the two coefficient identities the diagonal case rests on."""
    for e in exps:
        c1 = (e + 2) + e - 2 * (e + 1)
        c2 = e * (e + 2) - (e + 1) ** 2
        assert c1 == 0, f"e={e}: the V'V coefficient is {c1}, not 0"
        assert c2 == -1, f"e={e}: the V^2 coefficient is {c2}, not -1"
    worst = mp.mpf(0)
    n = 0
    pts = [mp.mpc(2, 1), mp.mpc(-1, mp.mpf(1) / 2), mp.mpc(mp.mpf(1) / 3, -2)]
    for name, V, Vp in weights():
        for a in pts:
            for e in exps:
                lhs = determinant(V, Vp, a, a, e)
                rhs = -(V(a) ** 2 * a ** (2 * e))
                scale = max(mp.mpf(1), abs(rhs))
                worst = max(worst, abs(lhs - rhs) / scale)
                n += 1
                assert abs(lhs - rhs) < mp.mpf(10) ** (-20) * scale, (
                    f"{name}: on the diagonal at a={a}, e={e} the determinant is "
                    f"{mp.nstr(lhs, 12)}, not {mp.nstr(rhs, 12)}")
    return worst, n


def check_collision_limit(e=-5):
    """Point 3: the determinant stays bounded and reaches the diagonal value."""
    rows = []
    for name, V, Vp in weights():
        a = mp.mpc(2, 1)
        diag = -(V(a) ** 2 * a ** (2 * e))
        errs = []
        vals = []
        for k in range(1, 6):
            d = mp.mpf(1) / 2 ** k
            b = a + d
            val = determinant(V, Vp, a, b, e)
            vals.append(val)
            errs.append(abs(val - diag))
        # bounded: no blow-up as the nodes merge
        assert max(abs(v) for v in vals) < 10 * max(mp.mpf(1), abs(diag)), (
            f"{name}: the determinant blew up as the nodes merged, reaching "
            f"{mp.nstr(max(abs(v) for v in vals), 8)} against the diagonal value "
            f"{mp.nstr(abs(diag), 8)}")
        # and converges linearly in the separation
        for e1, e2 in zip(errs, errs[1:]):
            ratio = e1 / e2 if e2 > 0 else mp.inf
            assert 1.5 < ratio < 3.0, (
                f"{name}: halving the separation cut the gap by {mp.nstr(ratio, 6)}, not the ~2 "
                f"a linear approach predicts")
        rows.append((name, diag, vals[-1], errs[-1]))
    return rows


def check_against_residue_form(exps=(-6, -1, 3)):
    """Point 5: for distinct nodes this is Delta^2 prod b_i a_i^e, computed independently."""
    worst = mp.mpf(0)
    pairs = [(mp.mpc(2, 1), mp.mpc(-1, mp.mpf(1) / 2)),
             (mp.mpc(mp.mpf(1) / 3, 0), mp.mpc(0, 2))]
    for name, V, Vp in weights():
        for a, b in pairs:
            for e in exps:
                lhs = determinant(V, Vp, a, b, e)
                # the residue at a of V(z)z^m/((z-a)(z-b)) is V(a)a^m/(a-b)
                ba = V(a) / (a - b)
                bb = V(b) / (b - a)
                delta2 = (a - b) ** 2
                rhs = delta2 * ba * bb * a ** e * b ** e
                scale = max(mp.mpf(1), abs(rhs))
                worst = max(worst, abs(lhs - rhs) / scale)
                assert abs(lhs - rhs) < mp.mpf(10) ** (-20) * scale, (
                    f"{name}: the determinant {mp.nstr(lhs, 12)} is not the residue form "
                    f"{mp.nstr(rhs, 12)} at a={a}, b={b}, e={e}")
    return worst


def det3(V, Vp, a, b, e):
    """The 3x3 Hankel determinant of the packet's divided differences."""
    D = [dslope(V, Vp, a, b, e + k) for k in range(5)]
    return (D[0] * (D[2] * D[4] - D[3] ** 2)
            - D[1] * (D[1] * D[4] - D[3] * D[2])
            + D[2] * (D[1] * D[3] - D[2] ** 2))


def check_annihilation(exps=(-8, -3, -1, 0, 1, 4)):
    """Point 4: three slots at one packet contribute nothing, and exactly three.

    The sequence `m -> [a,b](V z^m)` lies in a two-dimensional space -- spanned by `a^m, b^m`
    off the diagonal and by `a^m, m a^m` on it -- so its Hankel matrix has rank at most two and
    every 3x3 minor vanishes.  The rank is *exactly* two, which is why two slots survive: the
    2x2 minor is checked to be nonzero, so the vanishing is a statement about three slots and
    not a degeneracy of the whole table."""
    pairs = [(mp.mpc(2, 1), mp.mpc(-1, mp.mpf(1) / 2)),
             (mp.mpc(mp.mpf(1) / 3, 0), mp.mpc(0, 2)),
             (mp.mpc(-3, -1), mp.mpc(-3, -1))]            # the last pair is merged
    worst = mp.mpf(0)
    smallest2 = mp.inf
    n = 0
    for name, V, Vp in weights():
        for a, b in pairs:
            for e in exps:
                d3 = det3(V, Vp, a, b, e)
                scale = max(mp.mpf(1), abs(dslope(V, Vp, a, b, e)) ** 3)
                assert abs(d3) < mp.mpf(10) ** (-18) * scale, (
                    f"{name}: the 3x3 Hankel determinant is {mp.nstr(d3, 10)}, not 0, at "
                    f"a={a}, b={b}, e={e}")
                worst = max(worst, abs(d3) / scale)
                smallest2 = min(smallest2, abs(determinant(V, Vp, a, b, e)))
                n += 1
    # The smallest 2x2 minor is small only because `a^e b^e` is, at `e = -8` with |a|,|b| > 1;
    # what matters is that it is never zero, so the rank is two rather than less.
    assert smallest2 > mp.mpf(10) ** (-20), (
        f"the 2x2 minor came out {mp.nstr(smallest2, 8)}, so the table would have rank below "
        f"two and the vanishing above would say nothing about three slots specifically")
    return worst, smallest2, n


def main():
    w1, n1 = check_off_diagonal()
    print(f"off the diagonal: {n1} cases, worst relative error {mp.nstr(w1, 6)} "
          f"(including e < 0, which is the paper's e = -n-k)")

    w2, n2 = check_on_diagonal()
    print(f"on the diagonal: the coefficient identities (e+2)+e-2(e+1) = 0 and "
          f"e(e+2)-(e+1)^2 = -1 hold exactly; {n2} numeric cases, worst relative error "
          f"{mp.nstr(w2, 6)}")

    rows = check_collision_limit()
    for name, diag, val, err in rows:
        print(f"  collision limit [{name}]: at separation 1/32 the determinant is "
              f"{mp.nstr(val, 12)}, approaching {mp.nstr(diag, 12)} (gap {mp.nstr(err, 4)})")

    wa, s2, na = check_annihilation()
    print(f"annihilation: the 3x3 Hankel determinant vanishes in {na} cases (merged nodes "
          f"included), worst {mp.nstr(wa, 6)}; and the 2x2 minor never does, smallest "
          f"{mp.nstr(s2, 6)}, so the rank is exactly two")

    w4 = check_against_residue_form()
    print(f"consistency with Delta^2 prod b_i a_i^e for distinct nodes: worst relative error "
          f"{mp.nstr(w4, 6)}")

    print("PASS check_packet_selection")


if __name__ == "__main__":
    main()
