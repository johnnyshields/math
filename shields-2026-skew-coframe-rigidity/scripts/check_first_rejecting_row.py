r"""Paper section `sec:periodic-exchange` (Periodic refinements of coframe exchange).

Check `sc:first-rejecting-row` by computing the ordinary strict replacements
as whole minors and independently computing the inclusive coframe quotient.
The same coequal pair checks both cuts in `sc:coequal-cut-window`.
"""

from math import gcd

import sympy as sp

from _coframes import clock, coefficient, connected, corner, determinant, letter, right_coframe, rotate, zero


def strict_replacement(board, a, u):
    rows, cols = board
    source = rows[0] - u
    if source not in rows:
        return sp.S.Zero
    # Keep the replaced row in place, so the determinant carries the sign.
    return determinant((tuple(a if x == source else x for x in rows), cols), unit=1)


def check_first_rejecting_row():
    source = ((5, 2), (2, 0))
    target = rotate(source)
    span = source[0][0]
    assert target != source and connected(source) and connected(target)
    whole = determinant(source, unit=1)
    assert whole == determinant(target, unit=1)
    kappa = corner(source, unit=1)
    assert kappa == corner(target, unit=1) != 0
    top = letter(span)
    graph_top = -whole.subs(top, 0) / kappa

    u_source, u_target = (right_coframe(board, unit=1) for board in (source, target))
    beta = [sp.S.One]
    for j in range(1, span + 1):
        beta.append(coefficient(u_target, j) - sum(
            beta[j - i] * coefficient(u_source, i) for i in range(1, j + 1)
        ))
    support = [j for j in range(1, span + 1) if not zero(beta[j])]
    assert support == [2, 3, 4, 5]
    assert gcd(*support) == 1
    changed = (set(source[0]) ^ set(target[0])) | (set(source[1]) ^ set(target[1]))
    cuts = [k for k in range(span) if all(
        sum(y <= k for y in cols) - sum(x <= k for x in rows) == 1
        for rows, cols in (source, target)
    )]
    q = support[0]
    assert max(k for k in cuts if k < min(changed)) == q - 1
    assert min(k for k in cuts if k >= max(changed)) == span - q
    assert 1 <= q <= min(changed) <= max(changed) <= span - q

    for board, coframe in ((source, u_source), (target, u_target)):
        x, y = board
        numerator = (clock(span, unit=1) * coframe).subs(top, graph_top)
        assert {j for j in range(span + 1) if not zero(coefficient(coframe, j))} == set(y)
        assert {j for j in range(span + 1) if not zero(coefficient(numerator, j))} == (
            set(range(span + 1)) - set(x)
        )

    # An unsaturated set preserves the board's height and area, not equality.
    erased = tuple(tuple(j for j in flags if j != 2) for flags in source)
    assert connected(erased) and erased[0][0] == span
    assert all(
        sum(y <= k for y in source[1]) - sum(x <= k for x in source[0])
        == sum(y <= k for y in erased[1]) - sum(x <= k for x in erased[0])
        for k in range(span + 1)
    )
    assert not zero(determinant(erased, unit=1) - whole)

    t_var = sp.Symbol("T")
    rows = [sum((strict_replacement(target, a, t - a)
                 - strict_replacement(source, a, t - a)) * t_var**a
                for a in range(t + 1)) for t in range(span)]
    # The first nonzero row is accepted by period 2; the next row rejects it.
    assert not zero(rows[2])
    for d, expected_index in ((2, 3), (3, 2)):
        remainders = [sp.rem(row, t_var**d - 1, t_var) for row in rows]
        first = next(t for t, row in enumerate(remainders) if not zero(row))
        assert first == expected_index == next(j for j in support if j % d)
        v = first % d
        c_d = sp.expand(remainders[first]).coeff(t_var, v)
        assert not zero(c_d)
        assert zero(remainders[first] - c_d * (t_var**v - 1))
        assert zero(c_d.subs(top, graph_top) - kappa * beta[first])
        assert gcd(d, first) == 1
    assert all(zero(sp.rem(row, t_var - 1, t_var)) for row in rows)

    # Stretch both flag lists; substituting h_j -> h_(2j) preserves equality.
    # The independent strict-row gcd must now retain a nontrivial period.
    a, b = (tuple(tuple(2 * j for j in flags) for flags in board) for board in (source, target))
    assert connected(a) and connected(b) and determinant(a, unit=1) == determinant(b, unit=1)
    strict_rows = [sum((strict_replacement(b, j, t - j)
                       - strict_replacement(a, j, t - j)) * t_var**j
                       for j in range(t + 1)) for t in range(2 * span)]
    field = sp.QQ.frac_field(*(letter(i) for i in range(1, 2 * span + 1)))
    common = sp.Poly(0, t_var, domain=field)
    for row in strict_rows:
        common = common.gcd(sp.Poly(row, t_var, domain=field))
    assert common.monic().as_expr() == t_var**2 - 1
    print("PASS: cut window, graph supports, arbitrary erasure, strict-row gcd and first rejections")


if __name__ == "__main__":
    check_first_rejecting_row()
    print("ALL PASS")
