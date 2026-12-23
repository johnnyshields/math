r"""The flag lists of the column companion and the companion identity of a row mark.

Paper section `app:boundary`, rt:line-finer, `eq:rt:line-companion`, and the Lean modules
`Completion/LineRowProofsCol.lean`, `LineRowProofsIdent.lean`, `LineRowProofsComp.lean`.

For every connected skew diagram E with at most CELLS cells and every legal case (a) mark omega of
E that is a horizontal row mark (lower copy in one row; the empty mark included) and satisfies the
two extra flag conditions `1 <= w => X_E(Q) = 0 and Y_E(w) = 0` (no row flag at Q, no column flag
at w), with Q = S - w:

* the row companion Row_2 o_omega E has flags X_R = (Q + X) u (X \ {S}), Y_R = (Q + (Y \ {0})) u Y;
* the column companion Col_2 o_omega E has flags X_C = (Q + X) u X, Y_C = (Q + Y) u Y;
* it has 2m rows and the row companion 2m - 1 (m the rows of E);
* s_E^2 = h_w s_{F_R} + s_{F_C} as polynomials in the h's, exactly.

The control counts the row marks that violate an extra condition; on the tested diagrams there is
none, so the two conditions are not shown necessary here, only sufficient (the Lean statements
carry them as hypotheses and obtain them from the row-inflated profile).
"""
from _gluing_common import compose, empty_mark, intersection_mark, legal, span
from check_two_copy_flags import betas, diagrams

CELLS = 9
ROW2 = frozenset({(0, 0), (0, 1)})
COL2 = frozenset({(0, 0), (1, 0)})


def padd(a, b, sign=1):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + sign * c
        if out[m] == 0:
            del out[m]
    return out


def pmul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(sorted(m1 + m2))
            out[m] = out.get(m, 0) + c1 * c2
    return {m: c for m, c in out.items() if c}


def schur_poly(shape):
    from _gluing_common import schur
    return dict(schur(shape))


def marks(E):
    yield empty_mark(E)
    for cell in E:
        try:
            yield intersection_mark(E, cell)
        except AssertionError:
            continue


def main():
    good = bad = checked = nonextra = 0
    for E in diagrams(CELLS):
        X, Y = betas(E)
        S = span(E)
        m = len(X)
        for mk in marks(E):
            if not legal(mk) or mk.case != 'a':
                continue
            if len({i for i, _ in mk.lower}) > 1:
                continue
            w = mk.width
            Q = S - w
            extras = w == 0 or (Q not in X and w not in Y)
            XR = sorted([Q + x for x in X] + [x for x in X if x != S], reverse=True)
            YR = sorted([Q + y for y in Y if y != 0] + list(Y), reverse=True)
            XC = sorted([Q + x for x in X] + list(X), reverse=True)
            YC = sorted([Q + y for y in Y] + list(Y), reverse=True)
            FR = compose(ROW2, mk)
            FC = compose(COL2, mk)
            ok = betas(FR) == (XR, YR)
            if not ok:
                continue
            okC = betas(FC) == (XC, YC)
            if not extras:
                nonextra += 1
                bad += okC is False
                continue
            assert okC, (sorted(E), w)
            good += 1
            assert len({i for i, _ in FC}) == 2 * m
            assert len({i for i, _ in FR}) == 2 * m - 1
            hw = {(w,): 1} if w else {(): 1}
            lhs = pmul(schur_poly(E), schur_poly(E))
            rhs = padd(pmul(hw, schur_poly(FR)), schur_poly(FC))
            assert lhs == rhs, (sorted(E), w)
            checked += 1
    print(f'row marks satisfying the extras: {good}; companion identity checked: {checked}')
    print(f'row marks violating an extra condition: {nonextra}; of these the column flag formula '
          f'fails on {bad}')
    assert good > 20 and checked == good
    print('ALL PASS')


if __name__ == '__main__':
    main()
