r"""Interlacing of the column set (mixCols \ {0}) u {t} against mixRows for legal case (d) marks.

Rows: 2r+Bp, r+(Bm u Bp), Bm u Bp with Bp = X_J n [1,v], Bm = X_J n (v,r).
Columns: mixCols = 2r+Cs, r+(Cm u Cs), Cm u Cs with Cs = {s} u (Y_J n [0,v] \ {s,t}), Cm = Y_J n (v,r).
Checks |cols| = |rows| and #{c >= theta} <= #{x >= theta} for every theta, for the set C0 = (mixCols \ {0}) u {t},
and for mixCols itself.
"""
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

CELLS = 9


def sets(J, mk):
    r, v = mk.period, mk.width
    s, t = phases(mk)
    X, Y = betas(J)
    Bp = {x for x in X if 1 <= x <= v}
    Bm = {x for x in X if v < x < r}
    Cm = {y for y in Y if v < y < r}
    Cs = {s} | {y for y in Y if 0 <= y <= v and y not in (s, t)}
    B = Bm | Bp
    C = Cm | Cs
    rows = {2 * r + b for b in Bp} | {r + b for b in B} | B
    cols = {2 * r + c for c in Cs} | {r + c for c in C} | C
    return r, v, s, t, rows, cols


def interlaces(rows, cols):
    if len(rows) != len(cols):
        return False
    return all(sum(1 for c in cols if c >= th) <= sum(1 for x in rows if x >= th)
               for th in range(-1, max(rows | cols) + 2))


def main():
    n = okc = ok0 = 0
    bad = []
    for J in diagrams(CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'd' or not legal(mk) or not mk.lower:
                continue
            r, v, s, t, rows, cols = sets(J, mk)
            if t == 0:
                continue
            n += 1
            okc += interlaces(rows, cols)
            c0 = (cols - {0}) | {t}
            g = interlaces(rows, c0)
            ok0 += g
            if not g and len(bad) < 3:
                bad.append((sorted(J), r, v, s, t, sorted(rows), sorted(cols)))
    print(f'case (d) legal marks {n}: mixCols interlaces {okc}; C0 interlaces {ok0}', bad)
    assert n > 0 and okc == n and ok0 == n


if __name__ == '__main__':
    main()
