r"""Nonvanishing of the mark cofactors `C_{sc}` and of the cap minor (rt:self-low-values).

Paper section `app:endpoints`, `rt:self-inner`, "The positive finer, intermediate width".

Statement tested.  For a positive case-(a) mark `mu` of `J` with phases `s`, `t` and marked part
`W` (`X_W = B+ u {s}`, `Y_W = C+ u {t}`), `p_{c,0} = C_{sc} / C_{st}` for `c` in `C+` (here the level-zero
chart value at a random `h`).  Reported: over all `c` in `C+`, how many level-zero values vanish,
and how many instances have a nonvanishing cap minor `JT(X_W \ {v}, Y_W \ {t})` when `s < v`.
A vanishing `p_{c,0}` at a pair reader with `Z_c != 0` would break the pole argument, since the
relation `C_{sc} X = A Z_c Y` then says nothing about `X`.
"""
import random
import sys

from check_self_inner_scalar import P, det_mod
from check_self_positive_records import chart
from check_two_copy_flags import betas, diagrams, marks, phases
from _gluing_common import rotated_mark

JCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
import os
ALL = bool(os.environ.get('ALL'))


def main():
    rng = random.Random(9)
    h = [1] + [rng.randrange(1, P) for _ in range(4000)]
    hh = lambda m: 0 if m < 0 else h[m]
    st = {'inst': 0, 'c_total': 0, 'c_zero': 0, 'cap_total': 0, 'cap_zero': 0}
    ex = []
    for J in diagrams(JCELLS):
        for mu in marks(J):
            if mu.case != 'a' or not mu.lower or (not ALL and rotated_mark(mu) != mu):
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            X, Y = betas(J)
            Bp = sorted(x for x in X if 1 <= x <= v)
            Cp = sorted(c for c in Y if 0 <= c <= v and c != t)
            if len(Bp) != len(Cp):
                continue
            Pz = chart(h, r, v, s, t, X, Y, 6)
            if Pz is None:
                continue
            st['inst'] += 1
            for c in Cp:
                st['c_total'] += 1
                if Pz.get(c, 0) == 0:
                    st['c_zero'] += 1
                    ex.append((sorted(J), r, v, s, t, c))
            if s < v:
                rows = sorted([x for x in Bp if x != v] + [s])
                cap = [[hh(b - c) for c in Cp] for b in rows]
                if len(rows) == len(Cp):
                    st['cap_total'] += 1
                    if det_mod(cap) == 0:
                        st['cap_zero'] += 1
    print(st)
    print(ex[:6])
    assert st['inst'] > 0 and st['c_zero'] == 0 and st['cap_zero'] == 0, (st, ex[:3])


if __name__ == '__main__':
    main()
