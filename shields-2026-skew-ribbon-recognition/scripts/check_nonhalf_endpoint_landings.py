r"""Do the four non-half pairs with J_2 = 0 occur at an endpoint landing (ignoring minimality)?

`check_nonhalf_splice_counterexample.py` realizes the four pairs of `check_firstsplice_nonhalf.py`
as `LandingData` with the empty mark on a two-cell `J` (width 0).  An endpoint landing needs an
ordinary finer: a legal case-(a) mark mu of a connected J with a nonempty lower part, phases
(s, t) = (v, 0), v >= 2, and legal upper marks omega of E = V o_mu J and omega' of U = V' o_mu J of
one width 0 < w < v with equal whole parents (the landings of `check_landing_low_equation.py`).
This script searches J of at most CELLS cells for such landings on each of the four pairs, WITHOUT
imposing source-minimality of the chart (V, mu), and prints the number found per pair.  A pair with
count 0 has no endpoint landing even before minimality.  Optional argument: CELLS (default 5).
"""
import sys

from _gluing_common import compose, empty_mark, from_profile, intersection_mark, legal, schur
from check_activation_current import ROW2, diagrams
from check_two_copy_flags import betas, phases

CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 5
PAIRS = [
    (((2, 3, 2, 1), (0, 1, 0)), ((3, 2, 2, 1), (1, 0, 0))),
    (((1, 2, 1, 3, 2), (0, 0, 0, 0)), ((1, 3, 2, 1, 2), (0, 0, 0, 0))),
    (((2, 2, 3, 2, 1), (0, 0, 1, 0)), ((3, 2, 2, 2, 1), (1, 0, 0, 0))),
    (((2, 3, 3, 2, 1), (0, 1, 1, 0)), ((3, 3, 2, 2, 1), (1, 1, 0, 0))),
]


def marks(E):
    yield empty_mark(E)
    for cell in E:
        try:
            yield intersection_mark(E, cell)
        except AssertionError:
            continue


def main():
    Js = list(diagrams(CELLS))
    for a, b in PAIRS:
        V, V2 = from_profile(*a), from_profile(*b)
        finers = found = 0
        for J in Js:
            for mu in marks(J):
                if mu.case != 'a' or not mu.lower or not legal(mu):
                    continue
                v = mu.width
                if v < 2 or phases(mu) != (v, 0):
                    continue
                finers += 1
                E, U = compose(V, mu), compose(V2, mu)
                mE = [o for o in marks(E) if legal(o) and 0 < o.width < v and o.lower]
                mU = [o for o in marks(U) if legal(o) and 0 < o.width < v and o.lower]
                for om in mE:
                    for om2 in mU:
                        if om.width != om2.width:
                            continue
                        if schur(compose(ROW2, om)) == schur(compose(ROW2, om2)):
                            found += 1
        assert finers > 0, 'no ordinary finer (v, 0), v >= 2, in range'
        print(a, 'ordinary finers (v, 0), v >= 2:', finers, '; endpoint landings:', found, flush=True)


if __name__ == '__main__':
    main()
