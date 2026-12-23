r"""Flag data behind `RotSameData` / `RotTransport` at actual endpoint landings (ph:gradient).

`RotTransport L s t r B0 C0 beta` is a ring homomorphism from the coordinate field of the half-turn
landing `L.rotate` to that of `L` carrying the returned coordinates, the phase coordinate and the
row record; the only producer in the tree, `rotTransport_of_selfData`, uses the bijection of the
coordinate index sets induced by `SelfData` (betaX J* = betaX J, betaY J* = betaY J, s + t = v).
The coordinate index sets of the chart of `L` are the available rows (missing rows of J in (v, N)),
the available columns (columns of J in (v, N)), and the low positions.  With X_{J*} = N - Y_J and
Y_{J*} = N - X_J, the script classifies the actual landings of `check_landing_low_equation.py`
(E = V o_mu J, U = V' o_mu J, ordinary mark with contacts (v, 0), equal-parent upper marks of one
width 0 < w < v) into half-turn pairs (V' a translate of V*) and non-half pairs, and for each
class counts how many have: (self) X_J = N - Y_J, i.e. `SelfData`; (window) the same on the open
window (v, N), which is all that the numerator and denominator outside index sets see.
"""
import random
import sys

from _gluing_common import compose, empty_mark, intersection_mark, legal, normalize, rotate, schur, span
from check_activation_current import ROW2, diagrams
from check_two_copy_flags import betas, phases

OUTER = int(sys.argv[1]) if len(sys.argv) > 1 else 5
INNER = int(sys.argv[2]) if len(sys.argv) > 2 else 6


def marks(E):
    yield empty_mark(E)
    for cell in E:
        try:
            yield intersection_mark(E, cell)
        except AssertionError:
            continue


def main():
    classes = {}
    for V in diagrams(OUTER):
        if span(V) >= 3:
            classes.setdefault(schur(V), []).append(V)
    pairs = [(vs[i], vs[j]) for vs in classes.values() for i in range(len(vs))
             for j in range(i + 1, len(vs)) if span(vs[i]) == span(vs[j])]
    tab = {}
    for V, V2 in pairs:
        half = normalize(V2) == normalize(rotate(V))
        for J in diagrams(INNER):
            X, Y = betas(J)
            N = X[0]
            for mu in marks(J):
                if mu.case != 'a' or not mu.lower or not legal(mu):
                    continue
                v = mu.width
                if phases(mu) != (v, 0):
                    continue
                E, U = compose(V, mu), compose(V2, mu)
                mE = [o for o in marks(E) if legal(o)]
                mU = [o for o in marks(U) if legal(o)]
                landing = any(0 < om.width < v and om.lower and om2.width == om.width and om2.lower
                              and schur(compose(ROW2, om)) == schur(compose(ROW2, om2))
                              for om in mE for om2 in mU)
                if not landing:
                    continue
                Xs, Ys = set(X), set(Y)
                self_ = Xs == {N - y for y in Ys}
                win = all((z in Xs) == ((N - z) in Ys) for z in range(v + 1, N))
                key = ('half' if half else 'non-half', 'self' if self_ else 'not-self',
                       'window' if win else 'not-window')
                tab[key] = tab.get(key, 0) + 1
    for k, c in sorted(tab.items()):
        print(k, c)
    assert tab


if __name__ == '__main__':
    main()
