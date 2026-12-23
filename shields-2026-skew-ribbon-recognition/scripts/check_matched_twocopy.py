r"""Does the equal two-copy Schur function follow from the matched upper marks of a landing?

Paper section `sec:comparison`, ph:activation, and `rt:preprocessing` ("the same actual full upper
mark ... on E, U").  On the landings E = V o_mu J, U = V' o_mu J of check_activation_current.py
(equal outer Schur functions, small J), pair every legal mark omega of E with every legal mark
omega' of U of the same width, attachment case and lower overlap W, and count how often the
two-copy Schur functions s(Row_2 o_omega E), s(Row_2 o_omega' U) differ.  A positive count of
differing pairs means the two-copy equality is not implied by matching the marks alone.  The script
prints the two counts and asserts that no matched pair is unequal.  Optional arguments: the cell bounds of the finer J and of the
coarse outer V (defaults 2 and 5: 22 matched pairs, 0 unequal, about 40 seconds; 3 and 5 takes 8 minutes).
"""
import sys

from _gluing_common import compose, legal, schur, span
from check_activation_current import ROW2, diagrams, marks
from _gluing_common import is_connected_skew, normalize

INNER = int(sys.argv[1]) if len(sys.argv) > 1 else 2
OUTER = int(sys.argv[2]) if len(sys.argv) > 2 else 5
RIBBONS = [D for D in diagrams(4)
           if not any({(i, j), (i, j + 1), (i + 1, j), (i + 1, j + 1)} <= set(D) for i, j in D)]


def parents(om):
    return {schur(compose(D, om)) for D in RIBBONS}



def main():
    classes = {}
    for V in diagrams(OUTER):
        if span(V) >= 3:
            classes.setdefault(schur(V), []).append(V)
    pairs = [(vs[i], vs[j]) for vs in classes.values()
             for i in range(len(vs)) for j in range(i + 1, len(vs))]
    pairs = [(a, b) for a, b in pairs if span(a) == span(b)]
    same = diff = 0
    example = None
    for V, V2 in pairs:
        for J in diagrams(INNER):
            for mu in marks(J):
                if not legal(mu):
                    continue
                r = mu.period
                E, U = compose(V, mu), compose(V2, mu)
                mE = [o for o in marks(E) if legal(o)]
                mU = [o for o in marks(U) if legal(o)]
                for om in mE:
                    w = om.width
                    if not (0 <= w < r) or w == mu.width:
                        continue
                    for om2 in mU:
                        if om2.width != w or om2.case != om.case \
                                or frozenset(om2.lower) != frozenset(om.lower):
                            continue
                        if not (parents(om) & parents(om2)):
                            continue
                        if schur(compose(ROW2, om)) == schur(compose(ROW2, om2)):
                            same += 1
                        else:
                            diff += 1
                            example = example or (sorted(V), sorted(V2), sorted(J), w, om.case)
    print('matched pairs with equal two-copy Schur:', same, ' with unequal:', diff)
    print('first unequal example:', example)
    assert same > 0 and diff == 0, ('a matched pair has unequal two-copy Schur functions', example)


if __name__ == '__main__':
    main()
