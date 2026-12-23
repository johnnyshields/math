r"""Whether the deleted source minor k_t is common to E and U at a mixed (d) upper (ph:activation).

Paper section `sec:comparison`, ph:activation, mixed upper: the proof says the common top
coefficient of e together with the common end data fixes the private determinant n, hence that
k_t = det K_t is common to the two sources.  For every matched pair (E, omega; U, omega') of
Schur-equal landings with a positive mixed (d) upper, this script reads the phases (s, t) of omega
off the flags, builds K_t (top row and column t deleted), and compares k_t, the mark minor h, the
low block det G_t and the private determinant n of E and of U, at exact random letters.
The mark width is restricted to w < period(mu), the landing regime (a width at or above the
period does not make the end windows of E and U agree, and k_t then differs because the phases do).
The finer mark itself (w = width of mu) is included.  Run from scripts/ as `python3`.
"""
import random
import sys
from fractions import Fraction

from _gluing_common import compose, empty_mark, intersection_mark, legal, schur, span
from check_two_copy_flags import betas, diagrams
from check_activation_current import hval, marks

OUTER = int(sys.argv[1]) if len(sys.argv) > 1 else 5
INNER = int(sys.argv[2]) if len(sys.argv) > 2 else 4
ROW2 = frozenset({(0, 0), (0, 1)})
rng = random.Random(7)


def det(A):
    n = len(A)
    M = [[Fraction(v) for v in row] for row in A]
    d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def JT(h, X, Y):
    return det([[hval(h, x - y) for y in Y] for x in X])


def data(E, w, Q, h):
    X, Y = betas(E)
    S = Q + w
    assert X[0] == S
    lowY = [y for y in Y if y <= w]
    slots = sorted(y for y in lowY if (Q + y) not in Y)
    if len(slots) != 2:
        return None
    t, s = slots
    XW = [x for x in X if x <= w]
    B = [x for x in X if w < x < Q]
    C = [y for y in Y if w < y < Q]
    Yhat = [y for y in lowY if y != t]
    kt = JT(h, X[1:], [y for y in Y if y != t])
    hm = JT(h, [x for x in XW if x != w], [y for y in lowY if y not in (s, t)])
    G = JT(h, XW, Yhat)
    n = JT(h, B, C)
    return (kt, hm, G, n, (t, s, tuple(XW), tuple(lowY), tuple(B), tuple(C)))


def main():
    classes = {}
    for V in diagrams(OUTER):
        if span(V) >= 3:
            classes.setdefault(schur(V), []).append(V)
    pairs = [(vs[i], vs[j]) for vs in classes.values()
             for i in range(len(vs)) for j in range(i + 1, len(vs))]
    pairs = [(a, b) for a, b in pairs if span(a) == span(b)]
    same = diff = 0
    for V, V2 in pairs:
        for J in diagrams(INNER):
            for mu in marks(J):
                if not legal(mu):
                    continue
                r = mu.period
                E = compose(V, mu)
                U = compose(V2, mu)
                marks_E = [om for om in marks(E) if legal(om) and om.lower and om.case == 'd']
                marks_U = [om for om in marks(U) if legal(om) and om.lower and om.case == 'd']
                for om in marks_E:
                    w = om.width
                    if not (0 <= w < r):
                        continue
                    Q = span(E) - w
                    for om2 in marks_U:
                        if om2.width != w or om2.lower != om.lower:
                            continue
                        if schur(compose(ROW2, om)) != schur(compose(ROW2, om2)):
                            continue
                        h = {k: rng.randint(2, 40) for k in range(1, 4 * span(E) + 4)}
                        a = data(E, w, Q, h)
                        b = data(U, w, Q, h)
                        if a is None or b is None:
                            print('slot failure', w, Q)
                            continue
                        ok = tuple(a[:4]) == tuple(b[:4])
                        print('kt', a[0] == b[0], 'h', a[1] == b[1], 'G', a[2] == b[2], 'n', a[3] == b[3],
                              a[4][:2], b[4][:2], flush=True)
                        same += ok
                        diff += not ok
    print('same', same, 'diff', diff)
    assert same > 0 and diff == 0
    print('ALL PASS')


if __name__ == '__main__':
    main()
