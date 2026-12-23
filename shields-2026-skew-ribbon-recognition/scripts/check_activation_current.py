r"""The raised-current equality of ph:activation on Schur-equal landings.

Paper section `sec:comparison` (Finite comparisons on actual composition charts), ph:activation,
`ph:current`: `T_Q(E) = T_Q(U)` where `T_Q = tr (adj A * K_Q)`, `A = (h_{x_i - y_j})`,
`K_Q = (h_{Q + x_i - y_j})` for the flag lists of the source.

Landings E = V o_mu J, U = V' o_mu J: V, V' connected, span at least 3, with equal Schur functions
and not translates of one another; mu a legal mark of a small connected J; omega, omega' legal
marks of E and U of one width w with 0 <= w < r (r the period of mu), w != the width of mu, and
equal whole parents s(Row_2 o_omega E) = s(Row_2 o_omega' U), the empty upper excluded when mu is
mixed.  The source-minimality of the chart V o_mu J is NOT imposed, so the test is on a larger
class than the lemma; a failure would need the minimality to be read before it counts against the
lemma.  `T_Q` is evaluated exactly in rational arithmetic at random integer values of the letters
`h_1, h_2, ...` with `h_0 = 1`.
"""
import random
from fractions import Fraction

from _gluing_common import compose, empty_mark, intersection_mark, legal, schur, span
from check_two_copy_flags import betas, diagrams

OUTER = 5
INNER = 4
ROW2 = frozenset({(0, 0), (0, 1)})
rng = random.Random(11)


def hval(h, k):
    return 1 if k == 0 else (0 if k < 0 else h[k])


def raised_trace(D, Q, h):
    X, Y = betas(D)
    n = len(X)
    A = [[Fraction(hval(h, x - y)) for y in Y] for x in X]
    K = [[Fraction(hval(h, Q + x - y)) for y in Y] for x in X]
    # adj(A) = det(A) A^{-1}
    M = [row[:] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    det = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        if p != c:
            M[c], M[p] = M[p], M[c]
            det = -det
        det *= M[c][c]
        inv = 1 / M[c][c]
        M[c] = [v * inv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    inverse = [row[n:] for row in M]
    return det * sum(inverse[j][i] * K[i][j] for i in range(n) for j in range(n))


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
    pairs = [(a, b) for vs in classes.values() for a in vs for b in vs if a < b] \
        if False else [(vs[i], vs[j]) for vs in classes.values()
                       for i in range(len(vs)) for j in range(i + 1, len(vs))]
    pairs = [(a, b) for a, b in pairs if span(a) == span(b)]
    checked = mixed_skip = 0
    print('pairs', len(pairs), flush=True)
    for V, V2 in pairs:
        for J in diagrams(INNER):
            for mu in marks(J):
                if not legal(mu):
                    continue
                r = mu.period
                E = compose(V, mu)
                U = compose(V2, mu)
                marks_E = [om for om in marks(E) if legal(om)]
                marks_U = [om for om in marks(U) if legal(om)]
                for om in marks_E:
                    w = om.width
                    if not (0 <= w < r) or w == mu.width:
                        continue
                    if not om.lower and mu.case in 'cd':
                        mixed_skip += 1
                        continue
                    S = span(E)
                    Q = S - w
                    for om2 in marks_U:
                        if om2.width != w:
                            continue
                        if schur(compose(ROW2, om)) != schur(compose(ROW2, om2)):
                            continue
                        h = {k: rng.randint(2, 40) for k in range(1, 4 * S + 4)}
                        a = raised_trace(E, Q, h)
                        b = raised_trace(U, Q, h)
                        assert a is not None and b is not None
                        assert a == b, (sorted(V), sorted(V2), sorted(J), mu.case, w)
                        checked += 1
    print(f'Schur-equal outer pairs: {len(pairs)}; matched (E, omega; U, omega) comparisons with '
          f'T_Q(E) = T_Q(U): {checked}; empty upper on a mixed finer skipped: {mixed_skip}')
    assert checked > 0
    print('ALL PASS')


if __name__ == '__main__':
    main()
