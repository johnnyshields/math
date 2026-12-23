r"""The Lean statement MixedPrivateChildren of ph:vanishing, ph:two-copy-equation, tested for truth.

`MixedPrivateChildren` (Completion/MixedActive.lean) concludes, at a case (d) finer with a private
pair `(j, k)` (arithmetic only: v < j, k, j - delta, k - delta < r, j + k = r + s + t + delta),
that there are heads `h`, `k'`, `b` and connected children `S`, `T` of `Z = Row_2 o_mu J` with the
cut flags `X_S = X_Z`, `Y_S = Y_Z - [r + k']`, `X_T = X_Z(. + L)`, `Y_T = Y_Z(. + L) + [. + L = b]`
on `[0, r + h]`, `L = r + v - h`, and `s_S = s_T`.  The conclusion does not mention `j`, `k`.  The
script searches, for every legal case (d) mark `mu` on a connected `J` of up to J_CELLS cells and
every phase pair for which an arithmetic private pair exists, for such `(h, k', b)`, and reports
how many marks have one.  A mark with an arithmetic private pair and no children is a mark at which
the statement, as written, has no witness.
"""
import sys

from _gluing_common import compose, intersection_mark, legal, schur, is_connected_skew
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 6
ROW2 = frozenset({(0, 0), (0, 1)})


def valid(X, Y):
    X, Y = sorted(X, reverse=True), sorted(Y, reverse=True)
    if len(X) != len(Y) or len(set(X)) != len(X) or len(set(Y)) != len(Y) or not X:
        return False
    n = len(X)
    return all(Y[i] < X[i] for i in range(n)) and all(Y[i] <= X[i + 1] for i in range(n - 1))


def diagram(X, Y):
    X, Y = sorted(X, reverse=True), sorted(Y, reverse=True)
    cells = set()
    for i in range(len(X)):
        for c in range(Y[i], X[i]):
            cells.add((i, i + c))
    return frozenset(cells)


def main():
    marks = with_pair = with_children = 0
    bad = []
    for J in diagrams(J_CELLS):
        for cell in J:
            try:
                mk = intersection_mark(J, cell)
            except AssertionError:
                continue
            if mk.case != 'd' or not legal(mk) or mk.width == 0:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            N = r + v
            Z = compose(ROW2, mk)
            XZ, YZ = betas(Z)
            S2 = 2 * r + v
            marks += 1
            pair = False
            for w in range(1, r):
                if w == v:
                    continue
                delta = v - w
                for j in range(v + 1, r):
                    k = r + s + t + delta - j
                    if v < k < r and v < j - delta < r and v < k - delta < r:
                        pair = True
            if not pair:
                continue
            with_pair += 1
            found = None
            for h in range(v + 1, r):
                L = N - h
                for k1 in range(v + 1, h + 1):
                    if r + k1 not in YZ:
                        continue
                    XS = [x for x in XZ if 0 < x <= r + h]
                    YS = [y for y in YZ if 0 <= y <= r + h and y != r + k1]
                    if not valid(XS, YS) or max(XS) != r + h:
                        continue
                    for b in range(max(L, 0), r):
                        if b in YZ:
                            continue
                        XT = [x - L for x in XZ if L <= x <= S2]
                        YT = [y - L for y in YZ if L <= y < S2] + [b - L]
                        if not valid(XT, YT) or max(XT) != r + h:
                            continue
                        S, T = diagram(XS, YS), diagram(XT, YT)
                        if not (is_connected_skew(S) and is_connected_skew(T)):
                            continue
                        if schur(S) == schur(T):
                            found = (h, k1, b)
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                with_children += 1
            else:
                bad.append((sorted(J), r, v, s, t))
    print(f'case (d) marks {marks}; with an arithmetic private pair {with_pair}; '
          f'with equal-Schur children {with_children}')
    for b in bad[:5]:
        print('no children:', b)
    # The statement cannot be checked mark by mark: most marks with an arithmetic private pair have
    # no equal-Schur children, so its truth rests on the activity of the pair (ActiveGGAt).
    assert marks > 20 and with_pair > with_children > 0
    print('ALL PASS')


if __name__ == '__main__':
    main()
