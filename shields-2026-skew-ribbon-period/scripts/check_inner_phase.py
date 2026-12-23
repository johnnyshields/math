r"""Paper section `app:aligned` (`prop:noncell-realization`, `eq:positive-section`): the inner of a
legal nonempty mark of period q and width w < q has a single cell on the diagonal q - 1 above its
minimum (height one, so its native system is square); at a coincident phase pair (tau, tau) the
phase tau is a column and not a row of the inner.

Sweep: every connected skew diagram of at most 13 cells, every legal nonempty mark.  Asserted:
  * height(X, Y, q - 1) == 1 for every legal nonempty mark (all attachment cases);
  * the diagonal q - 1 has one cell;
  * for a mark with phases (tau, tau), 0 < tau < w: tau in Y and tau not in X.
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import content  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402


def height(X, Y, j):
    return sum(y <= j for y in Y) - sum(x <= j for x in X)


def main():
    n_marks = n_coin = 0
    for E in diagrams(13, 2):
        for mk in marks(E):
            if not mk.lower:
                continue
            q, w = mk.period, mk.width
            U = mk.inner
            X, Y = betas(U)
            assert height(X, Y, q - 1) == 1, (U, q, w)
            m = min(content(c) for c in U)
            assert sum(content(c) == m + q - 1 for c in U) == 1
            n_marks += 1
            s, t = phases(mk)
            if s == t and 0 < s < w:
                n_coin += 1
                assert s in Y and s not in X, (U, q, w, s)
    print("legal nonempty marks:", n_marks, "coincident:", n_coin)
    assert n_marks > 0 and n_coin > 0


if __name__ == "__main__":
    main()
