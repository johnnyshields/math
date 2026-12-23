r"""Paper section `app:aligned` (`prop:noncell-realization`, `eq:positive-section`): the native system is square.

For a connected skew E with X' = {x in X_E : 0 < x < q} and Y' = {y in Y_E : y < q}, the lower native
system is square when |Y'| = |X'| + 1, i.e. when the height H_E(q - 1) = #{Y <= q-1} - #{X <= q-1}
equals one.  Asserted on every connected outer J (up to 6 cells) glued through every legal coincident
(a) mark of every inner U (up to 10 cells), E = J o_eta U of period q, width v, span R q + v:

  * the inner U has span q + v and its own height at q - 1 is one (H_U(q - 1) = 1);
  * the window lists agree exactly: X_E cap (0, q) = X_U cap (0, q), Y_E cap [0, q) = Y_U cap [0, q);
  * E is square: |Y'| = |X'| + 1;
  * the inclusion windows (first and half-turned) together with the residue quotient at tau and
    span E = R q + v do NOT force squareness: the 4 x 2 rectangle (q = 3, v = 2, tau = 1, R = 1)
    meets them for a legal mark of a 5-span inner and has |Y'| = |X'| + 2.  Squareness is
    equivalent to equality of the window lists in [0, q) (`nativeSquare_iff_window_eq`).
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, rotate, rotated_mark, span  # noqa: E402
from check_positive_residue_lists import feasible_class  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402


def height(X, Y, j):
    return sum(y <= j for y in Y) - sum(x <= j for x in X)


def main():
    n = 0
    spans = set()
    for U in diagrams(10, 2):
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            q, v = mk.period, mk.width
            if not (s == t and mk.case == 'a'):
                continue
            XU, YU = betas(mk.inner)
            spans.add((span(mk.inner) - q, v))
            for J in diagrams(6, 2):
                try:
                    E = compose(J, mk)
                except AssertionError:
                    continue
                if not is_skew_connected(E):
                    continue
                XE, YE = betas(E)
                Xp = [x for x in XE if 0 < x < q]
                Yp = [y for y in YE if y < q]
                assert len(Yp) == len(Xp) + 1, (sorted(E), q, v)
                assert sorted(Xp) == sorted(x for x in XU if 0 < x < q), (sorted(E), q)
                assert sorted(Yp) == sorted(y for y in YU if y < q), (sorted(E), q)
                assert height(XU, YU, q - 1) == 1
                n += 1
    assert n > 20, n
    rect = frozenset((-i, j) for i in range(4) for j in range(2))
    XE, YE = betas(rect)
    q, v, tau, R = 3, 2, 1, 1
    assert XE[0] == R * q + v and feasible_class(XE, YE, q, tau, R)
    assert tau not in XE and tau in YE
    assert len([y for y in YE if y < q]) == len([x for x in XE if 0 < x < q]) + 2
    found = False
    Er = rotate(rect)
    XR, YR = betas(Er)
    for U in diagrams(9, 2):
        for mk in marks(U):
            if not mk.lower or mk.period != q or mk.width != v or phases(mk) != (tau, tau) \
                    or mk.case != 'a':
                continue
            XU, YU = betas(mk.inner)
            XUr, YUr = betas(rotated_mark(mk).inner)
            if all(x in XU for x in XE if 0 < x < q) and all(y in YE for y in YU) \
                    and all(x in XUr for x in XR if 0 < x < q) and all(y in YR for y in YUr):
                found = True
    assert found, "no legal mark meets both inclusion windows against the rectangle"
    print(f"ok: {n} coincident (a) compositions square with exact window equality; (span U - q, v) pairs {sorted(spans)[:12]}")


if __name__ == "__main__":
    main()
