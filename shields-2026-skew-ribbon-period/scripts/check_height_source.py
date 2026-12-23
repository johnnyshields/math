r"""Paper section `app:aligned` (`prop:noncell-realization`, `eq:positive-section`): the height of a
source inner at q - 1 is NOT forced by the chart's list data; the square system is the inner's.

Sweep: E the inner of a legal mark of period p = k q and width w = b q + u (k >= 2, 0 <= b < k,
0 < u < q), the residue class of its beta lists at a phase tau in (0, u) a connected diagram of
span R = k + b, and a legal fine mark of period q, width u, phases (tau, tau) whose inner U meets
both inclusion windows against E (first and half-turned).  Asserted:

  * for every such pair, U has height one at q - 1 (so its native system is square), tau is a
    column and not a row of U, and the inclusions X_E cap (0, q) <= X_U, Y_U cap [0, q) <= Y_E
    hold: the hypotheses of `positive_contact_nonzero_of_inner`;
  * the sweep contains a source of height two at q - 1, so `NativeSquare E q` is not a
    consequence of this list data (it holds iff the window lists are equal).
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import rotate, rotated_mark  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_positive_residue_lists import feasible_class  # noqa: E402


def height(X, Y, j):
    return sum(y <= j for y in Y) - sum(x <= j for x in X)


def fine_marks(maxc):
    out = {}
    for U in diagrams(maxc, 2):
        for mk in marks(U):
            if not mk.lower:
                continue
            XU, YU = betas(mk.inner)
            XUr, YUr = betas(rotated_mark(mk).inner)
            out.setdefault((mk.period, mk.width), []).append((phases(mk), XU, YU, XUr, YUr))
    return out


def main():
    FM = fine_marks(11)
    seen, heights = 0, {}
    for E in diagrams(15, 4):
        X, Y = betas(E)
        XR, YR = betas(rotate(E))
        for mk in marks(E):
            if not mk.lower:
                continue
            p, w = mk.period, mk.width
            for q in range(2, p // 2 + 1):
                if p % q:
                    continue
                k = p // q
                b, u = divmod(w, q)
                if k < 2 or b >= k or u == 0:
                    continue
                for tau in range(1, u):
                    if not feasible_class(X, Y, q, tau, k + b):
                        continue
                    for ph, XU, YU, XUr, YUr in FM.get((q, u), []):
                        if ph != (tau, tau):
                            continue
                        if not (all(x in XU for x in X if 0 < x < q) and all(y in Y for y in YU)
                                and all(x in XUr for x in XR if 0 < x < q)
                                and all(y in YR for y in YUr)):
                            continue
                        assert height(XU, YU, q - 1) == 1
                        assert tau in YU and tau not in XU
                        h = height(X, Y, q - 1)
                        heights[h] = heights.get(h, 0) + 1
                        break
                    else:
                        continue
                    seen += 1
    print("sources with a legal fine mark meeting both windows:", seen, "heights:", heights)
    assert seen > 0 and heights.get(1, 0) > 0
    assert heights.get(2, 0) > 0, "expected a list-level source of height two"


if __name__ == "__main__":
    main()
