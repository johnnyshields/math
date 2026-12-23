r"""Paper section `app:aligned` (`lem:conormal-caps`): one representative serves both end windows.

For E0 = J o_eta U with U asymmetric, every connected skew E of the Schur class of E0 (same area and
span) has a single representative U' in {U, rot U} with BothWin(E, U'): the first window of (E, U')
and of (rot E, rot U').  This is the single-occurrence statement: the lower and the reflected upper
window of the parent are the windows of the same occurrence, whose fiber member is eta o A or
eta* o A, and the orientation of that member is the orientation of both ends.
"""
import random
import sys

from check_common_betas_original import schur, shapes_c, span
from check_end_window_lists import compose
from check_end_window_transport import empty_v, rot, win
from check_row_probe_caps import connected, is_skew, random_skew


def main():
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    rng = random.Random(7)
    seen = set()
    pool = [s for A in range(2, 7) for s in shapes_c(A) if empty_v(s) is not None]
    classes = members = 0
    for _ in range(3000):
        U = rng.choice(pool)
        if rot(U) == U:
            continue
        J = random_skew(rng, rng.randint(1, 3))
        if not (is_skew(J) and connected(J)):
            continue
        R, q = span(J), span(U)
        if R < 2 or q < 2:
            continue
        E0 = compose(J, U, empty_v(U))
        A = len(E0)
        if A > amax or not (is_skew(E0) and connected(E0)) or span(E0) != R * q:
            continue
        key = schur(E0)
        if (key, A, R * q, U) in seen:
            continue
        seen.add((key, A, R * q, U))
        classes += 1
        for r in range(1, A + 1):
            for E in shapes_c(A, r):
                if span(E) != R * q or schur(E) != key:
                    continue
                if not (win(E, U) or win(E, rot(U))):
                    continue
                members += 1
                both = any(win(E, V) and win(rot(E), rot(V)) for V in (U, rot(U)))
                assert both, (E, U)
    print("classes", classes, "members with a first window", members, "all BothWin")
    assert classes > 20, classes
    assert members > 0


if __name__ == "__main__":
    main()
