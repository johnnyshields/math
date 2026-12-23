r"""Paper section `app:aligned` (`lem:conormal-caps`): the two end orientations are coupled by the
Schur class of the whole parent, not by the two fiber profiles separately.

For E0 = J o_eta U with U asymmetric (rot U != U), count over the exhaustive pool of connected
skew diagrams E of the same area and span:
  * in the Schur class of E0: members whose first window is served only by U and whose half-turn's
    first window is also served only by U (a "same-orientation" pair) -- the coupling claim is that
    there are none;
  * outside the class (same area, same span): such pairs exist, so the coupling is a statement
    about the class and not about the two windows alone.
"""
import random
import sys

from check_common_betas_original import schur, shapes_c, span
from check_end_window_lists import compose
from check_end_window_transport import empty_v, rot, win
from check_row_probe_caps import connected, is_skew, random_skew


def main():
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    rng = random.Random(5)
    seen = set()
    pool = [s for A in range(2, 7) for s in shapes_c(A) if empty_v(s) is not None]
    inside = outside = classes = 0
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
        S = [U, rot(U)]
        for r in range(1, A + 1):
            for E in shapes_c(A, r):
                if span(E) != R * q:
                    continue
                same = (win(E, U) and not win(E, rot(U))
                        and win(rot(E), U) and not win(rot(E), rot(U)))
                if same:
                    if schur(E) == key:
                        inside += 1
                    else:
                        outside += 1
    print("classes", classes, "same-orientation members in class", inside, "outside", outside)
    assert classes > 20, classes
    assert inside == 0, inside
    assert outside > 0, outside


if __name__ == "__main__":
    main()
