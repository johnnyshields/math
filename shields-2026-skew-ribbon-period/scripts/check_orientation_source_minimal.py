r"""Paper section `app:aligned` (`lem:conormal-caps`): one orientation for both end windows.

For E0 = J o_eta U (U an empty-mark inner of period q, J connected of span R >= 2) and every
connected skew E of the Schur class of E0 with span R q (exhaustive over bounded area, as in
check_common_betas_original.py), let S = {U, rot U}.  The first window of E is served by
U1 in S (win(E, U1)) and the last by U2 in S (win(rot E, U2)).  The orientation statement asks
for one U in S with win(E, U) and win(rot E, rot U).  The script counts class members with a
mixed orientation (both end windows served by some element of S, but no single U), separately
over all members and over the members of minimal row count within the class (a proxy for the
minimal score), and reports the smallest instance.
"""
import random
import sys

from check_common_betas_original import schur, shapes_c, span, nrows
from check_end_window_lists import compose
from check_end_window_transport import empty_v, rot, win
from check_row_probe_caps import betas, connected, is_skew, random_skew


def main():
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    rng = random.Random(3)
    seen = set()
    pool = [s for A in range(2, 7) for s in shapes_c(A) if empty_v(s) is not None]
    members = mixed = both_ok = nonsym = 0
    mixed_min = classes = disc = r3 = 0
    worst = None
    for _ in range(3000):
        U = rng.choice(pool)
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
        cls = [E for r in range(1, A + 1) for E in shapes_c(A, r)
               if span(E) == R * q and schur(E) == key]
        rmin = min(nrows(E) for E in cls)
        for E in cls:
            w1 = [W for W in S if win(E, W)]
            w2 = [W for W in S if win(rot(E), W)]
            if not w1 or not w2:
                continue
            members += 1
            r3 += R >= 3
            disc += rot(U) != U and (len(w1) == 1 or len(w2) == 1)
            nonsym += rot(U) != U
            ok = any(win(E, W) and win(rot(E), rot(W)) for W in S)
            both_ok += ok
            if not ok:
                mixed += 1
                mixed_min += nrows(E) == rmin
                if worst is None or len(E) < len(worst[0]):
                    worst = (E, U, J)
    print("classes", classes, "members with both windows served by S", members,
          "single orientation", both_ok, "mixed", mixed, "mixed at minimal rows", mixed_min,
          "with R>=3", r3, "members where one end window distinguishes U from rot U", disc)
    if worst:
        E, U, J = worst
        print("smallest mixed: E", sorted(E), "U", sorted(U), "J", sorted(J))
    assert members > 50 and disc > 20 and r3 > 20, (disc, r3)
    assert mixed == 0, mixed


if __name__ == "__main__":
    main()
