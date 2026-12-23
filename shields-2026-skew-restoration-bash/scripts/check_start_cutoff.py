"""Combinatorial model of the source upper bound in rs:two-window-cutoff.

Statement tested: let z_1 < ... < z_q be the placed starts, in [0, L] with L = w - B, of the
span-B prime components of the zero board in one direction.  Its true cap in that direction has r0
prime factors: it either keeps every one (r0 >= q, with earlier starts prepended), or deletes
exactly the first one, which then starts at zero (r0 = q - 1 and z_1 = 0).  The l-th cap start is
z_k for every index k in [1, q] with k + r0 = q + l.  The j-th birth of the first interior marked
input of the opposite direction is at degree C - z_{q+1-j} (literal whole reflection of the
starts), with C = p + w - B.  If 1 <= j <= q, 0 <= l <= r0 and j + l >= r0 + 1, then the combined
degree (C - z_{q+1-j}) + (cap start l, or 0 for l = 0) is at least C.

Scope: exhaustive over all start lists for L <= 6, q <= 4, r0 <= 6.  It also confirms that the cap
hypothesis is needed: without it the inequality fails (L = 1, q = 2, r0 = 0, z = (0, 1), j = 1,
l = 0).  This checks the index arithmetic, not the pole-order content; the Lean statement is
`start_cutoff` in lean/.

Paper section: E.18, `rs:two-window-cutoff` (the source upper bound on combined starts).
"""
import sys
from itertools import combinations


def violations(L, q, r0, with_hypothesis):
    found = []
    for z in combinations(range(L + 1), q):
        zz = (None,) + z  # 1-indexed
        if with_hypothesis and not (r0 >= q or (r0 + 1 == q and zz[1] == 0)):
            continue
        for j in range(1, q + 1):
            for l in range(0, r0 + 1):
                if j + l < r0 + 1:
                    continue
                if l == 0:
                    cap = 0
                else:
                    k = q - r0 + l
                    if not 1 <= k <= q:
                        found.append(("index out of range", z, r0, j, l))
                        continue
                    cap = zz[k]
                if cap - zz[q + 1 - j] < 0:
                    found.append(("below C", z, r0, j, l))
    return found


def main():
    instances = 0
    for L in range(0, 7):
        for q in range(0, 5):
            for r0 in range(0, 7):
                bad = violations(L, q, r0, True)
                assert not bad, (L, q, r0, bad[:3])
                instances += 1
    assert violations(1, 2, 0, False), "the cap hypothesis should be necessary"
    print("instances", instances, "violations 0; cap hypothesis necessary")
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
