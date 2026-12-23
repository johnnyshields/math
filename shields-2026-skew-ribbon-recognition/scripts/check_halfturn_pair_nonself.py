"""Non-vacuity of the non-rotated route.  A half-turn pair is (V, V* = V') with V not equal to its
own half-turn.  Such V are coequal with V* (same Schur function, checked at random points) and
exist among the connected profiles; the finer J of a landing is independent of V's symmetry and
non-self-reflecting J exist (check_selfdata_frequency.py).  The only coupling in the landing
data between V and J is source minimality, which this script does not test."""
from check_pair_splice_nonzero import profiles, rotate, schur_val, NPTS

count = nonself = 0
for n in (3, 4):
    for M in range(3, 10):
        for xi, ze in profiles(n, M):
            count += 1
            r = rotate(xi, ze)
            if r == (xi, ze):
                continue
            nonself += 1
            assert tuple(schur_val(p, xi, ze) for p in range(NPTS)) == \
                tuple(schur_val(p, *r) for p in range(NPTS))
print("profiles:", count, "with V != V*:", nonself, "(all coequal with V*)")
assert nonself > 0
