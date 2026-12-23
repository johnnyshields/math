"""prop:alternative-scalar, last sentence: the unit-set comparisons of the modified cofaces give
the one-word q-comparison of thm:scalar-synchronization on c<k<a.

Positions k, k+q carry bits (a, b) = (1_{k in Y}, 1_{k in X}) and (a', b').  The private core words
agree: a - b = a' - b'.  Mixed 10 (Z_Fhat subset Z_Ehat): (a'=b'=1 implies a=b=1).  Mixed 01
(Z_Ehat subset Z_Fhat): (a=b=1 implies a'=b'=1).  Ordinary: X-membership of k and k+q agree.
Exhaustive check over all bit patterns that b' <= b (state 10) and b <= b' (state 01)."""
import itertools

for a, b, a2, b2 in itertools.product((0, 1), repeat=4):
    if a - b != a2 - b2:
        continue
    if not (a2 and b2) or (a and b):
        assert b2 <= b, (a, b, a2, b2)  # state 10
    if not (a and b) or (a2 and b2):
        assert b <= b2, (a, b, a2, b2)  # state 01
    # ordinary: Ehat = Fhat gives k in X <-> k+q in X directly
print("ALL PASS")
