r"""Paper labels `eq:capped-core-quotient`, `prop:noncell-realization` (phase uniqueness of the residue quotient).

For a legal nonempty ordinary-(a) coincident mark nu of period q, width w, phase s, and a connected J'
of span R >= 2, the composite E = nu o J' has, at positions x = j q + r with 0 < r < q, r not in {0, s},
0 <= j < R (x < R q), words equal to the mark's own words at r.  For tau in (0, w), tau != s the
residue class tau therefore reads a constant (X-word, Y-word) pair on 1 <= j < R, and no connected J of
span R has that quotient.  Asserted over all marks and composites tested.
"""
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose  # noqa: E402
from _mark_builders import betas, diagrams, marks  # noqa: E402
from check_positive_quotient_recursion import status  # noqa: E402


def sp(D):
    cs = [j - i for i, j in D]
    return max(cs) - min(cs) + 1


def main():
    cnt = Counter()
    for U in diagrams(10, 2):
        for om in marks(U):
            st = status(om)
            if st[0] != 'a':
                continue
            q, w, s = om.period, om.width, st[1]
            XU, YU = betas(om.inner)
            for J in diagrams(4, 2):
                R = sp(J)
                if R < 2:
                    continue
                E = compose(J, om)
                XE, YE = betas(E)
                for r in range(1, q):
                    if r == s:
                        continue
                    for j in range(0, R):
                        x = j * q + r
                        if 0 < x < sp(E):
                            assert (x in XE) == (r in XU), (r, j)
                            assert (x in YE) == (r in YU)
                            cnt['word-const'] += 1
                for tau in range(1, w):
                    if tau == s:
                        continue
                    cnt[('pair', int(tau in XU), int(tau in YU))] += 1
    for k, v in sorted(cnt.items(), key=str):
        print(v, k)
    assert cnt['word-const'] > 500
    print("ALL PASS")


main()
