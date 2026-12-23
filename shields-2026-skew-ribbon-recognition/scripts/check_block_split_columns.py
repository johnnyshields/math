r"""Which columns pair with the moved rows.  For the rotated proper matrix T of a legal case-(a) finer
(J_CELLS cells, period <= MAX_R, square), let P be the high rows (xi > v) with xi >= s + r and k = #P.
Asserts, for every class, that for some m >= k (observed: m = k or k + 1) the leading m high rows and
the first m high columns (largest zeta) satisfy: the other high rows vanish against those columns
(negative index) and the entries of the leading rows against them have index at most v.  The pure
first-k form FAILS from 11 cells on (smallest: X = {3,4,7,8,9}, Y = {0,2,3,7,8}, r = 5, v = 4, s = 2,
t = 0), which is why m is existential; the count of classes needing m = k + 1 is printed.  Also records
that #{xi >= s + r} = #{zeta >= s + r} fails in part of the classes.  Mutation test: the optional third
argument widens the zero-block columns by that many (fails)."""
import sys
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5
EXTRA = int(sys.argv[3]) if len(sys.argv) > 3 else 0


def main():
    seen = set()
    from collections import Counter
    extra = Counter()
    tot = bad = mismatch = 0
    for D in diagrams(J_CELLS):
        for cell in D:
            try:
                mk = intersection_mark(D, cell)
            except AssertionError:
                continue
            if mk.case != 'a' or not legal(mk) or mk.width == 0 or mk.period > MAX_R:
                continue
            r, v = mk.period, mk.width
            s, t = phases(mk)
            X, Y = betas(D)
            N = X[0]
            key = (tuple(X), tuple(Y))
            if key in seen:
                continue
            seen.add(key)
            xi = sorted((N - y for y in Y), reverse=True)
            ze = sorted((N - x for x in X), reverse=True)
            rows, cols = xi[1:], ze[:-1]
            if len(rows) != len(cols):
                continue
            th = s + r
            hr = [a for a in rows if a > v]
            hc = [b for b in cols if b > v]
            P = [a for a in hr if a >= th]
            k = len(P)
            tot += 1
            mismatch += k != sum(1 for b in cols if b >= th)
            found = None
            for m in range(k, len(hr) + 1):
                if len(hc) < m:
                    break
                if (all(a - b < 0 for a in hr[m:] for b in hc[:m + EXTRA])
                        and all(a - b <= v for a in hr[:m] for b in hc[:m])):
                    found = m
                    break
            ok = found is not None
            if ok:
                extra[found - k] += 1
            if not ok:
                bad += 1
                print('fails:', sorted(X), sorted(Y), r, v, s, t)
    print('classes', tot, 'failures', bad, 'threshold-count mismatches', mismatch, 'leading size minus k:', dict(extra))
    assert tot > 0 and bad == 0 and mismatch > 0 and max(extra) <= 1
    print('PASS')


if __name__ == '__main__':
    main()
