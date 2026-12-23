r"""Structure of the high block of the rotated proper matrix T of a legal case-(a) finer, split at v
(the width): rows xi_i and columns zeta_j are low if <= v and high if > v, and T_{ij} = h_{xi_i - zeta_j}.
Let the MOVED rows be the high rows in which a letter h_n, n >= s + r, occurs in the high block's right
neighbors (the block B of rows > v against columns <= v) or in the right-hand side.  For every class
(J_CELLS cells, period <= MAX_R, equal low and high counts) asserts: (i) the moved rows are the k leading
(largest xi) high rows; (ii) for some m >= k the first m high rows and columns give
T_high = [[T11, T12], [0, T22]] with T21 zero (m = k fails from 11 cells on, smallest: X = {3,4,7,8,9},
Y = {0,2,3,7,8}, r = 5, v = 4, s = 2, t = 0); (iii) T11 holds only the entries 0, 1 and letters h_n with n <= v.  Hence the columns of
T_high^{-1} selected by the moved rows are (T11^{-1}, 0) and involve low letters only, while the middle
letters of T_high sit in T12 and T22 and never reach them.  The optional third argument shifts the low
bound in (iii) (mutation test; -2 fails)."""
import sys
from _gluing_common import intersection_mark, legal
from check_two_copy_flags import betas, diagrams, phases

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 7
MAX_R = int(sys.argv[2]) if len(sys.argv) > 2 else 5
SHIFT = int(sys.argv[3]) if len(sys.argv) > 3 else 0


def main():
    seen = set()
    cases = withmoved = bad = 0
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
            hr = [a for a in rows if a > v]
            hc = [b for b in cols if b > v]
            lc = [b for b in cols if b <= v]
            if len(rows) != len(cols) or not rows or len(hr) != len(hc):
                continue
            cases += 1
            mrow = [i for i, a in enumerate(hr) if a >= s + r or any(a - b >= s + r for b in lc)]
            if not mrow:
                continue
            withmoved += 1
            k = len(mrow)
            ok = mrow == list(range(k))
            found = None
            for m in range(k, len(hr) + 1):
                if len(hc) < m:
                    break
                if (all(a - b < 0 for a in hr[m:] for b in hc[:m])
                        and all(a - b <= v + SHIFT for a in hr[:m] for b in hc[:m])):
                    found = m
                    break
            ok = ok and found is not None
            if not ok:
                bad += 1
                print('structure fails:', sorted(X), sorted(Y), r, v, s, t, mrow)
    print('classes', cases, 'with moved rows', withmoved, 'failures', bad)
    assert bad == 0 and withmoved > 0
    print('PASS')


if __name__ == '__main__':
    main()
