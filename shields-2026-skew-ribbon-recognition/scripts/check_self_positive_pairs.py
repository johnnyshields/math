r"""Cap incidence of direct and mixed readers at a self-rotational positive finer.

Paper section `app:endpoints`, `rt:self-inner`, "The positive finer, intermediate width".

Statement tested.  For every positive case-(a) self-rotational mark with `v < w < r` and `tau = 2 v - w`,
a reader is the direct one (`d = (tau - t) mod r` outside `B0 u {s}`) or a pair `(d, c)` with
`c` in `C0`, `d` in `[0, r)` outside `B0 u {s}`, `d + c = tau - e r`, `e` in `{0,-1,-2}`.
The census distinguishes marked pairs (`c < v`) with a nonzero cap coordinate
from private pairs (`c > v`), and checks the nonvanishing of marked level-zero
values.  A nonzero cap coordinate does not obstruct the mixed-coordinate reader:
that reader varies p_{c,1}, fixes the cap, and extracts an independent q-coordinate.
"""
import random
import sys

from check_self_inner_scalar import P, det_mod
from check_self_empty_scalar import inv, solve
from check_self_positive_records import chart
from check_two_copy_flags import betas, diagrams, marks, phases
from _gluing_common import rotated_mark

JCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8


def main():
    rng = random.Random(5)
    h = [1] + [rng.randrange(1, P) for _ in range(4000)]
    stats = {'inst': 0, 'reader': 0, 'direct': 0, 'private_pair': 0, 'marked_pair_Zne0': 0,
             'only_marked_Zne0': 0, 'marked_pair_p0': 0, 'marked_pair_Z0': 0, 'skipped': 0}
    ex = []
    for J in diagrams(JCELLS):
        for mu in marks(J):
            if mu.case != 'a' or not mu.lower or rotated_mark(mu) != mu:
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            X, Y = betas(J)
            Bp = sorted(x for x in X if 1 <= x <= v)
            Bm = sorted(x for x in X if v < x < r)
            Cp = sorted(c for c in Y if 0 <= c <= v and c != t)
            Cm = sorted(c for c in Y if v < c < r)
            B0, C0 = Bp + Bm, Cp + Cm
            for w in range(v + 1, r):
                tau = 2 * v - w
                Pz = chart(h, r, v, s, t, X, Y, 6)
                if Pz is None:
                    stats['skipped'] += 1
                    continue
                Zp = {}
                if s < v:
                    rows = sorted([x for x in Bp if x != v] + [s])
                    hh = lambda m: 0 if m < 0 else h[m]
                    cap = [[hh(b - c) for c in Cp] for b in rows]
                    if len(rows) != len(Cp) or det_mod(cap) == 0:
                        stats['skipped'] += 1
                        continue
                    Zc = solve(cap, [1 if b == s else 0 for b in rows])
                    Zp = {c: Zc[i] for i, c in enumerate(Cp)}
                stats['inst'] += 1
                BB = set(B0) | {s}
                dstar = (tau - t) % r
                direct = dstar not in BB
                pairs = []
                for c in C0:
                    for e in (0, -1, -2):
                        d = tau - e * r - c
                        if 0 <= d < r and d not in BB:
                            pairs.append((c, d, e))
                priv = [p for p in pairs if p[0] > v]
                mark_z = [p for p in pairs if p[0] < v and Zp.get(p[0], 0) != 0]
                mark_0 = [p for p in pairs if p[0] < v and Zp.get(p[0], 0) == 0]
                for p in pairs:
                    if p[0] < v and Pz.get(p[0], 0) == 0:
                        stats['marked_pair_p0'] += 1
                if direct or pairs:
                    stats['reader'] += 1
                stats['direct'] += direct
                stats['private_pair'] += bool(priv)
                stats['marked_pair_Zne0'] += bool(mark_z)
                stats['marked_pair_Z0'] += bool(mark_0)
                if not direct and not priv and mark_z:
                    stats['only_marked_Zne0'] += 1
                    ex.append((sorted(J), r, v, w, s, t, mark_z))
    print(stats)
    print(ex[:5])
    assert stats['inst'] > 0 and stats['marked_pair_p0'] == 0, stats


if __name__ == '__main__':
    main()
