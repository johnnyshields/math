r"""The cap normalization `theta = [H Z]_v` against `g_{0,0}` (rt:self-global-records).

Paper section `app:endpoints`, `rt:self-inner`, "The positive finer, intermediate width".

Statement tested, exactly modulo a 61-bit prime, over self-rotational positive case-(a) marks with
`s < v`, the chart `P = z^t - sum g_{c,l} z^{c+lr}` and the cap `Z` with `[H Z]_b = [b = s]` on
`X_W \ {v}`: the ratio `g_{0,0} * [H Z]_v` is reported (the cross coefficient of the record
identity is `dZ_V / (g_{0,0} theta)` with `dZ_V = Phi_0^m s_V`, which equals `Phi_0^m s_V` iff
`g_{0,0} theta = 1`).
"""
import random
import sys

from check_self_inner_scalar import P, det_mod
from check_self_empty_scalar import solve
from check_self_positive_records import chart
from check_two_copy_flags import betas, diagrams, marks, phases
from _gluing_common import rotated_mark

JCELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 8


def main():
    rng = random.Random(3)
    h = [1] + [rng.randrange(1, P) for _ in range(4000)]
    hh = lambda m: 0 if m < 0 else h[m]
    vals = {}
    n = 0
    for J in diagrams(JCELLS):
        for mu in marks(J):
            if mu.case != 'a' or not mu.lower or rotated_mark(mu) != mu:
                continue
            r, v = mu.period, mu.width
            s, t = phases(mu)
            if not s < v:
                continue
            X, Y = betas(J)
            Bp = sorted(x for x in X if 1 <= x <= v)
            Cp = sorted(c for c in Y if 0 <= c <= v and c != t)
            Pz = chart(h, r, v, s, t, X, Y, 4)
            if Pz is None:
                continue
            rows = sorted([x for x in Bp if x != v] + [s])
            cap = [[hh(b - c) for c in Cp] for b in rows]
            if len(rows) != len(Cp) or det_mod(cap) == 0:
                continue
            Zc = solve(cap, [1 if b == s else 0 for b in rows])
            theta = sum(Zc[i] * hh(v - c) for i, c in enumerate(Cp)) % P
            g00 = (-Pz.get(0, 0)) % P
            ratio = g00 * theta % P
            vals[ratio] = vals.get(ratio, 0) + 1
            n += 1
    print(n, 'instances; distinct g00*theta values:', len(vals), list(vals.items())[:4])
    assert n > 0 and list(vals) == [1], vals


if __name__ == '__main__':
    main()
