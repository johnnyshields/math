r"""Legality of the mixed outside-constant instances, and the coordinate that changes E_d.

Paper section `sec:comparison`, labels ph:source-chart, ph:mixed-flags, ph:zero-matrix.

Rule recorded by the asserts: for t > 0 and every absent 1 <= d <= v the LARGEST outside
denominator coordinate G'_g, g = max(Y_J cap (v, N)), changes E_d under both perturbations, while a
fixed smaller g (in particular g = d + delta) sometimes does not, so single-g pairing is not the
right perturbation.  Outside P' coordinates are not reliable.

A mixed finer is legal when its height profile is 1 at v and at r - 1 (the filter of
check_mixed_column_response.py).  For every legal finer with t > 0 and every absent column
1 <= d <= v, each outside denominator coordinate G'_g (v < g < N, g in Y_J) is perturbed by +1 and
by +2 and E_d = [u^1] Theta_d must change both times; the unfiltered finers are tallied
separately, where E_d can be constant in G'_g (the instances of check_mixed_slope.py).
"""
import sys, random
sys.path.insert(0, '.')
import sympy as sp
import check_mixed_column_response as m
import check_mixed_perturbation as pt


def main():
    tab = {True: [0, 0], False: [0, 0]}
    top = [0, 0]   # largest outside G coordinate: [#unchanged, #changed] over (instance, d)
    gaps = {}      # g - d -> [#unchanged, #changed] for the non-largest g   # legal -> [#unchanged, #changed] over (instance, g, d)
    some = {True: [0, 0], False: [0, 0]}  # [#no coordinate changes, #some coordinate changes]
    for (r, v) in [(5, 2), (5, 3), (6, 2), (6, 3), (7, 3)]:
        rnd = random.Random(11)
        for s, t, XW, YW, Bm, Cm in m.instances(r, v):
            if t == 0:
                continue
            o = m.build(r, v, s, t, XW, YW, Bm, Cm, 1)
            if not o:
                continue
            _, XJ, YJ = o
            height = lambda q: sum(1 for y in YJ if y <= q) - sum(1 for x in XJ if x <= q)
            legal = height(v) == 1 and height(r - 1) == 1
            N = r + v
            rows = sorted(XW + Bm)
            cols = sorted([c for c in YW if c != t] + Cm + [s])
            rc = lambda: sp.Rational(rnd.randint(1, 9), rnd.randint(1, 4))
            G = {k: rc() for k in range(N) if k in YJ and k != t}
            G[t] = sp.Integer(1)
            P = {k: rc() for k in range(N) if k not in XJ}
            for j in (1, 2):
                G[s + j * r] = G.get(s + j * r, 0) - rc()
            outs = [('G', k) for k in range(v + 1, N) if k in YJ] + \
                   [('P', k) for k in range(v + 1, N) if k not in XJ]

            def E(Gd, Pd, d):
                return pt.response(r, v, s, t, XJ, YJ, rows, cols, d,
                                   pt.series_div(Pd, Gd, 4 * r + 4))
            for d in range(1, v + 1):
                if d in YJ:
                    continue
                b = E(G, P, d)
                if b is None:
                    continue
                anych = False
                for kind, pos in outs:
                    ch = []
                    for step in (1, 2):
                        G2, P2 = dict(G), dict(P)
                        (G2 if kind == 'G' else P2)[pos] = (G2 if kind == 'G' else P2).get(pos, 0) + step
                        e = E(G2, P2, d)
                        ch.append(e is not None and e != b)
                    anych |= any(ch)
                    if kind == 'G':
                        tab[legal][all(ch)] += 1
                        if pos == max(p for k2, p in outs if k2 == 'G'):
                            top[all(ch)] += 1
                        else:
                            gaps.setdefault(pos - d, [0, 0])[all(ch)] += 1
                some[legal][anych] += 1
    print("per (instance,g,d) G-coordinate changes E_d [unchanged, changed]:", tab)
    print("per (instance,d) some outside coordinate changes E_d [none, some]:", some)
    print('largest outside G coordinate [unchanged, changed]:', top)
    print('non-largest g, by g - d:', sorted(gaps.items()))
    assert top[0] == 0 and top[1] > 0, top
    assert tab[True][0] > 0, 'single-g failures expected'
    assert some[True][0] == 0 and some[False][0] == 0, some


if __name__ == "__main__":
    main()
