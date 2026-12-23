r"""A single outside coordinate changes the mixed response [u^1] Theta_d at t > 0.

Paper section `sec:comparison`, labels ph:source-chart, ph:mixed-flags.

The chart point is a random rational assignment of the coordinates: low coordinates of G' (present
columns k <= v, k != t), low coordinates of P' (missing rows k <= v), outside coordinates of G' and
P' (positions v < k < N), and the returned shift sum_j R_j x^(s + j r) subtracted from G'.  The
alphabet is h = P'/G'.  For each absent column d the response E_d = [u^1] Theta_d is computed from
h by the left-record formula of check_mixed_column_response.py, and each outside coordinate is
perturbed in turn.  The tally records, per kind and position, whether E_d changes.
"""
import sys, random
sys.path.insert(0, '.')
import sympy as sp
import check_mixed_column_response as m


def series_div(P, G, n):
    out = []
    for k in range(n):
        v = P.get(k, 0) - sum(G.get(j, 0) * out[k - j] for j in range(1, k + 1))
        out.append(v / G[0])
    return out


def response(r, v, s, t, XJ, YJ, rows, cols, d, h):
    k = len(rows)
    hh = lambda kk: h[kk] if kk >= 0 else sp.Integer(0)
    D = [sp.Matrix(k, k, lambda i, j: hh(n * r + rows[i] - cols[j])) for n in range(2)]
    if D[0].det() == 0:
        return None
    D0i = D[0].inv()
    l0 = D0i.row(cols.index(s))
    l1 = (-D0i * D[1] * D0i).row(cols.index(s))
    return sum(l0[i] * hh(r + rows[i] - d) + l1[i] * hh(rows[i] - d) for i in range(k))


def main():
    tally = {}
    for (r, v) in [(5, 2), (5, 3), (6, 3)]:
        rnd = random.Random(7)
        seen = {}
        for s, t, XW, YW, Bm, Cm in m.instances(r, v):
            if t == 0 or seen.get((r, v, t), 0) >= 6:
                continue
            o = m.build(r, v, s, t, XW, YW, Bm, Cm, 1)
            if not o:
                continue
            _, XJ, YJ = o
            height = lambda q: sum(1 for y in YJ if y <= q) - sum(1 for x in XJ if x <= q)
            if height(v) != 1 or height(r - 1) != 1:
                continue
            N = r + v
            rows = sorted(XW + Bm)
            cols = sorted([c for c in YW if c != t] + Cm + [s])
            rnd_c = lambda: sp.Rational(rnd.randint(1, 9), rnd.randint(1, 4))
            G = {k: rnd_c() for k in range(0, N) if k in YJ and k != t}
            G[t] = sp.Integer(1)
            Pc = {k: rnd_c() for k in range(0, N) if k not in XJ}
            for j in (1, 2):
                G[s + j * r] = G.get(s + j * r, 0) - rnd_c()
            outG = [k for k in range(v + 1, N) if k in YJ]
            outP = [k for k in range(v + 1, N) if k not in XJ]
            def E(Gd, Pd, d):
                h = series_div(Pd, Gd, 4 * r + 4)
                return response(r, v, s, t, XJ, YJ, rows, cols, d, h)
            ds = [d for d in range(-1, v + 1) if d not in YJ and d != 0]
            if not ds:
                continue
            base = {d: E(G, Pc, d) for d in ds}
            if any(b is None for b in base.values()):
                continue
            seen[(r, v, t)] = seen.get((r, v, t), 0) + 1
            for d in ds:
                for kind, pos in [('G', g) for g in outG] + [('P', p) for p in outP]:
                    G2, P2 = dict(G), dict(Pc)
                    (G2 if kind == 'G' else P2)[pos] = (G2 if kind == 'G' else P2).get(pos, 0) + 1
                    e2 = E(G2, P2, d)
                    ch = e2 is not None and e2 != base[d]
                    if kind == 'G' and d >= 1:
                        tally.setdefault(('G', 'd>=1'), [0, 0])[ch] += 1
                    tally.setdefault((kind, 'abs', pos), [0, 0])[ch] += 1
                    tally.setdefault((kind, 'rel', pos - d), [0, 0])[ch] += 1
                    tally.setdefault((kind, 'all'), [0, 0])[ch] += 1
                # any-change over all outside coords
                anych = False
                for kind, pos in [('G', g) for g in outG] + [('P', p) for p in outP]:
                    pass
    # every outside denominator coordinate changes E_d at every absent d >= 1
    assert tally[('G', 'd>=1')][0] == 0 and tally[('G', 'd>=1')][1] > 20, tally
    print("outside G coordinate changes E_d at every absent d >= 1:", tally[('G', 'd>=1')])


if __name__ == "__main__":
    main()
