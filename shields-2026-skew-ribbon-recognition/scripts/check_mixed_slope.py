r"""Index structure of the first-order change of the mixed response under G'_g -> G'_g + T.

Paper section `sec:comparison`, labels ph:source-chart, ph:mixed-flags.
For tested mixed instances: (a) det D0 is T-independent (although D0 itself can contain h_n with n >= g); (b) E_d has a T-free denominator; the table printed first maps g-d to [#constant, #nonconstant].
E_d need not be affine in T and is constant in T for some (g,d) with g-d = 1.
"""
import sys, random
sys.path.insert(0, '.')
import sympy as sp
import check_mixed_column_response as m
import check_mixed_perturbation as pt

def main():
    n_a = n_b = 0
    maxdeg = 0
    tab = {}
    for (r, v) in [(5, 2), (5, 3), (6, 3)]:
        rnd = random.Random(7)
        seen = 0
        for s, t, XW, YW, Bm, Cm in m.instances(r, v):
            if t == 0 or seen >= 8:
                continue
            o = m.build(r, v, s, t, XW, YW, Bm, Cm, 1)
            if not o:
                continue
            _, XJ, YJ = o
            N = r + v
            rows = sorted(XW + Bm)
            cols = sorted([c for c in YW if c != t] + Cm + [s])
            outG = [k for k in range(v + 1, N) if k in YJ]
            if not outG:
                continue
            seen += 1
            rnd_c = lambda: sp.Rational(rnd.randint(1, 9), rnd.randint(1, 4))
            G = {k: rnd_c() for k in range(0, N) if k in YJ and k != t}
            G[t] = sp.Integer(1)
            Pc = {k: rnd_c() for k in range(0, N) if k not in XJ}
            for j in (1, 2):
                G[s + j * r] = G.get(s + j * r, 0) - rnd_c()
            T = sp.Symbol('T')
            for g in outG:
                G2 = dict(G); G2[g] = G2.get(g, 0) + T
                h = pt.series_div(Pc, G2, 4 * r + 4)
                hh = lambda kk: h[kk] if kk >= 0 else sp.Integer(0)
                D0 = sp.Matrix(len(rows), len(cols), lambda i, j: hh(rows[i] - cols[j]))
                assert sp.simplify(sp.diff(D0.det(), T)) == 0, (r, v, g)
                n_a += 1
                for d in range(1, v + 1):
                    if d in YJ:
                        continue
                    E = pt.response(r, v, s, t, XJ, YJ, rows, cols, d, h)
                    num, den = sp.fraction(sp.together(E))
                    assert not den.has(T), (r, v, g, d, E)
                    tab.setdefault(g - d, [0, 0])[1 if sp.degree(sp.expand(num), T) >= 1 else 0] += 1
                    n_b += 1
    print(sorted(tab.items()))
    print("det D0 T-independent for", n_a, "(instance,g); E_d has T-free denominator for", n_b, "(instance,g,d); max T-degree", maxdeg)

if __name__ == "__main__":
    main()
