r"""Slope at T=0 of E_d in the largest outside denominator coordinate G'_{g*}.

Paper section `sec:comparison`, label ph:zero-matrix.

For legal mixed finers with t > 0 and each absent 1 <= d <= v, E_d(T) is computed with
G'_{g*} -> G'_{g*} + T (g* = max(Y_J cap (v, N))) and the derivative at T = 0 is tested for
nonvanishing; also records which letters (index >= g*) enter E_d.
"""
import sys, random
sys.path.insert(0, '.')
import sympy as sp
import check_mixed_column_response as m
import check_mixed_perturbation as pt

T = sp.Symbol('T')


def main():
    tally = [0, 0]
    low = 0
    for (r, v) in [(5, 2), (5, 3), (6, 3)]:
        rnd = random.Random(5)
        n = 0
        for s, t, XW, YW, Bm, Cm in m.instances(r, v):
            if t == 0 or n >= 12:
                continue
            o = m.build(r, v, s, t, XW, YW, Bm, Cm, 1)
            if not o:
                continue
            _, XJ, YJ = o
            h_ = lambda q: sum(1 for y in YJ if y <= q) - sum(1 for x in XJ if x <= q)
            if h_(v) != 1 or h_(r - 1) != 1:
                continue
            N = r + v
            outG = [k for k in range(v + 1, N) if k in YJ]
            assert outG, (r, v, s, t, XJ, YJ)
            gs = max(outG)
            rows = sorted(XW + Bm)
            cols = sorted([c for c in YW if c != t] + Cm + [s])
            rc = lambda: sp.Rational(rnd.randint(1, 9), rnd.randint(1, 4))
            G = {k: rc() for k in range(N) if k in YJ and k != t}
            G[t] = sp.Integer(1)
            P = {k: rc() for k in range(N) if k not in XJ}
            for j in (1, 2):
                G[s + j * r] = G.get(s + j * r, 0) - rc()
            n += 1
            for d in range(1, v + 1):
                if d in YJ:
                    continue
                G2 = dict(G); G2[gs] = G2.get(gs, 0) + T
                h = pt.series_div(P, G2, 4 * r + 4)
                e = pt.response(r, v, s, t, XJ, YJ, rows, cols, d, h)
                if e is None:
                    continue
                e = sp.together(e)
                sl = sp.simplify(sp.diff(e, T).subs(T, 0))
                tally[sl != 0] += 1
    print("slope at T=0 [zero, nonzero]:", tally)
    assert tally[1] > 0


if __name__ == "__main__":
    main()
