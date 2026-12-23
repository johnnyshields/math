"""The cap-to-first-marked edge on literal all-east sources.

For a legal mark `(E, W, v, a)` of period `p` and width `w >= 2` (middle phases `(s, 0)`, `s < w`) and
the horizontal row of `M >= 2` cells, the composite `F` is an all-east source with terminal start `c`
and span `d = w - c`.  With random rational raw letters the script builds the own normalized wholes of
`F` and its half-turn and the windows `I_sigma` (site 0) and `Z_sigma` (site 1), reads the source as its
own mate, and tests the facts the formalized ceiling consumes:

 (src)     `Z_f = I_f` (the forward source change vanishes) and the turned change `Z_t - I_t` is
           supported on the first row;
 (zero)    the first-row entries `z_f = (Z_f - I_f)_{0,d}` and `z_t = (Z_t - I_t)_{0,d}` have product
           zero, and `z_f + z_t = (Z_t - I_t)_{0,d}`: one of the two readings has no first-row corner
           (`hzero` of `all_east_cap_edge_ceiling`);
 (ceiling) `(Z_sigma - I_sigma)_{ij} = 0` for `i >= 1` and `j - i >= d` (the conclusion of
           `all_east_cap_edge_ceiling`);
 (energy)  `sum_i x_i^2 = (Z_f - Z_t)_{0,d} sum_i x_i` for the diagonal `x_i` of `T_d (Z_f - I_f)`
           (the conclusion of `cap_edge_energy`), and the same for the turned reading with the
           opposite sign of the coefficient.

Paper section: `subsec:private-suffix-e31`.  The mate is the source itself, so this checks that the
hypotheses of the formalized ceiling are met by the real instances and that its conclusions hold there;
it does not test a changing mate, and none is known (`check_all_east_mates.py`).  No Lean data is read.
"""
import random
import sys
from fractions import Fraction
from check_slot_residual_cut import shapes, marks, compose, norm, span, row, skew
from check_all_east_chain import rotate, phase_bound, normalized_whole, win, sub, mul, shift_mat


def main(max_cells=8, Ms=(2, 3, 4), seed=5):
    random.seed(seed)
    seen = set()
    stats = {}
    for n_cells in range(5, max_cells + 1):
        for E in shapes(n_cells):
            E = norm(E)
            if E in seen or not skew(E):
                continue
            seen.add(E)
            try:
                ms = marks(E)
            except AssertionError:
                continue
            for mk in ms:
                if mk.case != 'a' or mk.w < 2 or not mk.W:
                    continue
                sph, tph = phase_bound(mk)
                if tph != 0 or not (1 <= sph < mk.w):
                    continue
                p, w = mk.p, mk.w
                for M in Ms:
                    F = compose(row(M), mk)
                    n = span(F)
                    if n != M * p + w:
                        continue
                    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
                    try:
                        _, Qf = normalized_whole(F, rawv)
                        _, Qt = normalized_whole(rotate(F), rawv)
                    except StopIteration:
                        continue
                    I_f, Z_f = win(Qf, 0, w), win(Qf, p, w)
                    I_t, Z_t = win(Qt, 0, w), win(Qt, p, w)
                    Dm = sub(Z_f, Z_t)
                    lastcol = [r for r in range(w + 1) if Dm[r][w] != 0]
                    if not lastcol:
                        continue
                    c = min(lastcol)
                    d = w - c
                    if not (1 <= c < w):
                        continue
                    Xf, Xt = sub(Z_f, I_f), sub(Z_t, I_t)
                    res = {'M': M, 'c<=d': c <= d}
                    res['src'] = all(x == 0 for r in Xf for x in r) and all(
                        x == 0 for i in range(1, w + 1) for x in Xt[i])
                    zf, zt = Xf[0][d], Xt[0][d]
                    res['zero'] = (zf * zt == 0) and (zf + zt == Xt[0][d])
                    res['ceiling'] = all(
                        X[i][j] == 0 for X in (Xf, Xt) for i in range(1, w + 1)
                        for j in range(w + 1) if j - i >= d)
                    T = shift_mat(w, d)
                    cc = Dm[0][d]
                    ok = True
                    for X, sgn in ((Xf, 1), (Xt, -1)):
                        TX = mul(T, X)
                        diag = [TX[i][i] for i in range(w + 1)]
                        if sum(x * x for x in diag) != sgn * cc * sum(diag):
                            ok = False
                    res['energy'] = ok
                    key = tuple(sorted(res.items()))
                    stats[key] = stats.get(key, 0) + 1
    return stats


if __name__ == '__main__':
    st = main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
    total = sum(st.values())
    for k, v in sorted(st.items(), key=lambda kv: -kv[1]):
        print(v, dict(k))
    assert total, 'no instance'
    for k in st:
        d = dict(k)
        assert d['src'] and d['zero'] and d['ceiling'] and d['energy'], d
    print('instances', total)
    print('PASS')
