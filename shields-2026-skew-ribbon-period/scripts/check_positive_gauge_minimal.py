r"""Paper section `app:aligned`, `prop:noncell-realization` positive case (eq:phi, eq:positive-section).

Source-minimality of the 10-cell w = 3 positive coincident marks of type e and of type 'neither'
(v_0 + r(E) = 1 and 3), for parents H = J o E with J a connected skew diagram of 2 cells (|H| = 20).
Reuses the chart enumerator of check_positive_branch_marks (SHARED instrument).
Reports whether (J, E, w, v) is source-minimal for H (score (w, span E) least among all proper legal charts).
"""
import sys
from check_positive_branch_marks import compose, charts_of, span
from check_row_probe_caps import legal_marks, is_skew, connected, normalize
from check_dichotomy_exhaustive import shapes
from check_common_betas_original import shapes_c

def main():
    out = []
    for E in shapes():
        if len(E) != 10:
            continue
        r = len({x[0] for x in E})
        for w, v, ph in legal_marks(E):
            if w != 3 or ph is None or ph[0] != ph[1] or not 0 < ph[0] < w:
                continue
            k = v[0] + r
            if k == 2:
                continue
            for J in shapes_c(2):
                H = normalize(compose(J, E, v))
                if not (is_skew(H) and connected(H)):
                    print('H not skew/connected', sorted(E), v, sorted(J)); continue
                sc = charts_of(H)
                mine = (w, span(E))
                assert mine in sc
                print(sorted(E), w, v, 'k=%d' % k, sorted(J), 'min', min(sc), 'mine', mine,
                      'SOURCE-MINIMAL' if mine == min(sc) else 'not', flush=True)
                out.append(mine == min(sc))
    print('any source-minimal:', any(out), 'of', len(out))
    assert any(out)
main()
