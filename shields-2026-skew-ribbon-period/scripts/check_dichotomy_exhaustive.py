r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Type dichotomy of a positive coincident mark (prop:noncell-realization, eq:positive-section).
Enumerates EVERY connected skew diagram E with at most 10 cells and at most 5 rows (row recursion,
first right end <= 3, each new right end <= previous + 3), every legal mark on E (conditions I-IV,
check_row_probe_caps.legal_marks), and keeps the positive coincident ones (equal phases tau with
0 < tau < w).  Asserts the exact displacement identity v_0 = wr(W) - r(E), wr = number of rows of
the window, and that the dichotomy v_0 in {1 - r(E), 2 - r(E)} FAILS: a legal positive coincident
mark with v_0 not in that set exists (smallest reported, window of three rows).  Also asserts the
dichotomy holds exactly when wr(W) in {1, 2}.
"""
from check_row_probe_caps import legal_marks, is_skew, connected, normalize


def shapes(max_cells=10, max_rows=5):
    out = set()

    def rec(rows, left, right, cells):
        cs = frozenset((-k, j) for k, (a, b) in enumerate(rows) for j in range(a, b + 1))
        out.add(normalize(cs))
        if len(rows) == max_rows:
            return
        for nl in range(left, right + 1):
            for nr in range(max(nl, right - 3), right + 4):
                n = nr - nl + 1
                if cells + n <= max_cells:
                    rec(rows + [(nl, nr)], nl, nr, cells + n)

    for r0 in range(0, 4):
        if r0 + 1 <= max_cells:
            rec([(0, r0)], 0, r0, r0 + 1)
    return [E for E in out if len(E) >= 2 and is_skew(E) and connected(E)]


def window_rows(E, w, v):
    from check_positive_section import window
    ws = window(E, w, v)
    assert ws
    return {len({x[0] for x in W}) for W in ws}


def main():
    Es = shapes()
    total = 0; other = []; dich = 0
    for E in Es:
        r = len({x[0] for x in E})
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w:
                continue
            total += 1
            wrs = window_rows(E, w, v)
            assert wrs == {v[0] + r}, (sorted(E), w, v, wrs)
            if v[0] in (1 - r, 2 - r):
                dich += 1
            else:
                other.append((len(E), sorted(E), w, v, ph))
    other.sort()
    print('shapes', len(Es), 'positive coincident legal marks', total, 'dichotomy holds', dich,
          'fails', len(other))
    print('smallest failure (cells, E, w, v, phases):', other[0])
    assert other, 'expected legal positive coincident marks with v_0 not in {1-r, 2-r}'
    assert all(m[2] >= 3 for m in other)
    print('PASS: v_0 = wr(W) - r(E) always; the dichotomy fails exactly for windows of >= 3 rows')


if __name__ == '__main__':
    main()
