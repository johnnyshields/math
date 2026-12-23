r"""Paper section `app:aligned` (Aligned reconstruction before minimality), `prop:noncell-realization`
positive case (eq:phi, eq:exact-corner-transport, eq:positive-section).

Which legal positive coincident marks (E, W, v) can be the fine mark of a SOURCE-MINIMAL chart?
The Lean definition (GluingCore.Chart.IsSourceMinimal) is taken at the DIAGRAM H: the chart is
proper legal, is a chart of H (H is a translate of D o_omega E), and its score (width of the mark,
span of the inner) is lexicographically least among ALL proper legal charts of H.

Own construction: for every positive coincident legal mark (E, w, v) of the census of
check_dichotomy_exhaustive (36 marks) and every connected skew J of 2..5 cells, H = J o E (union of
the translates E + c v + i(1,1) over the cells (i, i+c) of J).  Every proper legal chart of H is
enumerated from H alone: an inner E0 is a connected skew subset of H through the southwest cell of
the lowest content (that cell lies in some copy); a mark (w', v') of E0 is legal (conditions I-IV);
the admissible translates are T = {o : E0 + o <= H, o_1 - o_0 = c q}; a connected skew D' with at
least two cells containing the origin and covering H by its translates is searched among the subsets
of T.  Reports, per mark: v_0 + r(E), calibration coordinate (check_positive_section.run/classify),
and whether the chart (J, E, w, v) is source-minimal for some H (and for some H with a noncell fine
interior, the hypothesis NoncellInterior).
"""
import random
import sys
from itertools import combinations

from check_row_probe_caps import legal_marks, is_skew, connected, normalize, content
from check_dichotomy_exhaustive import shapes
from check_positive_section import run, classify
from check_common_betas_original import shapes_c

_marks_cache = {}
HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20
EMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 9


def marks_of(E):
    E = normalize(E)
    if E not in _marks_cache:
        _marks_cache[E] = legal_marks(E)
    return _marks_cache[E]


def span(E):
    cs = [content(x) for x in E]
    return max(cs) - min(cs) + 1


def compose(J, E, v):
    cells = set()
    for (i, j) in J:
        c = j - i
        o = (c * v[0] + i, c * v[1] + i)
        for (a, b) in E:
            cells.add((a + o[0], b + o[1]))
    return cells


def noncell_interior(J):
    S = {x for x in J if (x[0], x[1] + 1) in J}
    seen = set()
    for s in S:
        if s in seen:
            continue
        comp = {s}; st = [s]
        while st:
            a, b = st.pop()
            for d in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                y = (a + d[0], b + d[1])
                if y in S and y not in comp:
                    comp.add(y); st.append(y)
        seen |= comp
        if len(comp) >= 2:
            return True
    return False


def subsets_through(H, s, cap):
    """Connected subsets of H containing s, of size 2..cap."""
    nb = lambda x: [(x[0] + a, x[1] + b) for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1))
                    if (x[0] + a, x[1] + b) in H]
    layer = {frozenset([s])}; out = []
    for size in range(2, cap + 1):
        new = set()
        for S in layer:
            for x in S:
                for y in nb(x):
                    if y not in S:
                        new.add(S | {y})
        layer = new
        out.extend(layer)
    return out


def charts_of(H):
    """Scores (w, span E) of every proper legal chart of the diagram H."""
    H = set(H)
    lo = min(content(x) for x in H)
    s = (min(x[0] for x in H if content(x) == lo),)
    s = (s[0], s[0] + lo)
    assert s in H
    RW = max(x[0] for x in H) - min(x[0] for x in H)
    CW = max(x[1] for x in H) - min(x[1] for x in H)
    scores = set()
    cap = min(len(H) - 1, 14)
    for E0 in subsets_through(H, s, cap):
        if not (is_skew(E0) and connected(E0)):
            continue
        for w, v, ph in marks_of(E0):
            q = v[1] - v[0]
            T = []
            for dx in range(-RW, RW + 1):
                for dy in range(-CW, CW + 1):
                    if (dy - dx) % q == 0 and all((a + dx, b + dy) in H for a, b in E0):
                        T.append((dx, dy))
            if (0, 0) not in T or len(T) < 2:
                continue
            Dmax = {}
            for (dx, dy) in T:
                c = (dy - dx) // q
                Dmax[(dx - c * v[0], dx - c * v[0] + c)] = (dx, dy)
            org = (0, 0)
            assert org in Dmax
            others = [x for x in Dmax if x != org]
            if len(others) > 10:
                subs = [others]
            else:
                subs = [list(c) for r in range(1, len(others) + 1) for c in combinations(others, r)]
            for sub in subs:
                D = {org, *sub}
                if len(D) < 2 or not (is_skew(D) and connected(D)):
                    continue
                if compose(D, E0, v) == H:
                    scores.add((w, span(E0)))
                    break
    return scores


def main():
    Es = shapes()
    census = []
    for E in Es:
        r = len({x[0] for x in E})
        for w, v, ph in legal_marks(E):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w:
                continue
            census.append((E, w, v, ph, r))
    print('census marks', len(census))
    assert len(census) == 36, len(census)
    census = [m for m in census if len(m[0]) <= EMAX]
    Js = [J for A in range(2, 6) for J in shapes_c(A)]
    rows = []
    for E, w, v, ph, r in sorted(census, key=lambda m: (len(m[0]), sorted(m[0]), m[1], m[2])):
        # calibration coordinate
        cal = set()
        for seed in range(1, 30):
            phi = run(E, w, v, ph[0], seed)
            if phi:
                cal.add(classify(phi, seed))
                if len(cal) and seed > 4:
                    break
        cal.discard('degenerate')
        kind = ('e' if v[0] + r == 1 else 'h' if v[0] + r == 2 else 'other')
        sm_any = []; sm_nc = []; sm_all = []; tested = 0
        for J in Js:
            H = normalize(compose(J, E, v))
            if len(H) > HMAX or not (is_skew(H) and connected(H)):
                continue
            tested += 1
            mine = (w, span(E))
            sc = charts_of(H)
            assert mine in sc, (sorted(E), w, v, sorted(J))
            if mine == min(sc):
                sm_any.append(sorted(J))
                if noncell_interior(J):
                    sm_nc.append(sorted(J))
            else:
                sm_all.append((sorted(J), min(sc)))
        rows.append((len(E), sorted(E), w, v, ph, v[0] + r, kind, sorted(cal), tested,
                     bool(sm_any), bool(sm_nc), (sm_any or [None])[0], (sm_nc or [None])[0], (sm_all or [None])[0]))
        print(rows[-1], flush=True)
    print('\n|E| w v phases | v0+r | type | calibration | H tested | src-min some H | src-min noncell J')
    for r_ in rows:
        print(r_[0], r_[2], r_[3], r_[4], '|', r_[5], '|', r_[6], '|', r_[7], '|', r_[8], '|',
              'YES' if r_[9] else 'no', '|', 'YES' if r_[10] else 'no')
    bad = [r_ for r_ in rows if r_[9] and r_[6] != 'h']
    print('non-h source-minimal marks:', [(r_[1], r_[2], r_[3]) for r_ in bad])
    print('h marks source-minimal:', sum(1 for r_ in rows if r_[9] and r_[6] == 'h'),
          'of', sum(1 for r_ in rows if r_[6] == 'h'))


if __name__ == '__main__':
    main()
