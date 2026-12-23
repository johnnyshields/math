r"""Paper section `app:aligned`, `prop:noncell-realization` positive case (Lean: PositiveNoncellRealization,
SkewRibbonPeriod/Aligned/LiftSection/Reduction.lean).

Do the positive coincident marks of the census (ten-cell w = 3 marks of type e and 'o3', with the w = 2 and
h-type marks as controls) occur as the fine mark chi'.omega of a GENUINE comparison, i.e. a pair (F, H) with
charts satisfying the Lean hypotheses  AlignedSetting n F H chi', FullImageHyp F H chi chi' k b u,
NoncellInterior chi', DistinctPhases false, 0 < u ?

Lean-faithful readings (GluingCore/Composition.lean, Aligned/Statements.lean, AlignedClosing.lean):
  * the outer diagram D of a chart is read in content coordinates; eCell = (1,1); the outer INTERIOR is
    {x in D : x + (1,1) in D}; NoncellInterior chi' = some edge-component of the interior has >= 2 cells,
    which forces D to contain a 2x3 or 3x2 block (>= 6 cells).  (A domino, or any J with <= 5 cells, never.)
  * chi.D has NO x with x + (1,1) in D (a ribbon) and >= 2 cells;  chi.period = k * chi'.period (k >= 2);
    chi.omega.width = b*q + u, chi'.omega.width = u, b < k, u < q.
  * contents:  span(D o E) = span(D) * q + w, hence span(D') = span(D_F) * k + b with span(ribbon) = |D_F|.
IMPLEMENTED: the FullImageHyp numerics, ribbon, NoncellInterior, u > 0, coincident phases (census), charts of F and H
by composition (compose(D, E, v) == parent), F.card = n, cellSchur F = cellSchur H (F = H as a diagram here),
absence of a proper chart with a row or column inner on F (a part of AlignedSetting), source-minimality of chi'
restricted to charts whose inner has <= CAP cells.
NOT IMPLEMENTED: JLower n (a hypothesis about all smaller areas), the "no line-inner chart" clause for the whole
Schur class (only F, H are tested), full source-minimality (charts with large inners), FullImageData (existence
of P, L with Phi_eta(P) = L s_E: the unknown content of the proposition).
Comparisons searched: NESTED ones, F = H as a diagram, F = D_F o_omega G with G = X o_eta E.
Usage: python3 check_positive_branch_comparison.py [selector] ; selector in w3e w3o3 w3h w2e w2h.
"""
import inspect, re, sys, time
_ARGS = sys.argv[1:]; sys.argv = sys.argv[:1]
from itertools import combinations
import check_row_probe_caps as crc
from check_row_probe_caps import is_skew, connected, normalize, content
from check_dichotomy_exhaustive import shapes
from check_common_betas_original import shapes_c, schur
import check_positive_branch_marks as bm

CAP = 10
_src = inspect.getsource(crc.legal_marks).replace('def legal_marks(E):', 'def legal_marks_w(E, WSET):').replace(
    'for w in range(1, N):', 'for w in WSET:')
exec(_src, crc.__dict__)
legal_marks_w = crc.legal_marks_w


def interior(D):
    return {x for x in D if (x[0] + 1, x[1] + 1) in D}


def comps_adj(S):
    seen = set(); out = []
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
        seen |= comp; out.append(comp)
    return out


def noncell_interior(D):
    return any(len(c) >= 2 for c in comps_adj(interior(D)))


def is_ribbon(D):
    return not interior(D)


def span(S):
    cs = [content(x) for x in S]
    return max(cs) - min(cs) + 1


def lines_through(H, s):
    out = []
    for dx, dy in ((0, 1), (1, 0)):
        L = [s]
        while (L[-1][0] + dx, L[-1][1] + dy) in H:
            L.append((L[-1][0] + dx, L[-1][1] + dy))
            if len(L) >= 2 and len(L) <= len(H) // 2:
                out.append(frozenset(L))
    return out


def placed_shapes(H, s, cap):
    Hs = set(H); out = []
    for A in range(2, cap + 1):
        for Sh in shapes_c(A):
            for c in Sh:
                t = (s[0] - c[0], s[1] - c[1])
                P = frozenset((a + t[0], b + t[1]) for a, b in Sh)
                if P <= Hs:
                    out.append(P)
    return list(set(out))


def scores(H, kind):
    s0 = bm.subsets_through
    H = set(H)
    lo = min(content(x) for x in H)
    s = (min(x[0] for x in H if content(x) == lo),)
    s = (s[0], s[0] + lo)
    bm.subsets_through = (lambda HH, ss, cap: lines_through(H, s)) if kind == 'line' else \
        (lambda HH, ss, cap: placed_shapes(H, s, CAP))
    try:
        return bm.charts_of(H)
    finally:
        bm.subsets_through = s0


def lean_type(E, v):
    r = len({x[0] for x in E})
    return {1: 'e', 2: 'h'}.get(v[0] + r, 'o%d' % (v[0] + r))


def ribbons(m):
    return [D for D in shapes_c(m) if is_ribbon(D)]


def nested(E, w, v, ph, Xmax, Dmax):
    q = v[1] - v[0]; u = w
    res = []
    for mx in range(2, Xmax + 1):
        for X in shapes_c(mx):
            R = span(X)
            G = bm.compose(X, E, v)
            if not (is_skew(G) and connected(G)):
                continue
            Gn = normalize(G)
            for k in range(2, R + 1):
                b = R - k
                if not 0 <= b < k:
                    continue
                for (w2, v2, ph2) in legal_marks_w(Gn, [b * q + u]):
                    if v2[1] - v2[0] != k * q:
                        continue
                    for md in range(2, Dmax + 1):
                        for D1 in ribbons(md):
                            H = bm.compose(D1, Gn, v2)
                            if not (is_skew(H) and connected(H)):
                                continue
                            s_ = v2[0] - k * v[0]
                            Dp = set()
                            for (i, j) in D1:
                                c = j - i
                                for (ix, jx) in X:
                                    cx = jx - ix
                                    ii = i + c * s_ + ix
                                    Dp.add((ii, ii + c * k + cx))
                            if normalize(bm.compose(Dp, E, v)) != normalize(H):
                                continue
                            res.append((X, k, b, D1, Gn, v2, ph2, frozenset(Dp), normalize(H)))
    return res


def main():
    sel = _ARGS[0] if _ARGS else 'w3e'
    Xmax = int(_ARGS[1]) if len(_ARGS) > 1 else 3
    Dmax = int(_ARGS[2]) if len(_ARGS) > 2 else 2
    w_want = int(sel[1]); ty = sel[2:]
    for E in sorted(shapes(), key=lambda E: (len(E), sorted(E))):
        for w, v, ph in legal_marks_w(E, range(w_want, w_want + 1)):
            if ph is None or ph[0] != ph[1] or not 0 < ph[0] < w or w != w_want:
                continue
            if lean_type(E, v) != ty or (w == 3 and len(E) != 10):
                continue
            q = v[1] - v[0]
            t0 = time.time()
            comps = nested(E, w, v, ph, Xmax, Dmax)
            nonc = [c for c in comps if noncell_interior(c[7])]
            print('MARK |E|=%d w=%d v=%s ph=%s type=%s q=%d rows=%d: nested comparisons %d, with NoncellInterior(chi\') %d (%.0fs)'
                  % (len(E), w, v, ph, ty, q, len({x[0] for x in E}), len(comps), len(nonc), time.time() - t0), flush=True)
            for (X, k, b, D1, G, v2, ph2, Dp, H) in nonc[:3]:
                assert is_ribbon(D1) and len(D1) >= 2 and 2 <= k and b < k and w < q
                assert span(Dp) == len(D1) * k + b
                line = scores(H, 'line'); sm = scores(H, 'placed')
                mine = (w, span(E))
                print('   |H|=%d |D\'|=%d X=%s k=%d b=%d D_F=%s v_G=%s  line-inner charts of H: %s; best chart score with inner<=%d cells: %s; mine %s %s'
                      % (len(H), len(Dp), sorted(X), k, b, sorted(D1), v2, sorted(line), CAP, min(sm) if sm else None, mine,
                         'SOURCE-MINIMAL(partial)' if sm and min(sm) == mine else 'NOT-MINIMAL' if sm and min(sm) < mine else '?'), flush=True)
                print('   exact: F=H=compose(D_F,G,v_G); E=%s; G=X o E' % sorted(E), flush=True)
            if w == 3 and not nonc:
                print('   no nested noncell comparison within search bounds')


main()
