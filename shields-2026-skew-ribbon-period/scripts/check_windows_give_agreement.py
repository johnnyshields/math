r"""Paper section `app:aligned` (`prop:noncell-realization`, `eq:capped-core-quotient`).

List-level model of `WindowsGiveAgreement` (SkewRibbonPeriod/Aligned/LiftSection/InductionStatement.lean):
a connected skew E of span R q, an empty-width inner U of period q, the matched end windows of E
against U (first end and half-turn), and the zero residue class ListQuot E q J for some connected
skew J.  Asserted: (1) every literal composite J o_eta U satisfies windows, ListQuot and agreement
off the multiples of q (so the model reads the lists correctly); (2) there is a connected E,
already at R = 2, satisfying windows and ListQuot whose lists disagree with U off the multiples of
q, so the matched windows plus ListQuot alone do not determine AgreesOffMark (the middle residues
are not covered by the windows, and the supplied composition is what carries them).
These are checks on enumerated shapes of bounded size, not a proof.
"""
import itertools

from check_row_probe_caps import betas, connected, is_skew, legal_marks, normalize
from check_end_window_lists import compose


def shapes(maxrows, maxw):
    out = set()
    def rec(rows):
        if rows:
            cells = {(-k, j) for k, (a, b) in enumerate(rows) for j in range(a, b + 1)}
            D = normalize(cells)
            if is_skew(D) and connected(D):
                out.add(D)
        if len(rows) == maxrows:
            return
        for b in range(0, maxw + 1):
            for a in range(0, b + 1):
                if rows and not (a <= rows[-1][0] and b <= rows[-1][1]):
                    continue
                if rows and not (a <= rows[-1][1]):
                    continue
                rec(rows + [(a, b)])
    rec([])
    return out


def lists(D):
    x, z = betas(D)
    return frozenset(x), frozenset(z), x[0]


def window(XE, YE, XU, YU, q):
    return all(x in XU for x in XE if 0 < x < q) and YU <= YE


def rot(D):
    return normalize({(-i, -j) for i, j in D})


def matched(E, U, q):
    XE, YE, _ = lists(E)
    XU, YU, _ = lists(U)
    rE, rU = rot(E), rot(U)
    XE2, YE2, _ = lists(rE)
    XU2, YU2, _ = lists(rU)
    return window(XE, YE, XU, YU, q) and window(XE2, YE2, XU2, YU2, q)


def listquot(E, q, Jset):
    XE, YE, _ = lists(E)
    key = (frozenset(x // q for x in XE if x % q == 0), frozenset(y // q for y in YE if y % q == 0))
    return key in Jset


def agrees(E, U, q):
    XE, YE, N = lists(E)
    XU, YU, _ = lists(U)
    for x in range(1, N):
        if x % q:
            if (x in XE) != ((x % q) in XU) or (x in YE) != ((x % q) in YU):
                return False
    return True


def main():
    pool = shapes(4, 7)
    byspan = {}
    for D in pool:
        X, Y, N = lists(D)
        byspan.setdefault(N, []).append(D)
    Jsets = {R: {(lists(J)[0], lists(J)[1]) for J in byspan.get(R, [])} for R in range(2, 5)}
    Us = []
    for q in (2, 3):
        for U in byspan.get(q, []):
            if any(w == 0 for w, v, ph in legal_marks(U)):
                Us.append((q, U))
    comp = 0
    for q, U in Us:
        for w, v, ph in legal_marks(U):
            if w != 0:
                continue
            for R in (2, 3):
                for J in byspan.get(R, [])[:40]:
                    E = compose(J, U, v)
                    if not (is_skew(E) and connected(E)) or lists(E)[2] != R * q:
                        continue
                    assert matched(E, U, q) and listquot(E, q, Jsets[R]) and agrees(E, U, q), (U, J, v)
                    comp += 1
    assert comp > 20, comp
    r2 = 0
    bad = None
    for q, U in Us:
        for R in (2, 3, 4):
            for E in byspan.get(R * q, []):
                if matched(E, U, q) and listquot(E, q, Jsets[R]):
                    ok = agrees(E, U, q)
                    if R == 2:
                        r2 += 1
                    if not ok and (bad is None or len(E) < len(bad[3])):
                        bad = (q, R, sorted(U), sorted(E))
    print("composites", comp, "R=2 cases", r2)
    print("counterexample (q, R, U, E):", bad)
    assert bad is not None, "no middle counterexample found"


if __name__ == "__main__":
    main()
