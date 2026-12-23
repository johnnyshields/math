r"""Paper labels `eq:capped-core-quotient`, `prop:noncell-realization` (strengthened induction, matched windows).

What the literal capped-core quotient needs beyond the list-level induction, measured on actual
composites `J o_nu U` with `nu` an empty or ordinary-(a) coincident mark of phase `s`, period `q`,
width `w`, and `R = span J`, so that `span E = R q + w`.

(1) AGREEMENT OFF THE CLASSES.  The empty-width statement `AgreesOffMark` (`x % q != 0` reads the
word of the mark at `x % q`) is the wrong shape at positive width.  The correct reading: for
`0 < x < span E` with `r = x % q` outside `{0, s}`, `x in X_E` iff the position `r` (when `x < R q`)
or `q + r` (when `x >= R q`) lies in `X_U`, and `x in Y_E` iff `r in Y_U`.  Asserted over every
composite, and the naive `AgreesOffMark` form is shown to FAIL at positive width.

(2) DESCENT.  If `E = zeta o V1`, `U = zeta o V2` with `zeta` empty or coincident of period `d`, the
matched end windows of `(E, U)` at `d q'` give the matched end windows of `(V1, V2)` at `q'`
(inclusion form, first end and half-turn end), so the windows descend through the recursion.

(3) PHASE UNIQUENESS.  For a literal composite `E = nu o J'` with `nu` positive coincident of phase
`s`, the only `tau` in `(0, w)` at which the residue class of `E` is `q` times the lists of a
connected diagram of span `R` is `tau = s`.

(4) ORIENTATION.  The matched windows of `E = rot(nu o J)` against `nu.E` hold only when `E` is again
a literal composite through `nu` itself (counted; failures printed and asserted absent).
"""
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, rotate  # noqa: E402
from _mark_builders import betas, diagrams, marks  # noqa: E402
from check_positive_quotient_recursion import status  # noqa: E402


def sp(D):
    cs = [j - i for i, j in D]
    return max(cs) - min(cs) + 1


def end_window(XE, YE, XU, YU, q):
    return (all(x in XU for x in XE if 0 < x < q) and all(y in YE for y in YU))


def matched(E, U, q):
    XE, YE = betas(E)
    XU, YU = betas(U)
    XR, YR = betas(rotate(E))
    XUR, YUR = betas(rotate(U))
    return end_window(XE, YE, XU, YU, q) and end_window(XR, YR, XUR, YUR, q)


def check_agreement(cnt):
    for U in diagrams(7, 2):
        for om in marks(U):
            st = status(om)
            if st[0] == 'other':
                continue
            q, w, s = om.period, om.width, st[1]
            XU, YU = betas(om.inner)
            for J in diagrams(4, 2):
                R = sp(J)
                E = compose(J, om)
                XE, YE = betas(E)
                assert sp(E) == R * q + w
                for x in range(1, sp(E)):
                    r = x % q
                    if r == 0 or (w > 0 and r == s):
                        continue
                    pos = r if x < R * q else q + r
                    assert (x in XE) == (pos in XU)
                    assert (x in YE) == (r in YU)
                    cnt['agree-checked'] += 1
                # the empty-width form, and its failure at positive width
                for x in range(1, sp(E)):
                    r = x % q
                    if r == 0:
                        continue
                    naive = (x in XE) == (r in XU)
                    if w == 0:
                        assert naive
                    elif not naive:
                        cnt['naive-AgreesOffMark-fails-positive'] += 1


def check_descent(cnt):
    for U0 in diagrams(6, 2):
        for zeta in marks(U0):
            st = status(zeta)
            if st[0] == 'other':
                continue
            d = zeta.period
            for V1 in diagrams(3, 2):
                E = compose(V1, zeta)
                for V2 in diagrams(3, 2):
                    U = compose(V2, zeta)
                    for q1 in range(1, 5):
                        if matched(E, U, d * q1):
                            cnt['descent-hyp'] += 1
                            assert matched(V1, V2, q1), (sorted(zeta.inner), sorted(V1), sorted(V2), q1)
                            cnt['descent-ok'] += 1


def check_uniqueness(cnt):
    lib = {}
    for D in diagrams(10, 1):
        X, Y = betas(D)
        lib.setdefault((tuple(sorted(X)), tuple(sorted(Y))), D)
    for U in diagrams(10, 2):
        for om in marks(U):
            st = status(om)
            if st[0] != 'a':
                continue
            q, w, s = om.period, om.width, st[1]
            for J in diagrams(3, 2):
                R = sp(J)
                E = compose(J, om)
                XE, YE = betas(E)
                for tau in range(1, w):
                    XJ = tuple(sorted((x - tau) // q for x in XE if (x - tau) % q == 0))
                    YJ = tuple(sorted((y - tau) // q for y in YE if (y - tau) % q == 0))
                    D = lib.get((XJ, YJ))
                    if D is not None and sp(D) == R:
                        assert tau == s, (sorted(om.inner), sorted(J), s, tau)
                        cnt['unique-quot-at-s'] += 1
                    elif tau != s:
                        cnt['no-quot-off-s'] += 1


def check_orientation(cnt):
    for U in diagrams(7, 2):
        for om in marks(U):
            st = status(om)
            if st[0] == 'other':
                continue
            q = om.period
            lits = {}
            for J in diagrams(4, 2):
                lits[frozenset(compose(J, om))] = True
            for J in diagrams(4, 2):
                E = rotate(compose(J, om))
                if matched(E, om.inner, q):
                    cnt['rot-windows-hold'] += 1
                    if frozenset(E) in lits:
                        cnt['rot-windows-hold-and-literal'] += 1
                    else:
                        cnt['rot-windows-hold-NOT-literal'] += 1


def main():
    cnt = Counter()
    check_agreement(cnt)
    check_descent(cnt)
    check_uniqueness(cnt)
    check_orientation(cnt)
    for k, v in sorted(cnt.items()):
        print(v, k)
    assert cnt['agree-checked'] > 1000 and cnt['naive-AgreesOffMark-fails-positive'] > 0
    assert cnt['descent-ok'] == cnt['descent-hyp'] > 20
    assert cnt['unique-quot-at-s'] > 50
    assert cnt['rot-windows-hold-NOT-literal'] == 0, "orientation: windows hold for a non-literal rotation"
    print("ALL PASS")


if __name__ == "__main__":
    main()
