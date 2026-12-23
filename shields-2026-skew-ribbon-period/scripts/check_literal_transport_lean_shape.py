r"""Paper section `app:aligned` (`eq:capped-core-quotient`, `prop:noncell-realization`): the Lean shape
of `LiteralTransport` (Aligned/LiftSection/CoreLiteralTransport.lean).

The Lean statement does not take E to be a composite J o_eta U.  It takes E = chi.omega.E of a
proper legal chart F = D o_omega E (D a column of m >= 2 cells, the Lean `no horizontal edge`
filter; omega of period k q and width b q + u, k >= 2, b < k) with s_F = s_H for H = C o_eta U
(eta a legal ordinary-(a) coincident mark of period q and width u, 0 < tau < u < q, C with a
horizontal-edge component of >= 2 cells), plus PositivePhaseData: a residue phase tau in (0, u)
with the class of the beta lists of E mod q a connected diagram of span R = k + b.

Enumerated here: H = C o_eta U (C <= CMAX cells, U <= UMAX cells), F = D o_omega E over every
connected E (<= EMAX cells), every legal mark omega of E and m in {2, 3}; instances are the pairs
with equal skew Schur functions (so `cellSchur F = cellSchur H`) and the Lean arithmetic.  For each
it asserts, for E, that some nu in {eta, eta*} has both window inclusions and E is a translate of
nu o A for a connected A of span R (A searched over <= AMAX cells).

NOT enforced (not decidable at this size, and each only shrinks the instance set): source-minimality
of the chart of H, JLower / no-proper-line-inner-chart for F, and the existence of the
FullImageData polynomial P.  A reported failure is therefore a counterexample to the Lean
hypotheses only up to those three.
"""
import sys
import time

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, normalize, rotated_mark, schur, span, is_connected_skew  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402
from check_positive_residue_lists import feasible_class, windows  # noqa: E402

CMAX, UMAX, EMAX, AMAX, FMAX = 4, 10, 12, 6, 26
ABLATE = '--no-schur' in sys.argv
DEADLINE = time.time() + 540


def column(m):
    return frozenset((i, 0) for i in range(m))


def noncell_interior(C):
    Z = {(i, j) for i, j in C if (i, j + 1) in C}
    seen = set()
    for c in Z:
        if c in seen:
            continue
        comp, stack = {c}, [c]
        while stack:
            i, j = stack.pop()
            for d in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                n = (i + d[0], j + d[1])
                if n in Z and n not in comp:
                    comp.add(n)
                    stack.append(n)
        seen |= comp
        if len(comp) >= 2:
            return True
    return False


def main():
    outers = list(diagrams(CMAX, 2))
    Hdict = {}
    for U in diagrams(UMAX, 2):
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            if not (s == t and mk.case == 'a' and 0 < s < mk.width < mk.period):
                continue
            for C in outers:
                if not noncell_interior(C):
                    continue
                try:
                    H = compose(C, mk)
                except AssertionError:
                    continue
                if len(H) > FMAX or not is_skew_connected(H):
                    continue
                Hdict.setdefault((len(H), schur(normalize(H))), []).append((mk, C))
    print("H candidates:", sum(map(len, Hdict.values())), "schur classes:", len(Hdict), flush=True)

    Acache = {}

    def As(R):
        if R not in Acache:
            Acache[R] = [A for A in diagrams(AMAX, 1) if span(A) == R] if R > 1 else []
        return Acache[R]

    n_inst = n_ok = 0
    bad = []
    nF = 0
    for E in diagrams(EMAX, 5):
        if time.time() > DEADLINE:
            print("deadline reached")
            break
        XE, YE = betas(E)
        for om in marks(E):
            if not om.lower:
                continue
            P, W = om.period, om.width
            for m in (2, 3):
                try:
                    F = compose(column(m), om)
                except AssertionError:
                    continue
                if len(F) > FMAX or not is_skew_connected(F):
                    continue
                nF += 1
                key = (len(F), schur(normalize(F)))
                if ABLATE:
                    cands = [x for v in Hdict.values() for x in v]
                elif key in Hdict:
                    cands = Hdict[key]
                else:
                    continue
                for eta, C in cands:
                    q, u = eta.period, eta.width
                    if P % q or P // q < 2:
                        continue
                    k = P // q
                    if W % q != u % q or W // q >= k or W != (W // q) * q + u:
                        continue
                    b = W // q
                    R = k + b
                    taus = [r for r in range(1, u) if feasible_class(XE, YE, q, r, R)]
                    if not taus:
                        continue
                    n_inst += 1
                    ok = False
                    for nu in (eta, rotated_mark(eta)):
                        if not all(windows(E, nu.inner, q)):
                            continue
                        for A in As(R):
                            try:
                                X = compose(A, nu)
                            except AssertionError:
                                continue
                            if normalize(X) == normalize(E):
                                ok = True
                                break
                        if ok:
                            break
                    n_ok += ok
                    if not ok:
                        bad.append((sorted(E), P, W, m, q, u, sorted(eta.inner), sorted(C), taus))
    print(f"F candidates {nF}; Lean-shaped instances {n_inst}; E literal composite: {n_ok}; "
          f"failures {len(bad)}")
    for b in bad[:5]:
        print("FAIL", b)
    assert not bad


if __name__ == "__main__":
    main()
