r"""Paper section `app:aligned` (`eq:capped-core-quotient`): orientation of a window-compatible transport.

Lean statement `PositivePhaseMatch` (Aligned/LiftSection/PositiveTransportPhase.lean).  Once the
source E is a literal composite nu0 o A of one of the two transports nu0 in {eta, eta*} (through
`LiteralTransport`), the first window of E is the first window of the inner of nu0, and the phase of
nu0 is the residue phase.  The remaining content of the match is then the pure statement

  (K)  for a legal ordinary-(a) coincident mark nu0 of phase s and width w, with period q > w:
       the first-window inclusions of the inner U of nu0 against the inner U* of its half-turn
       (X_U in (0, q) inside X_{U*}, Y_{U*} below q inside Y_U) force 2 s = w.

This script enumerates every inner up to NMAX cells and every ordinary-(a) coincident mark of it,
prints the number of marks, how many satisfy the window inclusions against the half-turn, and
asserts 2 s = w on all of them.  It also reports, for context, whether the unrestricted claim (the
same inclusions against an arbitrary second mark of the same period) already fails.
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import rotated_mark  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402

NMAX = 14


def inner_windows(I, J, d):
    XI, YI = betas(I)
    XJ, YJ = betas(J)
    return (all(x in XJ for x in XI if 0 < x < d), all(y in YI for y in YJ if y < d))


def main():
    n = nwin = 0
    bad = []
    byq = {}
    for U in diagrams(NMAX, 2):
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            if not (s == t and mk.case == 'a' and 0 < s < mk.width < mk.period):
                continue
            n += 1
            byq.setdefault(mk.period, []).append((mk, s))
            r = rotated_mark(mk)
            w1, w2 = inner_windows(mk.inner, r.inner, mk.period)
            if w1 and w2:
                nwin += 1
                if 2 * s != mk.width:
                    bad.append((sorted(mk.inner), mk.period, mk.width, s))
    print(f"ordinary-(a) coincident marks {n}; windows against half-turn {nwin}; 2s != w: {len(bad)}")
    for b in bad[:5]:
        print("BAD", b)
    # context: the unrestricted claim between two different marks of one period
    cross = 0
    cbad = []
    for q, lst in byq.items():
        for mk, s in lst:
            for mk2, s2 in lst:
                if s2 == s and mk2.width == mk.width:
                    continue
                w1, w2 = inner_windows(mk.inner, mk2.inner, q)
                if w1 and w2:
                    cross += 1
                    if s2 != s:
                        cbad.append((sorted(mk.inner), sorted(mk2.inner), q, s, s2))
    print(f"unrestricted pairs with windows {cross}; phase differs: {len(cbad)}")
    for b in cbad[:3]:
        print("CROSS", b)
    assert not bad


if __name__ == "__main__":
    main()
