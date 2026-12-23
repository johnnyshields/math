r"""Paper section `app:aligned` (`eq:capped-core-quotient`): is the feasible residue class of a source unique?

A residue class rho mod q of the two beta lists of E, with span(E) = R q + u, 0 < u < q, R >= 2, is
feasible when it is a connected diagram of span R (`feasible_class`).  Three measurements:

  1. Every connected E of at most NMAX cells and every q: the number of (E, q) with exactly one
     feasible residue in (0, u) and with several.  Asserted: none with several in this range.
  2. The range is too small to be evidence of a theorem.  A hand-built connected diagram with
     rows (11, 10, 9) over (2, 1, 0), q = 4, R = 2, u = 3 has two feasible residues, 1 and 2
     (asserted).  So the residue phase is not determined by the lists of an arbitrary connected E,
     and the match of the phase of a transport with the residue phase needs structure beyond the
     list-level quotient (the induction `posUniq` of `PositivePhaseUniqRecurse.lean`).
  3. For a composite J o_nu U through an ordinary-(a) coincident mark (inners up to 12 cells,
     outers up to 5), the class 0 mod q is never feasible (asserted), the residue the induction
     must exclude separately from the positive residues.
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, span  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402
from check_positive_residue_lists import feasible_class  # noqa: E402

NMAX = 13


def census():
    one = many = 0
    for E in diagrams(NMAX, 2):
        XE, YE = betas(E)
        N = max(XE)
        for q in range(3, N):
            R, u = divmod(N, q)
            if R < 2 or u < 2:
                continue
            taus = [r for r in range(1, u) if feasible_class(XE, YE, q, r, R)]
            one += len(taus) == 1
            many += len(taus) > 1
    print(f"(E, q) with exactly one feasible residue {one}; with several {many}")
    assert many == 0


def two_feasible_example():
    R, q = 2, 4
    XE, YE = [R * q + 3, R * q + 2, R * q + 1], [2, 1, 0]
    assert feasible_class(XE, YE, q, 1, R) and feasible_class(XE, YE, q, 2, R)
    print("hand-built connected diagram: residues 1 and 2 are both feasible (q = 4, R = 2, u = 3)")


def class_zero_for_composites():
    tot = bad = 0
    for U in diagrams(12, 2):
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            if not (s == t and mk.case == 'a' and 0 < s < mk.width < mk.period):
                continue
            q = mk.period
            for J in diagrams(5, 2):
                try:
                    E = compose(J, mk)
                except AssertionError:
                    continue
                if not is_skew_connected(E):
                    continue
                XE, YE = betas(E)
                tot += 1
                bad += feasible_class(XE, YE, q, 0, span(J))
    print(f"composites {tot}; class 0 feasible {bad}")
    assert tot > 0 and bad == 0


if __name__ == "__main__":
    census()
    two_feasible_example()
    class_zero_for_composites()
