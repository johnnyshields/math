r"""Paper section `app:aligned` (prop:noncell-realization, eq:capped-core-quotient).

Phase tracking through the half-turn.  For every connected outer J (up to 4 cells) glued through
every ordinary-(a) coincident mark (s = t = tau, 0 < tau < v) of every inner U (up to 14 cells),
E = J o_eta U of period q, width v:

  * the residue of E at tau is the unique feasible residue class (connected, span R);
  * the half-turn rot(E) = J^rot o_{eta^rot} U^rot has the phase v - tau of the rotated mark, and
    its unique feasible residue class is v - tau, not tau, whenever 2 tau != v;
  * the rotated mark is again ordinary-(a) coincident, with phases (v - tau, v - tau).

Consequence asserted: instances with 2 tau != v occur, so "the residue phase of the offset
quotient equals the phase of the fine mark" cannot hold for both E and rot(E) in a setting whose
hypotheses are invariant under the half-turn of the chart of F; the invariant 'rho = sigma' of the
class-quotient recursion holds exactly on the unrotated branches.
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, rotate, rotated_mark, span  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402
from check_positive_residue_lists import feasible_class  # noqa: E402


def main():
    n = asym = 0
    for U in diagrams(14, 2):
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            if not (s == t and mk.case == 'a'):
                continue
            tau, q, v = s, mk.period, mk.width
            mr = rotated_mark(mk)
            assert mr.lower and mr.case == 'a' and phases(mr) == (v - tau, v - tau), \
                (phases(mr), v, tau)
            for J in diagrams(4, 2):
                try:
                    E = compose(J, mk)
                except AssertionError:
                    continue
                if not is_skew_connected(E):
                    continue
                R = span(J)
                XE, YE = betas(E)
                assert [r for r in range(q) if feasible_class(XE, YE, q, r, R)] == [tau]
                Er = rotate(E)
                XR, YR = betas(Er)
                assert [r for r in range(q) if feasible_class(XR, YR, q, r, R)] == [v - tau]
                n += 1
                asym += 2 * tau != v
    assert n > 20 and asym > 0, (n, asym)
    print(f"ok: {n} compositions, {asym} with 2 tau != v: rot(E) has residue phase v - tau")


if __name__ == "__main__":
    main()
