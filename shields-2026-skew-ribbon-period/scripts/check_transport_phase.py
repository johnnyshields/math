r"""Paper section `app:aligned` (`lem:conormal-caps`, `eq:capped-core-quotient`): the phase of a
transported fine mark.

For every connected outer J (up to 4 cells) glued through every legal ordinary-(a) coincident mark
eta (s = t = tau) of every inner U (up to 11 cells), with E = J o_eta U:

  * the half-turn eta* of eta is an ordinary-(a) coincident mark with phases (v - tau, v - tau)
    and the same period and width (asserted against the phases computed from the rotated mark);
  * the unique feasible residue phase of E is tau (the phase of eta);
  * the windows of E against the inner of eta* hold only when v - tau = tau, so for every
    transport nu in {eta, eta*} whose windows hold, the phase of nu is the residue phase of E
    (asserted).  The residue phase of the source therefore selects the transport.
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, rotate, rotated_mark, span  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402
from check_positive_residue_lists import feasible_class, windows  # noqa: E402


def main():
    outers = list(diagrams(4, 2))
    inners = list(diagrams(11, 2))
    n = n_rot_windows = 0
    for U in inners:
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            q, v = mk.period, mk.width
            if not (s == t and mk.case == 'a'):
                continue
            tau = s
            mr = rotated_mark(mk)
            assert mr.case == 'a' and mr.period == q and mr.width == v
            assert phases(mr) == (v - tau, v - tau), (phases(mr), v, tau)
            for J in outers:
                try:
                    E = compose(J, mk)
                except AssertionError:
                    continue
                if not is_skew_connected(E):
                    continue
                R = span(J)
                feas = [r for r in range(q) if feasible_class(*betas(E), q, r, R)]
                assert feas == [tau], (feas, tau)
                w1, w2 = windows(E, mk.inner, q)
                assert w1 and w2
                r1, r2 = windows(E, mr.inner, q)
                n += 1
                if r1 and r2:
                    n_rot_windows += 1
                    assert v - tau == tau, (sorted(E), q, v, tau)
    assert n > 20, n
    print(f"ok: {n} compositions; windows against the half-turn inner hold on {n_rot_windows}, "
          f"each with v - tau = tau")


if __name__ == "__main__":
    main()
