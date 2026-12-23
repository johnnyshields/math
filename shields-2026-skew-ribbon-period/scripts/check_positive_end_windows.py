r"""Paper section `app:aligned` (`lem:conormal-caps`, `eq:capped-core-quotient`): positive end windows.

For every connected outer J (up to 4 cells) glued through every legal ordinary-(a) coincident
mark eta (s = t = tau, 0 < tau < v < q) of every inner U (up to 11 cells), with E = J o_eta U:

  * the first window of E against U:  x in X_E, 0 < x < q  =>  x in X_U, and
    y in Y_U, y < q  =>  y in Y_E   (asserted);
  * the same against the half-turn:  the window of the half-turn E* of E against the inner of the
    rotated mark eta* holds, and its unique feasible residue is the transported phase v - tau;
  * the window of E* against the unrotated U is NOT a consequence: it fails on some compositions,
    among them ones with 2 tau != v (asserted), where the unique feasible residue v - tau of E*
    differs from tau, so E and E* cannot both carry the phase tau of the same fine mark.
    The window inclusions with a fixed U are therefore equivalent to the choice of the orientation
    of the source, and the transport (eta or eta*) is what the argument delivers.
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
    n = fail_rot_vs_U = asym = fail_asym = 0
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
            for J in outers:
                try:
                    E = compose(J, mk)
                except AssertionError:
                    continue
                if not is_skew_connected(E):
                    continue
                R = span(J)
                w1, w2 = windows(E, mk.inner, q)
                assert w1 and w2, (sorted(E), q, v, tau)
                Er = rotate(E)
                r1, r2 = windows(Er, mr.inner, q)
                assert r1 and r2
                feas = [r for r in range(q) if feasible_class(*betas(Er), q, r, R)]
                assert feas == [v - tau], (feas, v, tau)
                u1, u2 = windows(Er, mk.inner, q)
                n += 1
                if not (u1 and u2):
                    fail_rot_vs_U += 1
                    fail_asym += 2 * tau != v
                if 2 * tau != v:
                    asym += 1
    assert n > 20 and fail_asym > 0, (n, fail_rot_vs_U, asym, fail_asym)
    print(f"ok: {n} compositions; rotated source against the unrotated inner fails on "
          f"{fail_rot_vs_U} of {n}, among them {fail_asym} of the {asym} with 2 tau != v")


if __name__ == "__main__":
    main()
