r"""Paper section `app:aligned` (`eq:capped-core-quotient`): uniqueness of the phase of a transport.

For E = J o_eta U (connected J up to 5 cells, inner U up to 14 cells, eta a legal ordinary-(a)
coincident mark of phase tau) and every legal ordinary-(a) coincident mark nu of every inner U'
(up to 14 cells) with the period q of eta and phases (s', s'), 0 < s' < v':

  * asserts: whenever both window inclusions of E against U' hold, s' = tau.

Prints the number of (E, nu) pairs with windows and, separately, any with s' != tau.
"""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import compose, rotated_mark, span  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402
from check_positive_residue_lists import feasible_class, windows  # noqa: E402


def main():
    outers = list(diagrams(5, 2))
    inners = list(diagrams(14, 2))
    byq = {}
    for U in inners:
        for mk in marks(U):
            if not mk.lower:
                continue
            s, t = phases(mk)
            if s == t and mk.case == 'a' and 0 < s < mk.width:
                byq.setdefault(mk.period, []).append((mk, s))
    n = nw = 0
    bad = []
    for q, lst in byq.items():
        for mk, tau in lst:
            for J in outers:
                try:
                    E = compose(J, mk)
                except AssertionError:
                    continue
                if not is_skew_connected(E):
                    continue
                for nu, s2 in lst:
                    n += 1
                    w1, w2 = windows(E, nu.inner, q)
                    if w1 and w2:
                        nw += 1
                        if s2 != tau:
                            bad.append((sorted(E), q, tau, s2, nu.width, sorted(nu.inner)))
    print(f"pairs {n}, with windows {nw}, s' != tau: {len(bad)}")
    for b in sorted(bad, key=lambda b: len(b[0]))[:5]:
        print(b)
    assert not bad
    abstract_counterexample()


def abstract_counterexample():
    """The residue quotient, tau not in X_E, tau in Y_E, R q + tau in X_E and tau < v < q, together
    with the two windows against a coincident mark of phase s' != tau, do NOT force s' = tau for an
    arbitrary connected E: the uniqueness is a property of compositions J o_eta U."""
    E = [(-3, 1), (-3, 2), (-2, 0), (-2, 1), (-2, 2), (-1, 0), (-1, 1), (-1, 2), (0, 0), (0, 1), (0, 2)]
    nu = [(-2, 2), (-2, 3), (-2, 4), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (0, 0), (0, 1), (0, 2)]
    XE, YE = betas(E)
    q, tau = 4, 1
    sp = max(XE)
    R = next(r for r in range(1, sp // q + 2) if feasible_class(XE, YE, q, tau, r))
    assert tau not in XE and tau in YE and R * q + tau in XE and tau < sp - R * q < q
    assert windows(E, nu, q) == (True, True)
    print("abstract counterexample: E with 11 cells, q = 4, residue phase 1, window-compatible mark of phase 2")


if __name__ == "__main__":
    main()
