r"""Paper section `app:aligned` (prop:class-quotient, prop:noncell-realization, eq:capped-core-quotient).

The recursion of the list-level residue quotient at a positive coincident mark.  The class
quotient places a fresh minimum zeta of period d on both parents; the coarse fine mark eta is then
the reassociation of zeta and a quotient mark mu,
    eta o C = zeta o (mu o gamma(C))   for every connected C,   gamma in {id, AT} (AT only if mu empty),
with q_eta = d q_mu and w_eta = d w_mu + w_zeta.  For every pair (zeta, mu) of legal marks (empty
included) on small inners, and every legal mark eta of U = V o_zeta U0 reassociating them, the
script asserts:

  * (periods) q_eta = d q_mu and w_eta = d w_mu + w_zeta;
  * (closure) if eta is ordinary-(a) coincident of phase tau, then zeta is empty or ordinary-(a)
    coincident of phase sigma, mu is empty or ordinary-(a) coincident of phase tau', and
    tau = d tau' + sigma;
  * (converse) if zeta and mu are each empty or ordinary-(a) coincident with phases sigma and
    tau', then eta is empty or ordinary-(a) coincident of phase d tau' + sigma;
  * (composition of residue quotients) for every sampled outer C, with E = eta o C, W = mu o gamma(C)
    and ResidueQuotient(W, q_mu, tau', gamma C) the list identity of the quotient mark,
        X_E cap (tau + q_eta Z) = q_eta X_{gamma C} + tau,   and the same for Y,
    obtained from X_E cap (sigma + dZ) = d X_W + sigma and the quotient of W.

The numeric consequences the Lean recursion tracks follow: 0 < tau < w_eta < q_eta when eta is
positive, and tau = 0, w_eta = 0 when eta is empty.
"""
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import antitranspose, compose, from_profile, span  # noqa: E402
from _mark_builders import betas, diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402


def klass(L, q, a):
    return sorted((x - a) // q for x in L if (x - a) % q == 0)


def status(mk):
    """('empty', 0) or ('a', tau) for an ordinary-(a) coincident mark, else ('other', None)."""
    if not mk.lower:
        return 'empty', 0
    s, t = phases(mk)
    if mk.case == 'a' and s == t:
        return 'a', s
    return 'other', None


def outers():
    out = [from_profile([2], []), from_profile([3], []), from_profile([1, 1], [0]),
           from_profile([2, 1], [0]), from_profile([1, 2], [0]), from_profile([2, 2], [0]),
           from_profile([2, 2], [1]), from_profile([1, 1, 1], [0, 0])]
    return [C for C in out if is_skew_connected(C)]


def run(stats, max_u0, max_v, keep_zeta, keep_mu, max_u=26):
    Cs = outers()
    for U0 in diagrams(max_u0, 2):
        for zeta in marks(U0):
            if not keep_zeta(zeta):
                continue
            d, wz = zeta.period, zeta.width
            stz = status(zeta)
            for V in diagrams(max_v, 2):
                try:
                    U = compose(V, zeta)
                except AssertionError:
                    continue
                if not is_skew_connected(U) or len(U) < 2 or len(U) > max_u:
                    continue
                for mu in marks(V):
                    if not keep_mu(mu):
                        continue
                    qm, wm = mu.period, mu.width
                    stm = status(mu)
                    for eta in marks(U):
                        if eta.period != d * qm or eta.width != d * wm + wz:
                            continue
                        gam = None
                        for g in ('id', 'AT'):
                            if g == 'AT' and mu.lower:
                                continue
                            ok = True
                            for C in Cs:
                                Cg = C if g == 'id' else antitranspose(C)
                                try:
                                    lhs = compose(C, eta)
                                    rhs = compose(compose(Cg, mu), zeta)
                                except AssertionError:
                                    ok = False
                                    break
                                if lhs != rhs:
                                    ok = False
                                    break
                            if ok:
                                gam = g
                                break
                        if gam is None:
                            continue
                        ste = status(eta)
                        stats['reassoc'] += 1
                        stats[('eta', ste[0])] += 1
                        if ste[0] != 'other':
                            assert stz[0] != 'other' and stm[0] != 'other', \
                                (sorted(U0), sorted(V), zeta.case, mu.case, ste)
                            assert ste[1] == d * stm[1] + stz[1], (ste, stm, stz, d)
                            stats['closure'] += 1
                        if stz[0] != 'other' and stm[0] != 'other':
                            stats[('converse', ste[0])] += 1
                            if ste[0] == 'other':
                                stats[('converse-fail', eta.case, phases(eta))] += 1
                        if ste[0] == 'empty':
                            assert eta.width == 0 and ste[1] == 0
                        elif ste[0] == 'a':
                            assert 0 < ste[1] < eta.width < eta.period
                            stats['positive'] += 1
                        if ste[0] == 'other':
                            continue
                        for C in Cs:
                            Cg = C if gam == 'id' else antitranspose(C)
                            E = compose(C, eta)
                            W = compose(Cg, mu)
                            XE, YE = betas(E)
                            XW, YW = betas(W)
                            XC, YC = betas(Cg)
                            tau, q = ste[1], eta.period
                            assert klass(XW, qm, stm[1]) == sorted(XC)
                            assert klass(YW, qm, stm[1]) == sorted(YC)
                            assert klass(XE, d, stz[1]) == sorted(XW)
                            assert klass(YE, d, stz[1]) == sorted(YW)
                            assert klass(XE, q, tau) == sorted(XC), (sorted(E), q, tau)
                            assert klass(YE, q, tau) == sorted(YC), (sorted(E), q, tau)
                            stats['residue'] += 1


def main():
    stats = Counter()
    anything = lambda mk: True
    coin = lambda mk: not mk.lower or status(mk)[0] == 'a'
    run(stats, 4, 4, anything, anything)
    run(stats, 8, 3, coin, anything)
    run(stats, 3, 8, anything, coin)
    pos = lambda mk: bool(mk.lower) and status(mk)[0] == 'a'
    run(stats, 8, 8, pos, pos, max_u=40)
    run(stats, 10, 4, coin, coin, max_u=40)
    run(stats, 4, 10, coin, coin, max_u=40)
    assert stats['reassoc'] > 100 and stats['positive'] > 20 and stats['residue'] > 100, stats
    print("ok:", dict(stats))


if __name__ == "__main__":
    main()
