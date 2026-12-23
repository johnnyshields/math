r"""Paper section `app:aligned` (prop:class-quotient, eq:capped-core-quotient).

Case table for the phase closure of a reassociation.  For every legal pair (zeta, mu) on small
inners, every legal mark eta of U = V o_zeta U0 with eta o C = zeta o (mu o gamma(C)) for the test
outers C, the script tabulates (case of zeta, empty or phases of zeta, case of mu, phases of mu,
gamma, case and phases of eta) and asserts that whenever eta is positive ordinary-(a) coincident
then (zeta, mu, gamma) is one of: both empty-or-(a)-coincident; or zeta (b)-coincident with mu
(b)-coincident and gamma = id; or zeta (b)-coincident with mu empty and gamma = AT.  The class of
(b)-coincident zeta occurs (case-b closure count > 0), so the closure "both empty or (a)-coincident"
is false.
"""
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from _gluing_common import antitranspose, compose  # noqa: E402
from _mark_builders import diagrams, marks, phases  # noqa: E402
from check_empty_source_lists import is_skew_connected  # noqa: E402
from check_positive_quotient_recursion import outers  # noqa: E402


def desc(mk):
    if not mk.lower:
        return ('empty',)
    s, t = phases(mk)
    return (mk.case, 'coin' if s == t else 'dist')


def run(stats, mu0, mv, kz, km, maxu=30):
    Cs = outers()
    for U0 in diagrams(mu0, 2):
        for zeta in marks(U0):
            if not kz(zeta):
                continue
            d, wz = zeta.period, zeta.width
            for V in diagrams(mv, 2):
                try:
                    U = compose(V, zeta)
                except AssertionError:
                    continue
                if not is_skew_connected(U) or len(U) < 2 or len(U) > maxu:
                    continue
                for mu in marks(V):
                    if not km(mu):
                        continue
                    qm, wm = mu.period, mu.width
                    for eta in marks(U):
                        if eta.period != d * qm or eta.width != d * wm + wz:
                            continue
                        for g in ('id', 'AT'):
                            if g == 'AT' and mu.lower:
                                continue
                            ok = True
                            for C in Cs:
                                Cg = C if g == 'id' else antitranspose(C)
                                try:
                                    if compose(C, eta) != compose(compose(Cg, mu), zeta):
                                        ok = False
                                        break
                                except AssertionError:
                                    ok = False
                                    break
                            if ok:
                                key = (desc(zeta), desc(mu), g, desc(eta))
                                stats[key] += 1
                                if eta.lower and eta.case == 'a' and desc(eta)[1] == 'coin':
                                    dz, dm = desc(zeta), desc(mu)
                                    stats[('closure',) + key[:3]] += 1
                                    ok_a = dz == ('a', 'coin') and dm in (('empty',), ('a', 'coin'))
                                    ok_a = ok_a or (dz == ('empty',) and dm == ('a', 'coin'))
                                    ok_b = dz == ('b', 'coin') and (
                                        (dm == ('b', 'coin') and g == 'id') or
                                        (dm == ('empty',) and g == 'AT'))
                                    assert ok_a or ok_b, key
                                    if ok_b:
                                        stats['case-b closure'] += 1
                                break
    return stats


def main():
    stats = Counter()
    coin = lambda mk: not mk.lower or desc(mk)[1] == 'coin'
    anyk = lambda mk: True
    run(stats, 4, 4, anyk, anyk)
    run(stats, 8, 3, coin, anyk)
    run(stats, 3, 8, anyk, coin)
    run(stats, 8, 8, coin, coin, 40)
    for k, v in sorted(stats.items(), key=str):
        if k[0] == 'closure' or k == 'case-b closure':
            print(v, k)
    assert stats['case-b closure'] > 100 and sum(stats.values()) > 100


if __name__ == "__main__":
    main()
