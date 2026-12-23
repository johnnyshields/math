r"""The scalar comparisons of a self-rotational finer (rt:self-inner, rt:principal-star).

Paper section `app:endpoints` (Endpoint scalars and ordinary reflection), rt:principal-star and the
reader case of rt:self-inner.

Statement tested.  E = V o_mu J and U = V' o_mu J through one full marked inner mu of J (period r,
width v), with V, V' connected of one span M >= 3 and one skew Schur function, and the whole global
contractions G_Q(E) = (adj(A_E) K_Q adj(A_E))_{0,S} and G_Q(U), Q = S - w.  The lemmas assert that
G_Q(E) = G_Q(U) forces V' = V or V' = V* (the half-turn), in the ranges

* principal:  positive case (a) mark, 0 <= w < v < r  (rt:principal-star), any mark;
* reader:     mu self-rotational (mu* = mu up to translation) and either the empty mark with
              0 < w < r, or a positive case (a) mark with v < w < r  (rt:self-inner, reader case).

Non-vacuity.  The smallest coequal pair with two rotation orbits has 8 cells (span 7); the
enumeration of `verify_principal_star.py` stops at 7 cells and so contains no pair with
V' not in {V, V*}.  Here the coarse side runs to COARSE cells and the report counts, per range, the
pairs (J, mu, V, V', w) with V' not in {V, V*} (the separating pairs, all of which must disagree),
the pairs V' = V* (all of which must agree), and the pairs with equal contractions.  The
polynomial identities are tested at one random point modulo a 61-bit prime; a disagreement refutes
equality exactly and an agreement is taken as equality, so a false agreement could only make the
final assertion fail.
"""
import collections
import random
import sys

from _gluing_common import compose, normalize, rotate, rotated_mark, span
from check_two_copy_flags import betas, diagrams, marks

COARSE = int(sys.argv[1]) if len(sys.argv) > 1 else 10
JCELLS = int(sys.argv[2]) if len(sys.argv) > 2 else 5
P = (1 << 61) - 1


def det_mod(M):
    n = len(M)
    M = [row[:] for row in M]
    d = 1
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] % P), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d = d * M[c][c] % P
        inv = pow(M[c][c], P - 2, P)
        for r in range(c + 1, n):
            f = M[r][c] * inv % P
            if f:
                for k in range(c, n):
                    M[r][k] = (M[r][k] - f * M[c][k]) % P
    return d % P


def minor(M, i, j):
    return det_mod([[M[a][b] for b in range(len(M)) if b != j] for a in range(len(M)) if a != i])


def contraction(D, Q, h):
    """(G_Q, det A) of the full Jacobi--Trudi matrix of D, as residues."""
    X, Y = betas(D)
    n = len(X)
    letter = lambda m: 0 if m < 0 else h[m]
    A = [[letter(X[i] - Y[j]) for j in range(n)] for i in range(n)]
    ell = [(-1) ** (i + n - 1) * minor(A, i, n - 1) % P for i in range(n)]
    R = [(-1) ** j * minor(A, 0, j) % P for j in range(n)]
    g = sum(ell[i] * R[j] % P * letter(Q + X[i] - Y[j]) for i in range(n) for j in range(n)) % P
    return g, det_mod(A)


def fingerprint(V, h):
    return contraction(V, 0, h)[1]


def main():
    rng = random.Random(23)
    h = [1] + [rng.randrange(1, P) for _ in range(4000)]
    classes = collections.defaultdict(list)
    for V in diagrams(COARSE):
        if span(V) >= 3:
            classes[(span(V), fingerprint(V, h))].append(V)
    groups = []
    for g in classes.values():
        orbits = {min(tuple(sorted(V)), tuple(sorted(normalize(rotate(V))))) for V in g}
        if len(orbits) >= 2:
            groups.append(g)
    assert groups, 'no coequal pair with two rotation orbits below the cell bound'
    stats = collections.defaultdict(collections.Counter)
    for J in diagrams(JCELLS):
        for mu in marks(J):
            if mu.case != 'a':
                continue
            r, v = mu.period, mu.width
            positive = bool(mu.lower)
            selfrot = rotated_mark(mu) == mu
            if positive and v >= r:
                continue
            ranges = []
            if positive:
                ranges.append(('principal', range(0, v)))
                if selfrot:
                    ranges.append(('reader-positive', range(v + 1, r)))
            elif selfrot:
                ranges.append(('reader-empty', range(1, r)))
            if not ranges:
                continue
            for group in groups:
                M = span(group[0])
                for V in group:
                    EV = compose(V, mu)
                    for V2 in group:
                        if V2 == V:
                            continue
                        EU = compose(V2, mu)
                        star = V2 == normalize(rotate(V))
                        S = M * r + v
                        for name, ws in ranges:
                            for w in ws:
                                Q = S - w
                                gE, dE = contraction(EV, Q, h)
                                gU, dU = contraction(EU, Q, h)
                                if dE != dU:
                                    continue
                                key = name
                                stats[key]['pairs'] += 1
                                if star:
                                    stats[key]['star'] += 1
                                    stats[key]['star agree'] += gE == gU
                                else:
                                    stats[key]['separating'] += 1
                                    stats[key]['separating agree'] += gE == gU
                                assert star or gE != gU, (name, sorted(J), sorted(V), sorted(V2), w)
    for name, c in sorted(stats.items()):
        print(f'{name}: {c["pairs"]} pairs with equal source function; V* pairs {c["star"]} '
              f'(agree {c["star agree"]}); separating pairs {c["separating"]} '
              f'(agree {c["separating agree"]})')
    assert all(c['separating'] > 0 for c in stats.values()), 'a range has no separating pair'
    print('ALL PASS')


if __name__ == '__main__':
    main()
