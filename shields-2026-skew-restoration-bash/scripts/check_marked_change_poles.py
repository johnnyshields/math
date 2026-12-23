"""Poles of the offset-`d` entries of adjacent marked changes, at the primes of span other than `d`.

On the all-east sources of `check_all_east_bias.py` (the source read as its own mate), with exact
rational raw letters, `d` the greatest `q >= 1` with `c_1(q) != 0`, `E_s(i) = Q^f[sp + i, sp + i + d]` the
offset-`d` entry of the marked window at the start `s p` of the forward reading, and the adjacent
change `Delta_s(i) = E_{s+1}(i) - E_s(i)`, `1 <= s <= M - 2`:

 (a) the hypothesis of `hOtherSpans`, that no adjacent change of the marked windows has an entry above
     the offset `d`, is evaluated on every instance (a violation makes the premise vacuous there);
 (b) for every class of interior component of `F` whose span `B` differs from `d`, with `pi` its Schur
     function (linear in the letter `h_B`, root `t0`), the letter `h_B` is moved to `t0 + eps` with
     `eps = 1e-6` and `1e-12` and an entry is called polar when its absolute value grows by more than
     `1e3` between the two.  Both `Delta_s(i)` and the single entries `E_s(i)` are tested.

Assertions: no `Delta_s(i)` is polar at a class of span other than `d`, on any instance that satisfies
the hypothesis in (a).  The counts of tested classes below and above `d`, and of polar single entries,
are printed.  Paper section: `subsec:private-suffix-e31`.  No Lean data is read.
"""
import random
from fractions import Fraction
from check_all_east_chain import (shapes, marks, compose, norm, span, row, skew, rotate,
                                  phase_bound, normalized_whole)
from check_all_east_bias import components, jt_flags

EPS1, EPS2 = Fraction(1, 10 ** 6), Fraction(1, 10 ** 12)


def det(Mx):
    n = len(Mx)
    A = [r[:] for r in Mx]
    d = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f != 0:
                for k in range(c, n):
                    A[r][k] -= f * A[c][k]
    return d


def schur_at(C, rawv):
    xs, zs = jt_flags(C)
    raw = lambda k: Fraction(1) if k == 0 else (rawv[k] if k > 0 else Fraction(0))
    return det([[raw(x - z) if x >= z else Fraction(0) for z in zs] for x in xs])


def class_key(C):
    return tuple(sorted(norm(C)))


def main(max_cells=10, Ms=(3, 4), seed=5):
    random.seed(seed)
    seen = set()
    stats = dict(inst=0, hyp_fail=0, classes_lt=0, classes_gt=0, delta_polar=0, single_polar=0,
                 delta_tested=0)
    for n_cells in range(5, max_cells + 1):
        for E in shapes(n_cells):
            E = norm(E)
            if E in seen or not skew(E):
                continue
            seen.add(E)
            try:
                ms = marks(E)
            except AssertionError:
                continue
            for mk in ms:
                if mk.case != 'a' or mk.w < 2 or not mk.W:
                    continue
                sph, tph = phase_bound(mk)
                if tph != 0 or not (1 <= sph < mk.w):
                    continue
                p, w = mk.p, mk.w
                for M in Ms:
                    F = compose(row(M), mk)
                    n = span(F)
                    if n != M * p + w:
                        continue
                    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
                    try:
                        _, Qf = normalized_whole(F, rawv)
                        _, Qt = normalized_whole(rotate(F), rawv)
                    except StopIteration:
                        continue
                    nz = [q for q in range(1, w + 1)
                          if (Qf[p][p + q] - Qt[p][p + q] if p + q < n else Fraction(0)) != 0]
                    if not nz:
                        continue
                    d = max(nz)
                    stats['inst'] += 1

                    def entries(Q):
                        E_ = {}
                        for s in range(1, M):
                            for i in range(0, w - d + 1):
                                E_[(s, i)] = Q[s * p + i][s * p + i + d]
                        return E_

                    def deltas(Q):
                        e = entries(Q)
                        return {(s, i): e[(s + 1, i)] - e[(s, i)]
                                for s in range(1, M - 1) for i in range(0, w - d + 1)}

                    # (a) the hypothesis: no entry of an adjacent change above the offset d
                    hyp = True
                    for s in range(1, M - 1):
                        for a in range(w + 1):
                            for b in range(a + d + 1, w + 1):
                                if Qf[(s + 1) * p + a][(s + 1) * p + b] != Qf[s * p + a][s * p + b]:
                                    hyp = False
                    if not hyp:
                        stats['hyp_fail'] += 1
                    # (b) the classes of interior component of span other than d
                    classes = {}
                    for (s0, C) in components(F):
                        classes.setdefault(class_key(C), C)
                    for key, C in classes.items():
                        B = span(C)
                        if B == d or B > n:
                            continue
                        s0v = [schur_at(C, {**rawv, B: Fraction(t)}) for t in (0, 1, 2)]
                        if s0v[1] == s0v[0] or s0v[2] - s0v[1] != s0v[1] - s0v[0]:
                            continue
                        t0 = -s0v[0] / (s0v[1] - s0v[0])
                        vals = []
                        for eps in (EPS1, EPS2):
                            rv = dict(rawv)
                            rv[B] = t0 + eps
                            try:
                                _, Q = normalized_whole(F, rv)
                            except StopIteration:
                                vals = None
                                break
                            vals.append((deltas(Q), entries(Q)))
                        if vals is None:
                            continue
                        stats['classes_lt' if B < d else 'classes_gt'] += 1
                        (d1, e1), (d2, e2) = vals
                        for key2 in d1:
                            stats['delta_tested'] += 1
                            if abs(d2[key2]) > 1000 * abs(d1[key2]) and abs(d2[key2]) > 1:
                                stats['delta_polar'] += 1
                                assert not hyp, ('polar change', E, mk, M, B, d, key2)
                        for key2 in e1:
                            if abs(e2[key2]) > 1000 * abs(e1[key2]) and abs(e2[key2]) > 1:
                                stats['single_polar'] += 1
    print(stats)
    assert stats['inst'] > 0
    print('PASS')


if __name__ == '__main__':
    import sys
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 10)
