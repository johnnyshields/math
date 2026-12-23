"""The two branches of the same-prime equal-start mark, on every literal entrance of a census.

Paper section: `rs:equal-end-middle`, the same-prime branch of "The original middle-window response":
the scalar difference of the strides is `d_q = grad_{h_q} log(K_-^lead / K_+^lead)`; if the lead
ratio is constant the drift is zero, otherwise the greatest positive offset is the active span `b`
of the ratio.  The Lean statement is `TtsEqMarkedSameData` (`Exit/TwoTailSplitEqMarkedSame.lean`).

Census.  Every connected skew shape `E` of span 11 (all words of `E`), period `p = 6`, whose mark
has case `a`, width `w = 5`, both tails and the row of `M = 3` cells, and whose first-pin zero board
is split with `cf = ct`, `t < cf`, `w - s < ct` and the two cut counts of `TtsSplitCuts` holding (the
literal entrances of `check_equal_start_entrance.py`).  For each entrance the mate is `H = F`, so the
two mate readings are the two source readings, and with exact rational raw letters the script
computes `G(q)` (twice the difference of the first rows of the pin windows, forward minus turned, at
`q = 0, ..., w`; the windows at all interior pins agree) and the cap log-gradient of the two actual
caps (the gradient in `h_q`, `q >= 1`, of `log det C_f - log det C_t`, `C` the raw Toeplitz minors of
the cap flags).  It asserts

 * the link: `G(q) / 2 = capLogGradient(q)` for every `q >= 1` (the first-row difference of the
   source windows is the log-gradient of the cap ratio), and `G(q) = 0` for `q > d = w - cf`;
 * distinct end primes (4 entrances): the greatest nonzero index is `d` and `G(d) != 0`;
 * same end prime (10 entrances): 8 have `G = 0` on `[0, w]`, and 2 have greatest nonzero index
   `b = 1 < d = 2` with `G(d) = 0`: both branches of `TtsEqMarkedSameData` occur.

No Lean data is read.  Source-minimality of the chart is not computed (the legal marks are those of
`check_slot_residual_cut.marks_at`).
"""
import itertools
import random
from fractions import Fraction
from collections import Counter
import sympy as sp
from check_slot_residual_cut import marks_at, compose, norm, span, row, skew
from check_all_east_chain import rotate, win, phase_bound
from check_two_tail_all_east_source import whole
from check_equal_start_entrance import cap, reader_start, last_prime

N, P, M = 11, 6, 3


def build(A, B):
    lo = hi = 0
    cells = {(0, 0)}
    for k in range(1, len(A) + 1):
        lo -= A[k - 1]
        hi -= B[k - 1]
        if lo > hi:
            return None
        for i in range(lo, hi + 1):
            cells.add((i, i + k))
    return frozenset(cells)


def entrance(mk):
    """(cf, d, distinct) of a literal equal-start entrance of the mark, else None."""
    s, t = phase_bound(mk)
    p, w = mk.p, mk.w
    if not (s < w and t > 0):
        return None
    F = compose(row(M), mk)
    if span(F) != M * p + w:
        return None
    G = rotate(F)
    Xf, Yf, Rf, Cf = cap(F, w)
    Xt, Yt, Rt, Ct = cap(G, w)
    cf, ct = reader_start(Rf, Cf, w), reader_start(Rt, Ct, w)
    if cf is None or ct is None or cf != ct:
        return None
    prow = [c for c in range(w + 1) if Xf.get(p + c, 0) == 1]
    pcol = [c for c in range(w + 1) if Yf.get(p + c, 0) == 1]
    height = [sum(1 for c in pcol if c <= k) - sum(1 for r in prow if r <= k) for k in range(w + 1)]
    if not any(height[k] == 0 for k in range(w)):
        return None
    cnt = lambda X, a, lim: sum(1 for x in range(w + 1) if x < lim and X.get(a + x, 0) == 1)
    if not (cnt(Xf, p, w + 1 - ct) == cnt(Yf, p, w + 1 - ct) and cnt(Xt, p, w + 1 - cf) == cnt(Yt, p, w + 1 - cf)):
        return None
    if not (t < cf and w - s < ct):
        return None
    return cf, w - cf, last_prime(Rf, Cf, cf) != last_prime(Rt, Ct, ct), (Rf, Cf, Rt, Ct)


def cap_log_gradient(R, C, rawv, w):
    x = sp.symbols('x0:%d' % (w + 1))

    def ent(k):
        if k < 0:
            return 0
        if k == 0:
            return 1
        return x[k] if k <= w else sp.Rational(rawv[k].numerator, rawv[k].denominator)

    D = sp.Matrix(len(R), len(R), lambda i, j: ent(R[i] - C[j])).det()
    sub = {x[k]: sp.Rational(rawv[k].numerator, rawv[k].denominator) for k in range(1, w + 1)}
    Dv = D.subs(sub)
    assert Dv != 0
    return [None] + [sp.diff(D, x[q]).subs(sub) / Dv for q in range(1, w + 1)]


def fr(a):
    return sp.Rational(a.numerator, a.denominator)


def analyse(mk, caps, d):
    p, w = mk.p, mk.w
    F = compose(row(M), mk)
    G = rotate(F)
    n = span(F)
    random.seed(0)
    rawv = {k: Fraction(random.randint(1, 9), random.randint(1, 5)) for k in range(1, n + 2)}
    Qf = whole(F, rawv)[3]
    Qt = whole(G, rawv)[3]
    # the windows at all interior pins agree in each reading, so G(q) = 2 * (first-row difference)
    for u in range(2, M):
        assert win(Qf, u * p, w) == win(Qf, p, w) and win(Qt, u * p, w) == win(Qt, p, w)
    g = [fr(a - b) for a, b in zip(win(Qf, p, w)[0], win(Qt, p, w)[0])]
    Rf, Cf, Rt, Ct = caps
    lf, lt = cap_log_gradient(Rf, Cf, rawv, w), cap_log_gradient(Rt, Ct, rawv, w)
    for q in range(1, w + 1):
        assert g[q] == lf[q] - lt[q], ('link fails', q, g[q], lf[q] - lt[q])
    assert all(g[q] == 0 for q in range(d + 1, w + 1))
    return g


def main():
    stats = Counter()
    seen = set()
    for A in itertools.product((0, 1), repeat=N - 1):
        for B in itertools.product((0, 1), repeat=N - 1):
            E = build(A, B)
            if E is None or not skew(E):
                continue
            E = norm(E)
            if E in seen:
                continue
            seen.add(E)
            try:
                ms = marks_at(E, P)
            except AssertionError:
                continue
            for mk in ms:
                if mk.case != 'a' or not mk.W or mk.w != 5:
                    continue
                r = entrance(mk)
                if r is None:
                    continue
                cf, d, distinct, caps = r
                g = analyse(mk, caps, d)
                nonzero = [q for q in range(len(g)) if g[q] != 0]
                if distinct:
                    assert max(nonzero) == d and g[d] != 0
                    stats[('distinct', 'greatest index d')] += 1
                elif not nonzero:
                    stats[('same', 'd=%d' % d, 'G = 0 on [0, w]')] += 1
                else:
                    b = max(nonzero)
                    assert b < d and g[d] == 0 and d == 2 and b == 1
                    stats[('same', 'd=%d' % d, 'greatest index b=%d < d' % b)] += 1
    for k, v in sorted(stats.items()):
        print(v, k)
    assert stats[('distinct', 'greatest index d')] == 4
    assert stats[('same', 'd=1', 'G = 0 on [0, w]')] == 5
    assert stats[('same', 'd=2', 'G = 0 on [0, w]')] == 3
    assert stats[('same', 'd=2', 'greatest index b=1 < d')] == 2
    assert sum(stats.values()) == 14
    print('PASS')


if __name__ == '__main__':
    main()
