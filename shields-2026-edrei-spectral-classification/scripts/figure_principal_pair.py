#!/usr/bin/env python3
r"""Paper sections 8 and 9 (Riesz envelopes; bands) -- subsec:riesz-support, sec:bands.

fig:collision-filter; prop:collision-filter, thm:principal-pair, eq:sigma-band.

Checks that every claim fig:collision-filter draws is the claim the results make,
and emits the plotted coordinates.  Run with --emit to print the pgfplots blocks.

Model: the self-dual geometric q-Edrei symbol at q = 1/2 (thm:q-rank-order),
D_q(z) = prod (1 + q^m z)/(1 - q^m z), f(t) = D_q(-t), at exterior rank k = 3.
Level roots are the zeros of H_p = (1-p)C + pA, whose Euler expansion

    H_p(t) = sum_j q^{j(j-1)/2} t^j/(q;q)_j * (1 if j even else 1 - 2p)

is a ~25-term series at full precision.

What the figure shows, and what is asserted:

  (A) thm:principal-pair -- the roots of modulus ranks 3 and 4 are a conjugate
      pair at every interior point of the band, real and distinct just outside
      it, and they coalesce at tau_{3,+} > 0 as p -> p_{3,+} and at
      tau_{3,-} < 0 as p -> p_{3,-}.  The pair therefore migrates from the
      positive to the negative real axis; that migration is the geometric
      content the old parameter-line schematic could not show.
  (B) eq:sigma-band -- |t_3| = |t_4| exactly on [p_{3,-}, p_{3,+}] and strictly
      apart outside it, so Sigma_3 cap (0,1) is that single interval.
  (C) prop:collision-filter -- the rank-1 tie |t_1| = |t_2| occupies a strictly
      NESTED subinterval I_1 subsetneq I_3.  Both branches lie inside the
      selected product Xfrak_3, so that equimodular locus carries no rank-3
      charge: this is the j < k case of the proposition, exhibited rather than
      asserted.  The old figure drew the filtered loci as dashed stubs OUTSIDE
      [0,1], which is the even-rank parity case (lem:switching-parity) only.
  (D) lem:real-switching -- the tie is confined to the real p-axis: the two
      moduli are equal only for p real, checked on a complex ring about the
      band.
  (E) The selected inner cluster has exactly k-1 = 2 branches, and its product
      Xfrak_I is real (the index set is stable under conjugation).
"""
import sys
from mpmath import (mp, mpf, mpc, polyroots, findroot, factorial, fabs, arg,
                    pi, sin, nstr, log10)

mp.dps = 50
Q = mpf(1) / 2
K = 3
JTOP = 34
MTRUNC = 200
QP = [mpf(1)]
for _i in range(1, JTOP + 2):
    QP.append(QP[-1] * (1 - Q ** _i))


def f(t):
    r = mpc(1) if isinstance(t, mpc) else mpf(1)
    for m in range(MTRUNC):
        qm = Q ** m
        r *= (1 - qm * t) / (1 + qm * t)
    return r


def dlog(t, order):
    s = mpc(0) if isinstance(t, mpc) else mpf(0)
    for m in range(MTRUNC):
        qm = Q ** m
        s += qm ** order / (1 - qm * t) ** order \
            + (-1) ** (order - 1) * qm ** order / (1 + qm * t) ** order
    return -factorial(order - 1) * s


def fprime(t):
    return f(t) * dlog(t, 1)


def fprime2(t):
    L1 = dlog(t, 1)
    return f(t) * (dlog(t, 2) + L1 ** 2)


def level_roots(p, nwant=6, extraprec=800, maxsteps=500):
    """Roots of H_p ordered by modulus; within a tie the upper one first.

    The checks need the full working precision: they compare two moduli that
    agree to 1e-28 on a band and separate just outside it.  Plotting needs six
    digits, so emit_coordinates lowers both settings.  It runs only after every
    assertion has passed, and no assertion reads its output.
    """
    c = [Q ** (j * (j - 1) // 2) / QP[j] * (1 if j % 2 == 0 else 1 - 2 * p)
         for j in range(JTOP)]
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    r = polyroots(list(reversed(c)), maxsteps=maxsteps, extraprec=extraprec)
    return sorted(r, key=lambda z: (fabs(z), -z.imag))[:nwant]


def critical(k):
    lo, hi = Q ** -(k - 1), Q ** -k
    tp = findroot(lambda t: fprime(t), (lo * mpf('1.02'), hi * mpf('0.98')),
                  solver='anderson', tol=mpf(10) ** -45)
    tm = findroot(lambda t: fprime(t), (-hi * mpf('0.98'), -lo * mpf('1.02')),
                  solver='anderson', tol=mpf(10) ** -45)
    return tp, tm


def band(k):
    tp, tm = critical(k)
    return 1 / (1 - f(tp)), 1 / (1 - f(tm)), tp, tm


def gap(p, j):
    """log10 |t_j| - log10 |t_{j+1}| , the modulus separation at rank j."""
    r = level_roots(p, j + 2)
    return log10(fabs(r[j - 1])) - log10(fabs(r[j]))


def main(emit=False):
    p3p, p3m, t3p, t3m = band(3)
    p1p, p1m, t1p, t1m = band(1)
    print("I_3 = [%s, %s]   tau_{3,+} = %s   tau_{3,-} = %s"
          % (nstr(p3m, 12), nstr(p3p, 12), nstr(t3p, 10), nstr(t3m, 10)))
    print("I_1 = [%s, %s]   tau_{1,+} = %s   tau_{1,-} = %s"
          % (nstr(p1m, 12), nstr(p1p, 12), nstr(t1p, 10), nstr(t1m, 10)))

    # (A) thm:principal-pair
    for s in ('0.02', '0.25', '0.5', '0.75', '0.98'):
        p = p3m + (p3p - p3m) * mpf(s)
        a, b = level_roots(p, 4)[2:4]
        assert fabs(a - mp.conj(b)) < mpf(10) ** -30, (s, a, b)
        assert fabs(a.imag) > mpf(10) ** -20, (s, a)
    # the coalescence is quadratic (Morse): expanding f about tau gives
    #   (t - tau)^2 = 2(p - p_*)/(f''(tau) p p_*),
    # so Im t_+ ~ sqrt(2|p - p_*|/(|f''(tau)| p_*^2)).  Assert that law, not a
    # bare distance: the pair leaves tau like sqrt, so any fixed tolerance is
    # either vacuous or false depending only on how close p is taken.
    for p_star, tau in ((p3p, t3p), (p3m, t3m)):
        sgn = -1 if p_star == p3p else 1
        prev = None
        for e in ('1e-5', '1e-7', '1e-9', '1e-11'):
            eps = mpf(e)
            p = p_star + sgn * eps
            a, b = level_roots(p, 4)[2:4]
            assert fabs(a - mp.conj(b)) < mpf(10) ** -30
            pred = mp.sqrt(2 * eps / (fabs(fprime2(tau)) * p_star ** 2))
            r = fabs(a.imag) / pred
            if prev is not None:
                assert fabs(r - 1) < fabs(prev - 1), (e, r, prev)
            prev = r
        assert fabs(prev - 1) < mpf('1e-4'), (tau, prev)
        assert fabs(a.real - tau) < mpf('1e-8'), (tau, a)
    print("(A)   ranks 3,4 conjugate throughout the open band; quadratic "
          "coalescence at tau_{3,+} > 0 and tau_{3,-} < 0")
    assert t3p > 0 > t3m
    print("      the pair migrates from +%s to %s" % (nstr(t3p, 8), nstr(t3m, 8)))

    # (B) eq:sigma-band
    for s in ('0.05', '0.4', '0.6', '0.95'):
        p = p3m + (p3p - p3m) * mpf(s)
        assert fabs(gap(p, 3)) < mpf(10) ** -28, (s, gap(p, 3))
    for p in (p3p * mpf('1.0000005'), p3m * mpf('0.9999995')):
        assert fabs(gap(p, 3)) > mpf('1e-6'), (p, gap(p, 3))
    print("(B)   |t_3| = |t_4| on the band, strictly apart just outside: "
          "Sigma_3 cap (0,1) is one interval")

    # (C) prop:collision-filter -- the rank-1 tie is a nested subinterval
    assert p3m < p1m and p1p < p3p, (p1m, p1p, p3m, p3p)
    for s in ('0.3', '0.5', '0.7'):
        p = p1m + (p1p - p1m) * mpf(s)
        assert fabs(gap(p, 1)) < mpf(10) ** -28, (s, gap(p, 1))
    mid_out = (p3m + p1m) / 2                       # inside I_3, outside I_1
    assert fabs(gap(mid_out, 1)) > mpf('1e-3'), gap(mid_out, 1)
    assert fabs(gap(mid_out, 3)) < mpf(10) ** -28
    print("(C)   I_1 strictly inside I_3; on I_3 \\ I_1 the rank-1 moduli are "
          "apart while ranks 3,4 stay tied")
    print("      both rank-1 branches lie in Xfrak_3, so that tie carries no "
          "rank-3 charge (j < k)")

    # (D) lem:real-switching -- ties only on the real axis
    c0, h0 = (p3p + p3m) / 2, (p3p - p3m) / 2
    closest = None
    for i in range(24):
        ang = 2 * pi * mpf(i) / 24
        z = c0 + h0 * mpf('0.6') * mpc(mp.cos(ang), mp.sin(ang))
        if fabs(z.imag) < mpf('1e-3'):
            continue                                 # a real point: tie allowed
        g = fabs(gap(z, 3))
        closest = g if closest is None else min(closest, g)
    assert closest > mpf('1e-9'), closest
    print("(D)   off the real axis the two moduli separate "
          "(smallest |gap| on the test ring = %s)" % nstr(closest, 6))

    # (E) inner cluster
    inner = level_roots(c0, K + 1)[:K - 1]
    assert len(inner) == 2
    prod = inner[0] * inner[1]
    assert fabs(prod.imag) < mpf(10) ** -28, prod
    print("(E)   inner selected cluster has k-1 = 2 branches, product real: %s"
          % nstr(prod.real, 10))

    # (F) prop:collision-filter, the j > k case.  Ranks 5,6 tie on their own
    # band, which by thm:q-rank-order strictly contains I_3.  Neither branch
    # lies in Xfrak_3, so that tie carries no rank-3 charge either.  Drawing it
    # is what makes the figure exhibit all three cases of the proposition.
    p5p, p5m, _t5p, _t5m = band(5)
    assert p5m < p3m and p3p < p5p, (p5m, p3m, p3p, p5p)
    for s in ('0.2', '0.5', '0.8'):
        p = p5m + (p5p - p5m) * mpf(s)
        assert fabs(gap(p, 5)) < mpf(10) ** -28, (s, gap(p, 5))
    for p in (p5p * mpf('1.0000005'), p5m * mpf('0.9999995')):
        assert fabs(gap(p, 5)) > mpf('1e-7'), (p, gap(p, 5))
    mid_out5 = (p5p + p3p) / 2                      # inside I_5, outside I_3
    assert fabs(gap(mid_out5, 5)) < mpf(10) ** -28
    assert fabs(gap(mid_out5, 3)) > mpf('1e-4'), gap(mid_out5, 3)
    print("(F)   I_3 strictly inside I_5; on I_5 \\ I_3 ranks 5,6 stay tied "
          "while ranks 3,4 are apart")
    print("      neither rank-5 branch lies in Xfrak_3, so that tie carries no "
          "rank-3 charge (j > k)")

    print("\nALL CHECKS PASSED")
    if emit:
        emit_coordinates(p3p, p3m, p1p, p1m, t3p, t3m)


def emit_coordinates(p3p, p3m, p1p, p1m, t3p, t3m):
    mp.dps = 25                        # plotting precision; see level_roots
    roots = lambda p, n: level_roots(p, n, extraprec=120, maxsteps=200)
    def fmt(pairs, per=4):
        out, cur = [], []
        for x, y in pairs:
            cur.append("(%s,%s)" % (nstr(x, 6), nstr(y, 6)))
            if len(cur) == per:
                out.append(" ".join(cur))
                cur = []
        if cur:
            out.append(" ".join(cur))
        return "\n".join(out)

    # panel (a): trajectories across the whole band, graded to both endpoints
    NP = 180
    traj = {j: [] for j in range(1, 5)}
    for i in range(NP + 1):
        p = p3m + (p3p - p3m) * (1 + sin(-pi / 2 + pi * mpf(i) / NP)) / 2
        r = roots(p, 5)
        for j in range(1, 5):
            traj[j].append((r[j - 1].real, r[j - 1].imag))
    for j in range(1, 5):
        print("%% ---- panel (a): rank-%d trajectory ----" % j)
        print(fmt(traj[j]))
    print("%% ---- panel (a): coalescence points ----")
    print("(%s,0) (%s,0)" % (nstr(t3p, 8), nstr(t3m, 8)))

    # panel (b): moduli against 1-p on a log axis.  On a linear p-axis both
    # bands fill almost all of (0,1) and the nesting I_1 subset I_3 is a
    # half-percent effect; against 1-p the two separations sit a factor of
    # three apart.  Self-duality makes the lower half the mirror image, so only
    # the upper half is drawn.
    # The range is the axis range of the figure, so the curves reach both
    # spines instead of stopping short of them.
    NG = 120
    lo, hi = mpf('7e-4'), mpf('0.52')
    mods = {j: [] for j in range(1, 7)}
    for i in range(NG + 1):
        u = lo * (hi / lo) ** (mpf(i) / NG)
        r = roots(1 - u, 6)
        for j in range(1, 7):
            mods[j].append((u, fabs(r[j - 1])))

    # Each consecutive pair (2j-1, 2j) is equimodular on its own band and apart
    # outside it.  Where it is tied the two curves coincide, so plotting both
    # overprints one dash pattern on another and the tie reads as a solid line.
    # Emit the lower branch over the whole range and the upper one only where
    # the pair is genuinely apart, carrying the meeting point so the two join.
    TIE = mpf(10) ** -20
    for j in (1, 3, 5):
        low, upp = mods[j], mods[j + 1]
        apart = [i for i in range(NG + 1)
                 if fabs(low[i][1] - upp[i][1]) > TIE * upp[i][1]]
        print("%% ---- panel (b): |t_%d| vs 1-p, and |t_%d| where the two are "
              "equimodular ----" % (j, j + 1))
        print(fmt(low))
        if apart:
            last = max(apart)
            print("%% ---- panel (b): |t_%d| where the pair is apart "
                  "(%d of %d samples) ----" % (j + 1, len(apart), NG + 1))
            print(fmt(upp[:last + 1] + [low[last + 1]] if last + 1 <= NG
                      else upp[:last + 1]))
        else:
            print("%% ---- |t_%d| tied throughout the plotted range ----"
                  % (j + 1))
    print("%% ---- panel (b): band marks, as 1-p ----")
    print("1-p_{3,+} = %s   1-p_{1,+} = %s" % (nstr(1 - p3p, 8), nstr(1 - p1p, 8)))


if __name__ == "__main__":
    main(emit="--emit" in sys.argv)
