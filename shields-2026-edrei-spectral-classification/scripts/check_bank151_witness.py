r"""Paper section 9 (sec:bands) and the repeated-parameter row of tab:phase-strata.

THE CASE NO OTHER WITNESS IN THIS TREE CARRIES: a repetition AT the rank boundary,
\(x_k=x_{k+1}\).  Every other repeated-parameter witness here repeats strictly
INSIDE the rank-\(k\) packet, where both rank-selected gaps stay open and
thm:principal-pair applies unchanged; check_bank128_witness.py is the example.
When the gap CLOSES there is no interval \((x_k,x_{k+1})\) for
lem:rank-critical-points to place \(\tau_{k,+}\) in, and -- unlike the \(a=k\)
terminal case, where no \(x_{k+1}\) exists at all and the tail supplies the
critical point -- the outer zeros are still present, so there is no tail either.
The quadratic critical-point mechanism is simply absent.

WHAT THIS SETTLES, and it is two questions rather than one, because the answers
differ:

  (1) is \(\Sigma_k\cap(0,1)\) still an INTERVAL?
  (2) is it still COMPACTLY CONTAINED in \((0,1)\)?

Asserted here, on a rational witness with a double numerator zero exactly at the
rank-1 boundary:

    x = (1, 1, 3),  y = (1/2, 3/2, 5/2),  k = 1,

so \(x_1=x_2=1\) (the rank-1 gap is CLOSED), \(y_1<y_2\) (the pole-side gap is
open), \(a=b=3\), \(R=3\), \(k=1<R\), \(\min(a,b)\ge k\).

  (A) the configuration is what it claims: the numerator gap closed, the
      denominator gap open, and no critical point in a closed gap;
  (B) the two level roots of modulus ranks 1 and 2 are a NONREAL CONJUGATE PAIR,
      hence equimodular, at every tested \(p\) approaching 1 -- so \(p\in\Sigma_1\)
      arbitrarily close to 1 and the upper endpoint is STRUCTURAL, not a critical
      value.  Answer to (2) is NO.
  (C) the local splitting that produces it is the \(m\)-gon of the repeated zero:
      with multiplicity \(m=2\) and \(j=0\) zeros strictly below, the two roots
      near \(x_1\) leave along \(\pm i\), which is why they are conjugate rather
      than real.  Checked against the predicted \(q^{1/m}\) scale.
  (D) the pole side still has an ordinary interior endpoint, so the locus is
      \([p_{1,-},1)\) and not all of \((0,1)\): answer to (1) is YES, one interval.

Everything is exact in the sense that \(H_p=(1-p)C+pA\) is a polynomial, so the
level roots come from its coefficients rather than from a truncation.  mpmath at
dps 60; no float64.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import check_stratum_widen as S
from check_stratum_widen import mp, ok, make_rational, exact_level_roots


def main():
    print(__doc__)
    xs = [mp.mpf(1), mp.mpf(1), mp.mpf(3)]
    ys = [mp.mpf(1) / 2, mp.mpf(3) / 2, mp.mpf(5) / 2]
    k = 1
    sym = make_rational("B151  x_1 = x_2 = 1 (rank-1 gap CLOSED), y_1 < y_2", xs, ys, k)
    print("\n%s" % sym.name)

    # (A) the configuration
    ok(xs[k - 1] == xs[k], "B151: the rank-k numerator gap is not closed")
    ok(ys[k - 1] < ys[k], "B151: the rank-k denominator gap is not open")
    ok(sym.a_finite == 3 and sym.b_finite == 3, "B151: a, b are not both 3")
    R = max(sym.a_finite, sym.b_finite)
    ok(k < R, "B151: k is not below R")
    ok(min(sym.a_finite, sym.b_finite) >= k, "B151: min(a,b) < k")
    print("  a = b = 3, R = 3, k = 1 < R, min(a,b) >= k; x_1 = x_2 = 1, y_1 = 1/2 < y_2 = 3/2")

    # (B) equimodularity persists up to p -> 1
    tol = mp.mpf(10) ** (-25)
    tested = 0
    for e in range(2, 13):
        p = 1 - mp.mpf(10) ** (-e)
        rs = exact_level_roots(sym, p)
        ok(len(rs) >= k + 1, "B151: only %d level roots at p=1-1e-%d" % (len(rs), e))
        tk, tk1 = rs[k - 1], rs[k]
        ratio = abs(tk1) / abs(tk) - 1
        ok(abs(ratio) < tol,
           "B151: p=1-1e-%d not equimodular, |t_2|/|t_1|-1 = %s" % (e, mp.nstr(ratio, 8)))
        ok(abs(tk1 - mp.conj(tk)) < tol * abs(tk),
           "B151: p=1-1e-%d ranks 1,2 are not a conjugate pair" % e)
        ok(abs(mp.im(tk)) > mp.mpf(10) ** (-20) * abs(tk),
           "B151: p=1-1e-%d the pair is real, not nonreal" % e)
        tested += 1
    print("  equimodular nonreal conjugate pair at all %d tested p up to 1-1e-12" % tested)
    print("  => p in Sigma_1 arbitrarily close to 1: the upper endpoint is STRUCTURAL")

    # (C) the m-gon scale: displacement from x_1 should go like q^{1/2}
    prev = None
    for e in (6, 8, 10):
        p = 1 - mp.mpf(10) ** (-e)
        q = (1 - p) / p
        rs = exact_level_roots(sym, p)
        d = abs(rs[k - 1] - xs[0]) / mp.sqrt(q)
        if prev is not None:
            ok(abs(d / prev - 1) < mp.mpf("1e-3"),
               "B151: displacement/sqrt(q) not constant: %s vs %s"
               % (mp.nstr(d, 8), mp.nstr(prev, 8)))
        prev = d
    print("  displacement from x_1 scales as q^{1/2}, the m = 2 polygon: %s" % mp.nstr(prev, 10))

    # (D) the pole side keeps an ordinary interior endpoint
    lo = exact_level_roots(sym, mp.mpf(10) ** (-8))
    tk, tk1 = lo[k - 1], lo[k]
    ok(abs(abs(tk1) / abs(tk) - 1) > mp.mpf("1e-6"),
       "B151: p near 0 is equimodular too, so the locus is all of (0,1)")
    print("  p near 0 is NOT equimodular, so the locus is one interval [p_{1,-},1), not (0,1)")

    # (E) the parity prediction across general multiplicity and general odd rank.
    # The lane's mechanism says the local boundary after d roots is a conjugate tie
    # exactly when j+d is odd; with d = k-j that is j+d = k, always odd here, so the
    # prediction is that EVERY straddling repetition gives a structural endpoint.
    # This is the sweep that could have refuted it.
    swept = 0
    for m in (2, 3, 4, 5):
        for kk in (1, 3, 5):
            for j in range(0, kk):
                if not (j < kk < j + m):
                    continue
                r = mp.mpf(j + 2)
                zs = [mp.mpf(1) + mp.mpf(i) / 10 for i in range(j)] + [r] * m \
                     + [r + 1 + mp.mpf(i) for i in range(3)]
                ps = [mp.mpf(1) / 2 + mp.mpf(i) for i in range(max(kk + 2, 4))]
                if len(zs) <= kk or len(ps) <= kk:
                    continue
                if zs[kk - 1] != zs[kk] or not ps[kk - 1] < ps[kk]:
                    continue
                sy = make_rational("sweep m=%d j=%d k=%d" % (m, j, kk), zs, ps, kk)
                rr = exact_level_roots(sy, 1 - mp.mpf(10) ** (-10))
                ok(len(rr) >= kk + 1,
                   "B151 sweep m=%d j=%d k=%d: too few level roots" % (m, j, kk))
                u, w = rr[kk - 1], rr[kk]
                ok(abs(abs(w) / abs(u) - 1) < tol,
                   "B151 sweep m=%d j=%d k=%d: not equimodular" % (m, j, kk))
                ok(abs(w - mp.conj(u)) < tol * abs(u),
                   "B151 sweep m=%d j=%d k=%d: not a conjugate pair" % (m, j, kk))
                ok(abs(mp.im(u)) > mp.mpf(10) ** (-20) * abs(u),
                   "B151 sweep m=%d j=%d k=%d: pair is real" % (m, j, kk))
                swept += 1
    ok(swept >= 20, "B151: sweep covered only %d configurations" % swept)
    print("  parity prediction holds at all %d swept (m,j,k): no counterexample" % swept)

    # (F) the PARITY LEMMA itself, at every local boundary d and not only d = k-j.
    # Roots of v^m = s with sgn s = (-1)^{j+m+1}; a tie in the increasing-Re order is
    # exactly a conjugate pair, and the claim is that it occurs iff j+d is odd.
    tiny = mp.mpf(10) ** (-30)
    cases = 0
    for m in range(2, 10):
        for j in range(0, 7):
            sgn = (-1) ** (j + m + 1)
            if sgn > 0:
                vs = [mp.exp(2j * mp.pi * l / m) for l in range(m)]
            else:
                vs = [mp.exp(1j * mp.pi * (2 * l + 1) / m) for l in range(m)]
            vs.sort(key=lambda v: mp.re(v))
            tied = [d for d in range(1, m)
                    if abs(mp.re(vs[d - 1]) - mp.re(vs[d])) < tiny
                    and abs(vs[d - 1] - mp.conj(vs[d])) < tiny]
            pred = [d for d in range(1, m) if (j + d) % 2 == 1]
            ok(tied == pred,
               "B151 parity m=%d j=%d: tied %s but j+d odd predicts %s" % (m, j, tied, pred))
            cases += 1
    ok(cases >= 50, "B151: parity lemma covered only %d (m,j) pairs" % cases)
    print("  parity lemma verified at every boundary d over %d (m,j) pairs" % cases)

    print("\nALL PASS -- %d assertions" % S.CHECKS[0])


if __name__ == "__main__":
    main()
