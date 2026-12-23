r"""Paper section 7 (sec:exterior-asymptotics), rem:structural-rank-duality.

WHAT THE REMARK MAY AND MAY NOT SAY.  The dual endpoint is reached by reflecting
the level roots, and there are two routes to that reflection.  The route through
the factors is WRONG when \(\gamma>0\): with

    A^f(t)  = e^{-\gamma t}\prod_i(1-\alpha_i t),   C^f(t) = \prod_j(1+\beta_j t),

the involution \eqref{eq:dual-def} exchanges the two parameter lists but leaves
the exponential in the numerator of \(f^\vee\), so

    A^{f^\vee}(t) = e^{-\gamma t} C^f(-t),      C^{f^\vee}(t) = e^{-\gamma t} A^f(-t),

and the bare equalities \(A^{f^\vee}(t)=C^f(-t)\), \(C^{f^\vee}(t)=A^f(-t)\) and
\(H^{f^\vee}_{1-p}(t)=H^f_p(-t)\) all fail off \(\gamma=0\).  What survives is
what the remark needs: every one of the three is off by the SAME nonvanishing
factor \(e^{-\gamma t}\), so the zero sets are unchanged and

    H^{f^\vee}_{1-p}(t) = e^{-\gamma t} H^f_p(-t)

reflects the level-root multiset exactly.  That is the route the remark takes,
through \eqref{eq:T-involution} and the proof of Theorem \ref{thm:X-duality},
which are about \(h\) and its inverse branches and so never touch the
exponential.

ASSERTED HERE:

  (A) the three ratios are EXACTLY \(e^{-\gamma t}\), symbolically in
      \(\gamma\), \(t\) and \(p\), and the three bare differences are nonzero
      for \(\gamma>0\) and zero at \(\gamma=0\).  This is what makes the
      correction a correction rather than a preference.
  (B) \(T(1/p)=1/(1-p)\), the bridge from \eqref{eq:T-involution} to the
      parameter pair \((p,1-p)\).
  (C) on a rational witness the level-root multiset of \(f\) at \(1-p\) is
      exactly \(-1\) times that of \(f^\vee\) at \(p\), and the ordered moduli
      agree term by term.
  (D) the remark's conclusion, on the mirror of check_bank151_witness.py's
      configuration: with the rank-\(1\) DENOMINATOR gap closed,
      \(y_1=y_2=1\) and \(x_1<x_2\), the roots of modulus ranks 1 and 2 are a
      nonreal conjugate pair at every tested \(p\) approaching 0, and are real
      and separated near 1.  So the locus reaches the LOWER endpoint and is
      still one interval, which is the dual of the numerator statement.

The rational witnesses have \(\gamma=0\), where \(H_p\) is a polynomial and the
level roots are exact; the \(\gamma>0\) content is (A), which is symbolic.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import sympy as sp

import check_stratum_widen as S
from check_stratum_widen import mp, ok, make_rational, exact_level_roots


# ---------------------------------------------------------------- (A) and (B)

def factor_route_is_off_by_the_exponential():
    """Exact, in sympy, with gamma symbolic."""
    t, g, p = sp.symbols('t gamma p')
    al = [sp.Rational(1), sp.Rational(1, 2), sp.Rational(1, 5)]
    be = [sp.Rational(1, 3), sp.Rational(2, 3)]

    def A(gam, zs, var):
        return sp.exp(-gam * var) * sp.prod([1 - z * var for z in zs])

    def C(zs, var):
        return sp.prod([1 + z * var for z in zs])

    A_f, C_f = A(g, al, t), C(be, t)
    A_fv, C_fv = A(g, be, t), C(al, t)          # duality exchanges the lists

    ok(sp.simplify(A_fv / C_fv - 1 / (A_f.subs(t, -t) / C_f.subs(t, -t))) == 0,
       "dual symbol is not 1/f(-t)")

    H = lambda P, Aa, Cc: (1 - P) * Cc + P * Aa
    pairs = [("A", A_fv, C_f.subs(t, -t)),
             ("C", C_fv, A_f.subs(t, -t)),
             ("H", H(1 - p, A_fv, C_fv), H(p, A_f, C_f).subs(t, -t))]

    sub = {g: sp.Rational(3, 7), t: sp.Rational(5, 4), p: sp.Rational(2, 5)}
    for name, lhs, rhs in pairs:
        ok(sp.simplify(lhs / rhs - sp.exp(-g * t)) == 0,
           "dual %s: ratio is not exp(-gamma t)" % name)
        # the bare equality fails, and failing is a numeric fact, not a
        # structural one: evaluate the difference at one gamma > 0
        gap = abs(sp.N((lhs - rhs).subs(sub), 40))
        ok(gap > sp.Rational(1, 1000),
           "dual %s: bare equality holds at gamma=3/7, gap %s" % (name, gap))
        ok(sp.simplify((lhs - rhs).subs(g, 0)) == 0,
           "dual %s: bare equality fails even at gamma=0" % name)
        # the ratio never vanishes, which is why the zero sets survive
        ok(abs(sp.N(sp.exp(-g * t).subs(sub), 40)) > sp.Rational(1, 100),
           "dual %s: ratio too small to be nonvanishing" % name)
    print("  (A) the three factor identities are each off by exactly "
          "exp(-gamma t), nonzero for gamma>0 and zero at gamma=0")

    T = lambda w: -w / (1 - w)
    ok(sp.simplify(T(1 / p) - 1 / (1 - p)) == 0, "T(1/p) != 1/(1-p)")
    ok(sp.simplify(T(T(p)) - p) == 0, "T is not an involution")
    print("  (B) T(1/p) = 1/(1-p) and T is an involution")


# -------------------------------------------------------------------- (C)

def level_roots_reflect(xs, ys, k, ps):
    """The multiset at 1-p for f is minus the multiset at p for f-dual."""
    f = make_rational("f", xs, ys, k)
    fv = make_rational("fdual", ys, xs, k)      # \eqref{eq:dual-def}
    for p in ps:
        p = mp.mpf(p)
        rf = exact_level_roots(f, 1 - p)
        rv = exact_level_roots(fv, p)
        ok(len(rf) == len(rv),
           "reflection: %d roots at 1-p against %d at p" % (len(rf), len(rv)))
        # sorted by modulus already; pair off by nearest and check t <-> -t
        used = [False] * len(rv)
        for a in rf:
            best, bi = None, -1
            for i, b in enumerate(rv):
                if used[i]:
                    continue
                d = abs(a + b)
                if best is None or d < best:
                    best, bi = d, i
            used[bi] = True
            ok(best < mp.mpf(10) ** (-25),
               "reflection: root %s has no image -t (gap %s)"
               % (mp.nstr(a, 10), mp.nstr(best, 6)))
        for a, b in zip(rf, rv):
            ok(abs(abs(a) - abs(b)) < mp.mpf(10) ** (-25),
               "reflection: ordered moduli disagree, %s against %s"
               % (mp.nstr(abs(a), 12), mp.nstr(abs(b), 12)))
    print("  (C) level-root multisets reflect by t -> -t and the ordered "
          "moduli agree, at %d parameters" % len(ps))


# -------------------------------------------------------------------- (D)

def dual_structural_endpoint():
    """Mirror of check_bank151_witness.py: the DENOMINATOR gap closed at k=1."""
    xs, ys, k = [mp.mpf(1) / 2, mp.mpf(3) / 2, mp.mpf(5) / 2], [1, 1, 3], 1
    sym = make_rational("dual-structural", xs, ys, k)

    ok(ys[0] == ys[1], "witness: the rank-1 pole gap is not closed")
    ok(xs[0] < xs[1], "witness: the rank-1 zero gap is not open")

    near_zero = [mp.mpf(10) ** (-e) for e in range(2, 13)]
    for p in near_zero:
        rs = exact_level_roots(sym, p)
        ok(len(rs) >= k + 1, "witness: only %d roots at p=%s" % (len(rs), mp.nstr(p, 4)))
        t1, t2 = rs[k - 1], rs[k]
        ok(abs(mp.im(t1)) > mp.mpf(10) ** (-20),
           "witness: rank-1 root is real at p=%s" % mp.nstr(p, 4))
        ok(abs(t1 - mp.conj(t2)) < mp.mpf(10) ** (-25),
           "witness: ranks 1,2 are not a conjugate pair at p=%s" % mp.nstr(p, 4))
        ok(abs(abs(t1) - abs(t2)) < mp.mpf(10) ** (-25),
           "witness: ranks 1,2 not equimodular at p=%s" % mp.nstr(p, 4))
    print("  (D) ranks 1,2 are an equimodular nonreal conjugate pair at every "
          "p down to 1e-12: the LOWER endpoint is structural")

    for p in [mp.mpf(1) - mp.mpf(10) ** (-e) for e in range(2, 9)]:
        rs = exact_level_roots(sym, p)
        t1, t2 = rs[k - 1], rs[k]
        ok(abs(mp.im(t1)) < mp.mpf(10) ** (-20)
           and abs(mp.im(t2)) < mp.mpf(10) ** (-20),
           "witness: ranks 1,2 nonreal near p=1 (%s)" % mp.nstr(p, 8))
        ok(abs(t1) < abs(t2) - mp.mpf(10) ** (-15),
           "witness: ranks 1,2 equimodular near p=1 (%s)" % mp.nstr(p, 8))
    print("      and real and separated near p=1, so the locus is one interval "
          "and not all of (0,1)")


def main():
    print("rem:structural-rank-duality -- the reflection route, and why the "
          "factor route is wrong for gamma>0\n")
    factor_route_is_off_by_the_exponential()
    level_roots_reflect([1, 2, 4], [mp.mpf(1) / 2, mp.mpf(3) / 2, 3], 1,
                        ["0.1", "0.25", "0.4", "0.5", "0.6", "0.75", "0.9"])
    level_roots_reflect([1, 1, 3], [mp.mpf(1) / 2, mp.mpf(3) / 2, mp.mpf(5) / 2],
                        1, ["0.05", "0.3", "0.7", "0.95"])
    dual_structural_endpoint()

    print("\nALL PASS -- %d assertions" % S.CHECKS[0])


if __name__ == "__main__":
    main()
