#!/usr/bin/env python3
r"""Paper section 6 (Oscillatory exterior transfer matrices) -- cor:operator-dual.

cor:operator-dual states, on a strict rank-k stratum,

    spec(\what K^{f^\vee}_{n,k}) = spec(\what K^f_{n,k})^{-1},

with f^\vee(t)=1/f(-t) the Edrei dual, which swaps the numerator and denominator
parameters (alpha <-> beta) and keeps gamma.  This script certifies two things
the corollary's (now stated) hypothesis rests on.

(1) On a STRICT rank-k stratum -- Delta_{n,k}>0 and Delta_{k,n}>0 -- the identity
    holds: the characteristic polynomial of \what K^{f^\vee}_{n,k} is the reversed
    characteristic polynomial of \what K^f_{n,k} (its roots are the reciprocals),
    and \what K^f_{n,k} is nonsingular so the reciprocals exist.  Checked exactly.

    Strictness is symmetric under alpha<->beta: (n,k) is strict for f iff strict
    for f^\vee (the two hook conditions Delta_{n,k}>0, Delta_{k,n}>0 swap into each
    other), so the single hypothesis "strict rank-k stratum" gives both blocks.

(2) OFF a strict stratum the statement is not even well posed: where a hook minor
    of f or f^\vee vanishes, the corresponding T_{n,k} is singular and the transfer
    block is undefined.  Two such (n,k) are exhibited, which is why the corollary
    carries the strict-stratum hypothesis rather than asserting the identity on the
    whole symbol class.

Exact arithmetic throughout.
"""

import sympy as sp

lam = sp.symbols('lambda')
z = sp.symbols('z')


def dcoeffs(al, be, N):
    D = sp.prod([(1 + a * z) for a in al]) / sp.prod([(1 - b * z) for b in be])
    P = sp.Poly(sp.expand(sp.series(D, z, 0, N + 1).removeO()), z)
    return [sp.nsimplify(P.coeff_monomial(z ** i)) for i in range(N + 1)]


def Tmat(al, be, n, k):
    d = dcoeffs(al, be, n + k + 2)
    dd = lambda m: d[m] if 0 <= m < len(d) else sp.Integer(0)
    return sp.Matrix(n, n, lambda i, j: dd(k + j - i))


def hook(al, be, n, k):
    return Tmat(al, be, n, k).det()


def Kblock(al, be, n, k):
    r"""\what K_{n,k} = (E_n T_{n,k}^{-1} E_n) on rows 0..m-1, cols k..n-1."""
    Ti = Tmat(al, be, n, k).inv()
    m = n - k
    return sp.Matrix(m, m, lambda u, v: (-1) ** (u + k + v) * Ti[u, k + v])


def monic_charpoly(M):
    p = sp.Poly(M.charpoly(lam).as_expr(), lam)
    return sp.Poly(p.as_expr() / p.LC(), lam)


def reversed_monic(p, m):
    q = sp.Poly(sp.expand(lam ** m * p.as_expr().subs(lam, 1 / lam)), lam)
    return sp.Poly(q.as_expr() / q.LC(), lam)


# strict rational strata (both hook minors > 0), k < R
STRICT = [([1, 2], [sp.Rational(1, 2), sp.Rational(1, 3)], 4, 1),
          ([2], [1, sp.Rational(1, 3)], 4, 1),
          ([1, 2], [3, sp.Rational(1, 5)], 5, 1),
          ([1, 2, 3], [1, sp.Rational(1, 2)], 5, 1)]

if __name__ == '__main__':
    print("=" * 74)
    print("cor:operator-dual: spec(K^{f^vee}) = spec(K^f)^{-1} on strict strata")
    print("=" * 74)
    ok = True
    for al, be, n, k in STRICT:
        al = [sp.nsimplify(x) for x in al]
        be = [sp.nsimplify(x) for x in be]
        Dnk, Dkn = hook(al, be, n, k), hook(al, be, k, n)
        assert Dnk > 0 and Dkn > 0, f"a={len(al)},b={len(be)},n={n},k={k} not strict"
        # strictness is alpha<->beta symmetric
        assert (hook(be, al, n, k) > 0 and hook(be, al, k, n) > 0), "dual not strict!"
        Kf, Kfv = Kblock(al, be, n, k), Kblock(be, al, n, k)
        m = n - k
        pf, pfv = monic_charpoly(Kf), monic_charpoly(Kfv)
        match = sp.simplify(pfv.as_expr() - reversed_monic(pf, m).as_expr()) == 0
        nonsing = pf.eval(0) != 0
        ok &= match and nonsing
        print(f"  a={len(al)},b={len(be)},n={n},k={k}: strict both f,f^vee; m={m}; "
              f"charpoly(K^fvee)=reverse charpoly(K^f): {match}; K^f nonsingular: {nonsing}")
        assert match, "spectrum-inversion identity FAILS on a strict stratum"

    print("\nwhy the hypothesis is needed -- non-strict (n,k) where a block is undefined:")
    for al, be, n, k, why in [([1], [], 2, 1, "Delta_{1,2}=d_2=0 for f=1+z"),
                              ([1], [1], 3, 2, "Delta_{3,2}=0 for f=(1+z)/(1-z)")]:
        al = [sp.nsimplify(x) for x in al]
        be = [sp.nsimplify(x) for x in be]
        singular = (Tmat(al, be, k, n).det() == 0) or (Tmat(be, al, n, k).det() == 0) \
                   or (Tmat(al, be, n, k).det() == 0)
        print(f"  a={len(al)},b={len(be)},n={n},k={k}: some T singular = {singular}  ({why})")
        assert singular, "expected a singular block off the strict stratum"

    print("\n1B-3:", "ALL OPERATOR-DUAL SPECTRUM CHECKS PASSED" if ok else "FAILED")
