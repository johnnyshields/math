#!/usr/bin/env python3
r"""Paper section 6 (Oscillatory exterior transfer matrices) -- sec:transfer, thm:transfer.

thm:transfer concludes that \what K_{n,k} is oscillatory on a strict rank-k
stratum whenever gamma>0 or k<R.  The gamma>0 branch is the part that is not a
rational k<R statement: when gamma>0 the symbol is a Polya-frequency sequence
with an exponential factor, so every skew-hook minor eq:app-skew-hook-criterion
is positive by Karlin's part (b) (rem:Karlin-hook, "Parts (a) and (b) are
unaffected"), independently of a, b, and the rank.  Then \what K_{n,k} is
totally nonnegative, nonsingular, and has positive first sub- and
super-diagonals, hence oscillatory (Gantmacher-Krein).

This script certifies that branch directly, at the ranks the widened statement
newly reaches -- k >= R, both parities -- where the rational criterion k<R does
NOT apply.  For each gamma>0 symbol and each strict stratum (Delta_{n,k}>0 and
Delta_{k,n}>0) it forms \what K_{n,k} in exact arithmetic and asserts

    (i)   total nonnegativity  (no negative minor),
    (ii)  nonsingularity       (det != 0),
    (iii) positive first sub- and super-diagonal entries,

the three hypotheses of the oscillation theorem the proof invokes.  A single
negative minor, a singular block, or a nonpositive nearest off-diagonal at any
k >= R would refute the widened statement.
"""

import itertools
import sympy as sp


def d_coeffs(gamma, alphas, betas, N):
    r"""Exact d_0..d_N of e^{gamma z} prod(1+alpha z)/prod(1-beta z)."""
    c = [sp.Integer(0)] * (N + 1)
    fact = sp.Integer(1)
    for n in range(N + 1):
        c[n] = sp.Rational(gamma) ** n / fact if n else sp.Integer(1)
        fact *= (n + 1)
    for a in alphas:
        for m in range(N, 0, -1):
            c[m] += sp.Rational(a) * c[m - 1]
    for b in betas:
        for m in range(1, N + 1):
            c[m] += sp.Rational(b) * c[m - 1]
    return c


def d_of(c):
    return lambda m: (c[m] if 0 <= m < len(c) else sp.Integer(0))


def T_block(d, rows, cols, k):
    return sp.Matrix(len(rows), len(cols),
                     lambda i, j: d(k + cols[j] - rows[i]))


def hook_minor(d, n, k):
    r"""Delta_{n,k} = det[d_{k+j-i}]_{i,j=0}^{n-1}."""
    return T_block(d, list(range(n)), list(range(n)), k).det()


def K_block(d, n, k):
    r"""\what K_{n,k} = (E_n T_{n,k}^{-1} E_n) restricted to rows 0..m-1,
    cols k..n-1, with E_n the alternating-sign conjugation; entry
    (u,v) = (-1)^{u+k+v} (T^{-1})_{u,\,k+v}."""
    T = T_block(d, list(range(n)), list(range(n)), k)
    Tinv = T.inv()
    m = n - k
    return sp.Matrix(m, m,
                     lambda u, v: (-1) ** (u + k + v) * Tinv[u, k + v])


def min_minor_sign(M):
    """Return (num_negative_minors, is_nonsingular) over all square minors."""
    r = M.shape[0]
    neg = 0
    for t in range(1, r + 1):
        for R in itertools.combinations(range(r), t):
            for C in itertools.combinations(range(r), t):
                v = M.extract(list(R), list(C)).det()
                if v < 0:
                    neg += 1
    return neg


def tridiagonal_positive(M):
    r = M.shape[0]
    if r == 1:
        return M[0, 0] > 0
    ok = True
    for i in range(r - 1):
        ok = ok and M[i, i + 1] > 0 and M[i + 1, i] > 0
    return ok


# gamma>0 symbols: (label, gamma, alphas, betas, R=max(a,b))
SYMBOLS = [
    ("e^z",                  1, [],               [],            0),
    ("e^z(1+z)",             1, [1],              [],            1),
    ("e^z(1+z/2)(1-z/3)^-1", 1, [sp.Rational(1, 2)], [sp.Rational(1, 3)], 1),
    ("e^z(1+z)^2(1-z)^-1",   1, [1, 1],           [1],           2),
    ("e^{z/2}(1+z)^2(1-z)^-2", sp.Rational(1, 2), [1, 1], [1, 1], 2),
]

if __name__ == '__main__':
    print("=" * 74)
    print("gamma>0 oscillation of \\what K_{n,k} at k >= R (widened thm:transfer)")
    print("=" * 74)
    tested = 0
    new_case = 0
    for label, g, al, be, R in SYMBOLS:
        c = d_coeffs(g, al, be, 22)
        d = d_of(c)
        print(f"\nD = {label}   (gamma>0, R={R})")
        for k in range(1, 5):
            for n in range(k + 2, k + 6):
                Dnk = hook_minor(d, n, k)
                Dkn = hook_minor(d, k, n)
                if not (Dnk > 0 and Dkn > 0):
                    continue                      # not a strict rank-k stratum
                K = K_block(d, n, k)
                neg = min_minor_sign(K)
                det = K.det()
                tri = tridiagonal_positive(K)
                osc = (neg == 0 and det != 0 and tri)
                flag = " [k>=R: NEW]" if k >= R else " [k<R]"
                par = "odd" if k % 2 else "even"
                print(f"  n={n} k={k} ({par}){flag}: neg_minors={neg} "
                      f"det!=0={det != 0} tridiag>0={tri} -> oscillatory={osc}")
                assert neg == 0, f"{label} n={n} k={k}: {neg} negative minors (not TN)"
                assert det != 0, f"{label} n={n} k={k}: singular block"
                assert tri, f"{label} n={n} k={k}: a nearest off-diagonal is not positive"
                tested += 1
                if k >= R:
                    new_case += 1
    print(f"\n{tested} strict-stratum gamma>0 blocks certified oscillatory, "
          f"{new_case} of them at k>=R (outside the rational k<R range).")
    assert new_case > 0, "no k>=R case exercised -- the widened branch is untested"
    print("ALL GAMMA>0 OSCILLATION CHECKS PASSED")
