r"""Paper section 6 (Oscillatory exterior transfer matrices) -- sec:transfer.

thm:transfer invokes the Gantmacher-Krein criterion for a matrix to be
oscillatory (Ch. II, Sect. 7, Thm. 10, book p. 100), which has TWO conditions:

    1) A nonsingular,   2) a_{i,i+1} > 0 and a_{i+1,i} > 0.

The paper's proof supplies total nonnegativity and asserts the positive first
sub- and super-diagonals, but not nonsingularity.  This script checks both, and
finds that condition 2 FAILS at the terminal rational rank.

Findings.

(A) Nonsingularity, sharply.  By Jacobi's complementary-minor identity
    |det K_{n,k}| = Delta_{k,n} / Delta_{n,k}, so K_{n,k} is nonsingular
    exactly when Delta_{k,n} > 0 -- the second hypothesis of
    prop:degree-parity-new, the pair decided by cor:joint-minors.

(B) Condition 2 fails at k = R.  For a rational symbol with a = b = R, at the
    terminal rank k = R the first super-diagonal of K_{n,R} vanishes
    IDENTICALLY: K_{n,R} is lower triangular with constant diagonal.  Both
    Delta_{n,R} and Delta_{R,n} are still strictly positive there (k = R <= a
    and k = R <= b), so the stated hypothesis "on a strict rank-k stratum" does
    NOT exclude this case, and the oscillatory conclusion is false in it.  This
    is consistent with eq:balanced-terminal-full, which collapses the terminal
    spectrum to a single point -- an oscillatory matrix has simple eigenvalues,
    a lower-triangular matrix with constant diagonal does not.

(C) The determinant identity eq:operator-det is unaffected: it is an algebraic
    identity and holds at k = R as well.  Only the oscillatory clause needs the
    nonterminal hypothesis k < R, which is automatic for nonrational D.
"""
import sympy as sp

z, p = sp.symbols('z p')


def dco(al, be, N):
    D = sp.prod([(1 + a * z) for a in al]) / sp.prod([(1 - b * z) for b in be])
    P = sp.Poly(sp.expand(sp.series(D, z, 0, N + 2).removeO()), z)
    return [sp.nsimplify(P.coeff_monomial(z ** i)) for i in range(N + 2)]


def data(al, be, n, k):
    d = dco(al, be, n + k + 2)
    dd = lambda m: sp.Integer(0) if m < 0 else d[m]
    T = sp.Matrix(n, n, lambda i, j: dd(k + j - i))
    E = sp.diag(*[(-1) ** i for i in range(n)])
    return T, E, dd


def cD(dd, n, k):
    """cD_{n,k}(p) = det[c_{k+j-i}], c_0 = 1, c_m = p d_m."""
    c = lambda m: (sp.Integer(0) if m < 0
                   else (sp.Integer(1) if m == 0 else p * dd(m)))
    return sp.expand(sp.Matrix(n, n, lambda i, j: c(k + j - i)).det())


def Kblock(al, be, n, k):
    T, E, dd = data(al, be, n, k)
    m = n - k
    V = E * T.inv() * E
    K = sp.Matrix(m, m, lambda i, j: V[i, k + j])
    Dn = sp.nsimplify(T.det())
    Dkn = sp.nsimplify(sp.Matrix(k, k, lambda i, j: dd(n + j - i)).det())
    return T, K, Dn, Dkn, dd, m


# Strictness of BOTH blocks needs, by thm:hook, (k <= a or n <= b) for
# Delta_{n,k} and (n <= a or k <= b) for Delta_{k,n}; for large n that is
# k <= min(a,b).  Nonterminal additionally needs k < R = max(a,b).
STRICT = [([1, 2], [3], 5, 1), ([1, 2], [3], 6, 1),
          ([1, 2, 3], [5, 7, 11], 6, 1),
          ([1, 2, 3, 4], [5, 7, 11, 13], 8, 3),
          ([1, 2, 3, 4], [5, 7, 11, 13], 9, 3)]
TERMINAL = [([1, 2, 3], [5, 7, 11], 6, 3), ([1, 2, 3], [5, 7, 11], 7, 3),
            ([1, 2], [3, 5], 5, 2)]

print("(A) nonterminal k < R: nonsingular, and condition 2 holds")
for al, be, n, k in STRICT:
    a, b, R = len(al), len(be), max(len(al), len(be))
    assert k < R, "case list should be nonterminal"
    T, K, Dn, Dkn, dd, m = Kblock(al, be, n, k)
    assert Dn > 0 and Dkn > 0, f"not a strict stratum at n={n}, k={k}"
    # K has rational entries, so K.det() is already a rational number: sp.simplify
    # here costs minutes and decides nothing.
    dK = sp.nsimplify(K.det())
    assert dK != 0, "K singular"
    assert sp.nsimplify(sp.Abs(dK) * Dn - Dkn) == 0, \
        f"|det K|*Delta_(n,k) != Delta_(k,n) at n={n}, k={k}"
    sup = all(K[i, i + 1] > 0 for i in range(m - 1))
    sub = all(K[i + 1, i] > 0 for i in range(m - 1))
    assert sup and sub, f"condition 2 fails at n={n}, k={k} with k<R"
    print(f"   a={a} b={b} R={R} k={k} n={n}: |det K|*Delta_(n,k) = "
          f"Delta_(k,n) = {Dkn}, super>0 {sup}, sub>0 {sub}")

print()
print("(B) terminal k = R = a = b: condition 2 FAILS, blocks still strict")
for al, be, n, k in TERMINAL:
    a, b, R = len(al), len(be), max(len(al), len(be))
    assert k == R and a == b, "case list should be balanced terminal"
    T, K, Dn, Dkn, dd, m = Kblock(al, be, n, k)
    diag = [sp.nsimplify(K[i, i]) for i in range(m)]
    assert Dn > 0 and Dkn > 0, "both blocks should still be strict here"
    # thm:transfer claims \what K_{n,R} is LOWER TRIANGULAR at a balanced
    # terminal rank, which is strictly more than the first super-diagonal
    # vanishing: assert every entry above the diagonal.
    upper = [sp.nsimplify(K[u, v]) for u in range(m) for v in range(u + 1, m)]
    assert upper, "matrix too small to have a strictly upper part"
    assert all(e == 0 for e in upper), (
        r"thm:transfer: \what K_{n,R} must be lower triangular at a balanced "
        "terminal rank; found a nonzero entry above the diagonal")
    assert len(set(diag)) == 1, "expected a constant diagonal"
    print(f"   a={a} b={b} R={R} k={k} n={n}: Delta_(n,k)={Dn}>0, "
          f"Delta_(k,n)={Dkn}>0, all {len(upper)} entries above the diagonal "
          f"zero (lower triangular), diagonal constant {diag[0]}  "
          f"->  NOT oscillatory")

print()
print("(C) eq:operator-det holds in both regimes")
for al, be, n, k in STRICT[:3] + TERMINAL[:2]:
    T, K, Dn, Dkn, dd, m = Kblock(al, be, n, k)
    # Both sides are POLYNOMIALS in p (c_0 = 1, c_m = p d_m, and K is rational), so
    # expansion decides the identity exactly; sp.simplify on a 3x3 determinant of
    # rational functions in p is what made this script take over half an hour.
    lhs = sp.expand(sp.cancel(cD(dd, n, k) / p ** k))
    rhs = sp.expand(Dn * (p * sp.eye(m) + (-1) ** k * (1 - p) * K).det())
    ok = sp.expand(lhs - rhs) == 0
    print(f"   a={len(al)} b={len(be)} k={k} n={n}: "
          f"eq:operator-det {'OK' if ok else 'FAILS'}")
    assert ok, f"eq:operator-det fails at n={n}, k={k}"

print()
print("VERDICT")
print("  Nonsingularity: |det K_{n,k}| = Delta_{k,n}/Delta_{n,k}, so Thm. 10")
print("  condition 1 holds exactly when Delta_{k,n} > 0 (cor:joint-minors).")
print("  Condition 2 FAILS at the balanced terminal rank k = R = a = b, where")
print("  K_{n,R} is lower triangular with constant diagonal even though both")
print("  blocks are strict.  The oscillatory clause of thm:transfer therefore")
print("  needs k < R -- automatic for nonrational D.  eq:operator-det is an")
print("  algebraic identity and is unaffected.")
