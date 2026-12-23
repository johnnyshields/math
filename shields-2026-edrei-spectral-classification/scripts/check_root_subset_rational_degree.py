r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

Does eq:root-subset fail at a rational
degree-drop parameter?

prop:root-subset asserts, for A, C polynomials and the zeros zeta_1..zeta_N of
H_p simple,

    D_{n,k}(p) = sum_{|S|=k} A_S(p) R_S(p)^{-n},
    R_S = prod_{nu in S} zeta_nu,
    A_S = (-1)^{k(k+1)/2} Delta(zeta_S)^2 prod_{nu in S} zeta_nu^{-k}/(p f'(zeta_nu)).

The candidate counterexample: A = 1 - alpha t, C = 1 + beta t.  Then
H_p = C(1 - p + p f) = (1-p)C + pA = 1 + t[(1-p)beta - p alpha], which is
identically 1 at p_* = beta/(alpha+beta).  There H_p has NO finite zeros, so the
subset sum is empty (= 0), while D_{n,k}(p_*) need not vanish.

Computed here from the pencil matrix directly (eq:pencil-matrix / eq:candD):
    c_0 = 1, c_m = p d_m  (m >= 1),  d_m = [z^m] D(z),  D(z) = f(-z) = A(-z)/C(-z)
    D_{n,k}(p) = det[c_{k+j-i}]_{i,j=0}^{n-1},   c_m = 0 for m < 0.
Exact rationals throughout.
"""

import sympy as sp

t, z, p = sp.symbols("t z p")


def pencil_coeffs(A, C, nmax):
    """d_m = [z^m] D(z) with D(z) = f(-z), f = A/C.  Returns [d_0..d_nmax]."""
    f = sp.simplify(A / C)
    D = sp.simplify(f.subs(t, -z))
    ser = sp.series(D, z, 0, nmax + 1).removeO()
    ser = sp.expand(ser)
    return [sp.nsimplify(sp.simplify(ser.coeff(z, m))) for m in range(nmax + 1)]


def cD(n, k, dcoef):
    """D_{n,k}(p) = det[c_{k+j-i}] with c_0 = 1, c_m = p d_m, c_{<0} = 0."""
    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * dcoef[m]

    M = sp.Matrix(n, n, lambda i, j: c(k + j - i))
    return sp.expand(sp.simplify(M.det()))


def root_subset_sum(A, C, k, n, pval):
    """RHS of eq:root-subset evaluated at p = pval.  Empty sum -> 0."""
    f = sp.simplify(A / C)
    Hp = sp.expand(sp.simplify(C * (1 - p + p * f)).subs(p, pval))
    Hp = sp.simplify(Hp)
    poly = sp.Poly(sp.expand(Hp), t) if Hp.free_symbols else None
    if poly is None or poly.degree() == 0:
        roots = []
    else:
        roots = sp.roots(poly, t)
        roots = [r for r, mult in roots.items() for _ in range(mult)]
    N = len(roots)
    fp = sp.diff(f, t)
    total = sp.Integer(0)
    sign = (-1) ** (k * (k + 1) // 2)
    from itertools import combinations
    for S in combinations(range(N), k):
        zs = [roots[i] for i in S]
        vandermonde = sp.Integer(1)
        for a in range(k):
            for b in range(a + 1, k):
                vandermonde *= (zs[b] - zs[a])
        amp = sign * vandermonde**2
        for zeta in zs:
            amp *= zeta ** (-k) / (pval * fp.subs(t, zeta))
        RS = sp.prod(zs)
        total += sp.simplify(amp) * RS ** (-n)
    return sp.simplify(sp.expand(total)), N


def main():
    alpha, beta = sp.Rational(2), sp.Rational(3)
    A = 1 - alpha * t
    C = 1 + beta * t
    pstar = beta / (alpha + beta)

    dcoef = pencil_coeffs(A, C, 8)
    print(f"alpha = {alpha}, beta = {beta},  p_* = {pstar}")
    print(f"d_0..d_4 = {dcoef[:5]}")
    assert dcoef[0] == 1
    # d_1 = alpha + beta
    assert sp.simplify(dcoef[1] - (alpha + beta)) == 0, dcoef[1]
    print(f"d_1 = alpha + beta = {dcoef[1]}  OK")

    # H_{p_*} is identically 1
    f = sp.simplify(A / C)
    Hstar = sp.simplify(sp.expand(sp.simplify(C * (1 - p + p * f)).subs(p, pstar)))
    print(f"H_(p_*)(t) = {Hstar}")
    assert sp.simplify(Hstar - 1) == 0, Hstar
    print("H_(p_*) == 1 identically: NO finite zeros  OK")

    print()
    failures = []
    for (n, k) in [(1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (3, 3), (4, 1), (4, 3)]:
        lhs_poly = cD(n, k, dcoef)
        lhs = sp.simplify(lhs_poly.subs(p, pstar))
        rhs, N = root_subset_sum(A, C, k, n, pstar)
        agree = sp.simplify(lhs - rhs) == 0
        print(f"n={n} k={k}:  D_(n,k)(p_*) = {lhs}   subset sum (N={N} roots) = {rhs}"
              f"   {'agree' if agree else 'DISAGREE'}")
        if not agree:
            failures.append((n, k, lhs, rhs))

    print()
    # The headline cell.
    lhs11 = sp.simplify(cD(1, 1, dcoef).subs(p, pstar))
    assert sp.simplify(lhs11 - beta) == 0, lhs11
    print(f"headline cell:  D_(1,1)(p_*) = {lhs11} = beta  OK  (subset sum is empty = 0)")
    assert failures, "expected eq:root-subset to fail at the degree-drop parameter"
    print(f"eq:root-subset FAILS at p_* in {len(failures)} of the tested (n,k) cells.")

    # Control: away from the degree drop the formula must hold.
    print()
    pgen = sp.Rational(1, 2)
    assert sp.simplify(pgen - pstar) != 0
    ok = 0
    for (n, k) in [(1, 1), (2, 1), (3, 1)]:
        lhs = sp.simplify(cD(n, k, dcoef).subs(p, pgen))
        rhs, N = root_subset_sum(A, C, k, n, pgen)
        agree = sp.simplify(lhs - rhs) == 0
        print(f"control p={pgen}, n={n} k={k}:  lhs = {lhs}  rhs = {rhs} (N={N})"
              f"   {'agree' if agree else 'DISAGREE'}")
        assert agree, (n, k, lhs, rhs)
        ok += 1
    print(f"control: eq:root-subset holds in all {ok} off-degree-drop cells  OK")

    # Second degree-drop family: a = b = 2, so H_p drops from degree 2 to 1
    # rather than to 0.  Does the formula fail there too?
    print()
    a1, a2, b1, b2 = sp.Rational(1), sp.Rational(2), sp.Rational(3), sp.Rational(5)
    A2 = (1 - a1 * t) * (1 - a2 * t)
    C2 = (1 + b1 * t) * (1 + b2 * t)
    f2 = sp.simplify(A2 / C2)
    H2 = sp.expand(sp.simplify(C2 * (1 - p + p * f2)))
    lead = sp.simplify(sp.Poly(H2, t).coeff_monomial(t**2))
    print(f"a=b=2:  [t^2] H_p = {lead}")
    sols = sp.solve(sp.Eq(lead, 0), p)
    print(f"  degree drops at p = {sols}")
    if sols:
        pd = sp.nsimplify(sols[0])
        d2 = pencil_coeffs(A2, C2, 8)
        for (n, k) in [(1, 1), (2, 1), (3, 1)]:
            lhs = sp.simplify(cD(n, k, d2).subs(p, pd))
            rhs, N = root_subset_sum(A2, C2, k, n, pd)
            agree = sp.simplify(sp.nsimplify(lhs - rhs)) == 0
            print(f"  n={n} k={k}:  lhs = {sp.nsimplify(lhs)}  rhs = {sp.nsimplify(rhs)}"
                  f"  (N={N})   {'agree' if agree else 'DISAGREE'}")

    print()
    print("VERDICT: eq:root-subset as stated is false at a parameter where H_p")
    print("drops degree; the hypothesis 'the zeros of H_p are simple' does not")
    print("exclude it (a constant H_p has no zeros, all vacuously simple).")


if __name__ == "__main__":
    main()


def scope_scan():
    """Pin down WHICH (n,k) fail at a degree-drop parameter.  The repair
    is 'restrict to the range of n for which the residue at infinity vanishes';
    that range has to be identified before it can be stated."""
    print()
    print("=== scope scan: which (n,k) fail at the degree-drop parameter ===")
    families = [
        ("a=1,b=1 (H drops 1->0)", 1 - 2 * t, 1 + 3 * t, sp.Rational(3, 5)),
        ("a=2,b=2 (H drops 2->1)",
         (1 - t) * (1 - 2 * t), (1 + 3 * t) * (1 + 5 * t), sp.Rational(15, 13)),
        ("a=1,b=2 (H drops 2->1)",
         1 - 2 * t, (1 + 3 * t) * (1 + 5 * t), None),
    ]
    for name, A, C, pd in families:
        f = sp.simplify(A / C)
        H = sp.expand(sp.simplify(C * (1 - p + p * f)))
        deg = sp.Poly(H, t).degree()
        if pd is None:
            lead = sp.simplify(sp.Poly(H, t).coeff_monomial(t**deg))
            sols = sp.solve(sp.Eq(lead, 0), p)
            if not sols:
                print(f"{name}: leading coeff {lead} never vanishes; skip")
                continue
            pd = sp.nsimplify(sols[0])
        print(f"\n{name}:  generic deg H_p = {deg}, drop at p = {pd}")
        dc = pencil_coeffs(A, C, 10)
        bad, good = [], []
        for n in range(1, 6):
            for k in range(1, n + 1):
                lhs = sp.nsimplify(sp.simplify(cD(n, k, dc).subs(p, pd)))
                rhs, N = root_subset_sum(A, C, k, n, pd)
                rhs = sp.nsimplify(sp.simplify(rhs))
                if sp.simplify(lhs - rhs) == 0:
                    good.append((n, k))
                else:
                    bad.append((n, k, lhs, rhs, N))
        print(f"  N (finite roots at the drop) = {bad[0][4] if bad else 'n/a'}")
        print(f"  AGREE : {good}")
        print(f"  FAIL  : {[(n, k) for n, k, *_ in bad]}")
        for n, k, lhs, rhs, N in bad:
            print(f"      n={n} k={k}: lhs={lhs}  rhs={rhs}   (n-k={n-k}, N={N},"
                  f" k-N={k-N})")


if __name__ == "__main__":
    scope_scan()
