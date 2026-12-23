r"""Paper section 10 (Rational hook compactification) -- sec:rational.

thm:terminal-rank case (3) with R even: the
nonstructural zero is a single point outside [0,1].

Balanced terminal rank a = b = R with R even: the nonstructural zero is a
single point outside [0,1].

Recomputes cD_{n,R}(p) = det[ c_{R+j-i}(p) ]_{i,j=0}^{n-1} directly from
eq:candD (c_0 = 1, c_m = p d_m) and compares against eq:balanced-terminal-full,

    cD_{n,R}(p) = K_{A,C} p^R ( p A_* + (-1)^R (1-p) B_* )^{n-R},
    A_* = prod_i alpha_i,  B_* = prod_j beta_j,
    K_{A,C} = prod_j beta_j^R A(-1/beta_j).

For R even the affine factor is p A_* + (1-p) B_*, whose zero is

    p = B_* / (B_* - A_*),

which is > 1 when B_* > A_*, < 0 when A_* > B_*, and absent when A_* = B_*
(the factor is then the constant B_* > 0).  Control: R odd gives
p_* = B_*/(A_*+B_*) in (0,1) (eq:balanced-collapse).
"""

import sympy as sp

p, t, z = sp.symbols('p t z')


def d_coeffs(alphas, betas, N):
    """d_0..d_N of D(z) = prod(1+alpha_i z)/prod(1-beta_j z)  (gamma = 0)."""
    num = sp.Integer(1)
    for a in alphas:
        num = sp.expand(num * (1 + a * z))
    ser = sp.Poly(num, z).all_coeffs()[::-1]
    ser = (ser + [sp.Integer(0)] * (N + 1 - len(ser)))[:N + 1]
    for b in betas:
        ser = [sp.expand(sum(ser[i] * b ** (m - i) for i in range(m + 1)))
               for m in range(N + 1)]
    assert ser[0] == 1
    return ser


def cD_direct(alphas, betas, n, k):
    """cD_{n,k}(p) straight from eq:candD."""
    dd = d_coeffs(alphas, betas, n + k + 2)

    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * dd[m]
    M = sp.Matrix(n, n, lambda i, j: c(k + j - i))
    return sp.expand(M.det())


def terminal_rhs(alphas, betas, n):
    """RHS of eq:balanced-terminal-full / eq:terminal-general."""
    a, b = len(alphas), len(betas)
    R = max(a, b)
    A = sp.prod([1 - ai * t for ai in alphas]) if alphas else sp.Integer(1)
    K = sp.Integer(1)
    for bj in betas:
        K *= bj ** R * A.subs(t, -1 / bj)
    K = sp.nsimplify(sp.expand(K))
    Astar = sp.prod(alphas) if alphas else sp.Integer(1)
    Bstar = sp.prod(betas) if betas else sp.Integer(1)
    aff = p * Astar + (-1) ** R * (1 - p) * Bstar
    return sp.expand(K * p ** R * sp.expand(aff ** (n - R))), K, Astar, Bstar, aff


CONFIGS = [
    ("R=2 even, B*>A*", [sp.Integer(1), sp.Integer(2)],
     [sp.Integer(3), sp.Integer(5)]),
    ("R=2 even, A*>B* (swap)", [sp.Integer(3), sp.Integer(5)],
     [sp.Integer(1), sp.Integer(2)]),
    ("R=4 even, A*>B*", [sp.Rational(1, 2), sp.Rational(1, 3),
                         sp.Rational(1, 5), sp.Rational(1, 6)],
     [sp.Rational(1, 7), sp.Rational(1, 11), sp.Rational(1, 13),
      sp.Rational(1, 17)]),
    ("R=2 even, A*=B*", [sp.Integer(1), sp.Integer(6)],
     [sp.Integer(2), sp.Integer(3)]),
    ("R=4 even, A*=B*", [sp.Integer(1), sp.Integer(2), sp.Integer(3),
                         sp.Integer(4)],
     [sp.Integer(2), sp.Integer(2), sp.Integer(2), sp.Integer(3)]),
    ("R=3 odd  (control)", [sp.Integer(1), sp.Integer(2), sp.Integer(3)],
     [sp.Integer(1), sp.Integer(1), sp.Integer(5)]),
    ("R=5 odd  (control)", [sp.Integer(1), sp.Integer(2), sp.Integer(3),
                            sp.Integer(1), sp.Integer(1)],
     [sp.Integer(1), sp.Integer(1), sp.Integer(5), sp.Integer(1),
      sp.Integer(2)]),
]

for name, alphas, betas in CONFIGS:
    a, b = len(alphas), len(betas)
    assert a == b, (name, a, b)
    R = a
    print("=" * 72)
    print(f"{name}:  alpha={alphas}  beta={betas}  R={R}")
    for n in range(R, R + 4):
        lhs = cD_direct(alphas, betas, n, R)
        rhs, K, Astar, Bstar, aff = terminal_rhs(alphas, betas, n)
        assert sp.simplify(sp.expand(lhs - rhs)) == 0, (name, n, sp.factor(lhs),
                                                        sp.factor(rhs))
        print(f"  n={n}: cD_{{{n},{R}}} = {sp.factor(lhs)}")
    rhs, K, Astar, Bstar, aff = terminal_rhs(alphas, betas, R + 2)
    print(f"  K_{{A,C}} = {K}   A_* = {Astar}   B_* = {Bstar}")
    print(f"  affine factor = {sp.expand(aff)}")

    if R % 2 == 0:
        if Astar == Bstar:
            assert sp.simplify(aff - Bstar) == 0, (name, aff)
            assert Bstar > 0
            print(f"  A_*=B_*: factor is the constant B_* = {Bstar} > 0; "
                  f"no nonstructural zero at all")
            # cD is K p^R B_*^{n-R}: exactly R roots, all at 0
            n = R + 3
            lhs = cD_direct(alphas, betas, n, R)
            roots = sp.roots(sp.Poly(lhs, p))
            assert set(roots) == {sp.Integer(0)}, roots
            assert roots[sp.Integer(0)] == R, roots
            print(f"  n={n}: roots of cD = {roots}  (only the structural p^R)")
        else:
            root = sp.nsimplify(sp.Rational(Bstar, Bstar - Astar))
            zs = sp.solve(sp.Eq(aff, 0), p)
            assert zs == [root], (zs, root)
            print(f"  predicted zero  B_*/(B_*-A_*) = {root} = {float(root):.6f}")
            assert not (0 <= root <= 1), root
            if Bstar > Astar:
                assert root > 1, root
                print(f"  B_*>A_*  =>  root > 1: {root > 1}")
            else:
                assert root < 0, root
                print(f"  A_*>B_*  =>  root < 0: {root < 0}")
            # direct root extraction from cD at a couple of degrees
            for n in (R + 2, R + 3):
                lhs = cD_direct(alphas, betas, n, R)
                roots = sp.roots(sp.Poly(lhs, p))
                assert set(roots) == {sp.Integer(0), root}, (n, roots)
                assert roots[sp.Integer(0)] == R and roots[root] == n - R, roots
                print(f"  n={n}: roots of cD = {{0: {roots[sp.Integer(0)]}, "
                      f"{root}: {roots[root]}}}")
        # positivity of the affine factor on [0,1]
        for q in [sp.Rational(i, 20) for i in range(21)]:
            assert aff.subs(p, q) > 0, (name, q)
        print("  affine factor > 0 at all 21 sample points of [0,1]: OK")
    else:
        pstar = sp.nsimplify(sp.Rational(Bstar, Astar + Bstar))
        zs = sp.solve(sp.Eq(aff, 0), p)
        assert zs == [pstar], (zs, pstar)
        assert 0 < pstar < 1, pstar
        print(f"  R odd control: p_* = B_*/(A_*+B_*) = {pstar} in (0,1): "
              f"{0 < pstar < 1}")

print()
print("=" * 72)
print("summary of even-R roots B_*/(B_*-A_*)")
for name, alphas, betas in CONFIGS:
    R = len(alphas)
    if R % 2:
        continue
    Astar, Bstar = sp.prod(alphas), sp.prod(betas)
    if Astar == Bstar:
        print(f"  {name}: A_*=B_*={Astar}, factor constant, no zero")
    else:
        rt = sp.Rational(Bstar, Bstar - Astar)
        print(f"  {name}: A_*={Astar} B_*={Bstar} root={rt} "
              f"({float(rt):.6f}) in [0,1]? {0 <= rt <= 1}")

print()
print("ALL CHECKS PASSED")
