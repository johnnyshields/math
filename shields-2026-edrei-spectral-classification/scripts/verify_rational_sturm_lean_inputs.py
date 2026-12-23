r"""Paper section 10 (Rational hook compactification) -- sec:rational.

The hypotheses a Lean formalization of thm:rational-sturm has to carry, checked
exactly.  verify_variable_degree_interlacing.py already establishes the root
counts, the alternation and the even-rank positivity; verify_equal_degree_direction.py
establishes that the absorbed zero goes to 0 when a > b and to 1 when b > a.
What is checked here instead is the SIGN NORMALIZATION that turns the residual
family into an abstract Sturm family, plus the arithmetic of the increment.

An abstract variable-degree Sturm family on (u,v) is a family Q_n with
deg Q_n = m_n, m_{n+1} - m_n in {0,1},

    (A)  Q_{n+1}(x) Q_{n-1}(x) < 0  at every interior zero x of Q_n,
    (B)  (-1)^{m_n} Q_n(u) > 0,
    (C)  Q_n(v) > 0,

and under (A)-(B)-(C) the equal-degree step always absorbs the zero at the LEFT
endpoint u.  So only one abstract theorem is needed, applied twice:

    a > b :  Q_n(p) = Dhat_{n,k}(p)                 on (u,v) = (0,1)
    b > a :  Q_n(p) = (-1)^{n-k} Dhat_{n,k}(1-p)    on (u,v) = (0,1)

the second being eq:D-duality, p -> 1-p.  Both are checked below to satisfy
(A), (B), (C).  Equivalently, on the residual polynomial itself:

    sgn Dhat_{n,k}(1) = (-1)^{delta_1(n,k)},
    sgn Dhat_{n,k}(0) = (-1)^{delta_1(n,k) + m_{n,k}},
    lead coeff of cD_{n,k} > 0.

The dual normalization's sign exponent is delta_1 + m, and that equals n-k
exactly on the strata where delta_0 vanishes -- which includes b >= a, the only
place the dual family is used.  There the Toda twist exponent of the dual
family is (n+1-k) + (n-1-k) = 2(n-k), even, so (A) survives the reflection.
Where delta_0 is nonzero it need not, and the direct family is used instead.

Because (B)-(C) put the absorbed zero at u in both applications, the paper's
two displays come out of one theorem: eq:equal-degree-alternation from the
direct family (smallest zero absorbed at p = 0) and
eq:equal-degree-alternation-dual from the dual one (largest zero absorbed at
p = 1).  Part 3 checks that side directly on the roots.

Also checked, since they are the base case and the increment of the Lean
induction:

    delta_0(k,k) = delta_1(k,k) = 0        (so m_{k,k} = 0),
    delta_0(n+1,k) - delta_0(n,k) in {0,1} for k < R,   ditto delta_1,
    at most one of delta_0, delta_1 is ever nonzero,
    a = b forces both to vanish, hence increment 1 always.

Exact rational arithmetic throughout.

The symbolic sweeps are trimmed to what `run_all.sh` can carry: each `cD` is an exact
staircase determinant and each root count an exact isolation, so the cost grows fast in
`n`.  The ranges retained still exercise both increment-1 and increment-0 steps on every
stratum, which is what the abstract theorem's hypotheses turn on.
"""
import sympy as sp

p, z = sp.symbols('p z')


def dcoeffs(alphas, betas, N):
    """Taylor coefficients d_j of the totally positive symbol prod(1+a z)/prod(1-b z)."""
    D = sp.prod([(1 + a * z) for a in alphas]) / sp.prod([(1 - b * z) for b in betas])
    P = sp.Poly(sp.expand(sp.series(D, z, 0, N + 1).removeO()), z)
    return [sp.nsimplify(P.coeff_monomial(z ** i)) for i in range(N + 1)]


def cD(alphas, betas, n, k):
    """cD_{n,k}(p), the n x n staircase minor of the pencil, eq:candD."""
    if n == 0 or k == 0:
        return sp.Integer(1)
    d = dcoeffs(alphas, betas, n + k + 3)

    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d[m]
    return sp.expand(sp.Matrix(n, n, lambda i, j: c(k + j - i)).det())


def delta0(n, k, a, b):
    """eq:delta0.  Ceilings over Z, arguments allowed negative."""
    if not (a > b and k > b):
        return 0
    r, s = a - b, k - b
    return int(sum(sp.ceiling(sp.Rational(n - a - j + 1, r)) for j in range(1, s + 1)))


def delta1(n, k, a, b):
    """eq:delta1."""
    if not (b > a and k > a):
        return 0
    r, s = b - a, k - a
    return int(sum(sp.ceiling(sp.Rational(n - b - j + 1, r)) for j in range(1, s + 1)))


def residual(alphas, betas, n, k):
    """Dhat_{n,k}: cD_{n,k} with p^{k+delta_0} (1-p)^{delta_1} divided out."""
    a, b = len(alphas), len(betas)
    d0, d1 = delta0(n, k, a, b), delta1(n, k, a, b)
    poly = sp.Poly(cD(alphas, betas, n, k), p)
    q = sp.simplify(poly.as_expr() / (p ** (k + d0) * (1 - p) ** d1))
    q = sp.Poly(sp.expand(sp.simplify(q)), p)
    assert q.eval(0) != 0, f"residual vanishes at 0: n={n} k={k}"
    assert q.eval(1) != 0, f"residual vanishes at 1: n={n} k={k}"
    return q


# ----------------------------------------------------------------------------
# 1.  Arithmetic: base case, increment, exclusivity.
# ----------------------------------------------------------------------------

print("=" * 74)
print("1.  delta_0, delta_1 arithmetic  (k < R, staircase domain n >= k)")

arith_cases = 0
for a in range(0, 7):
    for b in range(0, 7):
        R = max(a, b)
        for k in range(1, R):                       # k < R
            # base case m_{k,k} = 0
            assert delta0(k, k, a, b) == 0, f"delta_0({k},{k}) != 0 at a={a} b={b}"
            assert delta1(k, k, a, b) == 0, f"delta_1({k},{k}) != 0 at a={a} b={b}"
            # exclusivity, and the a = b collapse
            for n in range(k, k + 24):
                d0, d1 = delta0(n, k, a, b), delta1(n, k, a, b)
                assert d0 == 0 or d1 == 0, f"both excesses nonzero: a={a} b={b} k={k} n={n}"
                assert d0 >= 0 and d1 >= 0, f"negative excess: a={a} b={b} k={k} n={n}"
                if a == b:
                    assert d0 == 0 and d1 == 0, f"a=b but excess nonzero at n={n}"
                s0 = delta0(n + 1, k, a, b) - d0
                s1 = delta1(n + 1, k, a, b) - d1
                assert s0 in (0, 1), f"delta_0 step {s0} at a={a} b={b} k={k} n={n}"
                assert s1 in (0, 1), f"delta_1 step {s1} at a={a} b={b} k={k} n={n}"
                m_n = n - k - d0 - d1
                m_n1 = (n + 1) - k - delta0(n + 1, k, a, b) - delta1(n + 1, k, a, b)
                assert m_n >= 0, f"negative residual degree at a={a} b={b} k={k} n={n}"
                assert m_n1 - m_n in (0, 1), \
                    f"m step {m_n1 - m_n} at a={a} b={b} k={k} n={n}"
                if a == b:
                    assert m_n1 - m_n == 1, f"a=b but increment 0 at n={n}"
                arith_cases += 1
print(f"    {arith_cases} (a,b,k,n) quadruples: base m_kk = 0, increments in {{0,1}},")
print("    exclusivity, nonnegativity, and the a = b collapse all hold.")

# k >= a with a > b is where s = k-b >= r = a-b and the increment CAN exceed 1;
# this is exactly why thm:rational-sturm restricts to k < R.
bad = []
for a in range(2, 7):
    for b in range(0, a):
        for k in range(a, a + 4):
            for n in range(k, k + 16):
                s0 = delta0(n + 1, k, a, b) - delta0(n, k, a, b)
                if s0 > 1:
                    bad.append((a, b, k, n, s0))
assert bad, "expected the k >= a increment to exceed 1 somewhere"
print(f"    k >= R is genuinely excluded: {len(bad)} steps with delta_0 increment > 1,")
print(f"    first at (a,b,k,n) = {bad[0][:4]} with increment {bad[0][4]}.")


# ----------------------------------------------------------------------------
# 2.  Sign normalization of the residual polynomial.
# ----------------------------------------------------------------------------

def check_signs(alphas, betas, k, nlo, nhi, label):
    a, b = len(alphas), len(betas)
    print("=" * 74)
    print(f"2.  {label}: a={a} b={b} R={max(a,b)} k={k}")
    print("      n   m   d0  d1 | sgn Dh(0) sgn Dh(1) lead cD | (B) (C) (B') (C')")
    for n in range(nlo, nhi + 1):
        d0, d1 = delta0(n, k, a, b), delta1(n, k, a, b)
        m = n - k - d0 - d1
        q = residual(alphas, betas, n, k)
        assert q.degree() == m, f"deg Dhat = {q.degree()} != m = {m} at n={n}"
        s0 = sp.sign(q.eval(0))
        s1 = sp.sign(q.eval(1))
        lead = sp.Poly(cD(alphas, betas, n, k), p).LC()

        # the three sign identities, valid on every stratum
        assert s1 == (-1) ** d1, f"sgn Dhat(1) != (-1)^d1 at n={n}"
        assert s0 == (-1) ** (d1 + m), f"sgn Dhat(0) != (-1)^(d1+m) at n={n}"
        assert lead > 0, f"lead coeff of cD_{{{n},{k}}} not positive"
        # the dual sign exponent is d1 + m, which is n-k exactly when d0 vanishes
        assert (d1 + m == n - k) == (d0 == 0), f"d1+m vs n-k mismatch at n={n}"

        # (B),(C) for the direct family Q_n = Dhat_n   (the a > b normalization)
        B = ((-1) ** m * q.eval(0)) > 0
        C = q.eval(1) > 0
        # (B'),(C') for the dual family W_n(p) = (-1)^{d1+m} Dhat_n(1-p)
        e = d1 + m
        Bp = ((-1) ** m * (-1) ** e * q.eval(1)) > 0
        Cp = ((-1) ** e * q.eval(0)) > 0
        print(f"    {n:4d}{m:4d}{d0:4d}{d1:4d} |{str(s0):>9s}{str(s1):>10s}"
              f"{'   +   ':>9s} | {str(B):>3s} {str(C):>3s} {str(Bp):>4s} {str(Cp):>4s}")
        # the dual endpoint conditions are unconditional: the twist exponent e
        # cancels delta_1 in both signs.  The direct ones need delta_1 even,
        # which holds identically when a >= b.
        assert Bp and Cp, f"dual normalization fails (B')/(C') at n={n}"
        assert (B and C) == (d1 % 2 == 0), f"(B)/(C) not governed by delta_1 at n={n}"
        if a >= b:
            assert B and C, f"direct normalization fails (B)/(C) at n={n}, a>=b"
    if a >= b:
        print("    -> delta_1 = 0 throughout: Dhat_n itself satisfies (B),(C).")
    else:
        print("    -> (B),(C) hold for Dhat_n exactly where delta_1 is even;")
        print("       the dual normalization satisfies them at every n.")


def check_toda(alphas, betas, k, nlo, nhi, label):
    """(A): at an interior zero of Dhat_n the neighbors take opposite signs."""
    a, b = len(alphas), len(betas)
    print(f"    Toda sign relation (A) for {label}:")
    tested = 0
    for n in range(nlo, nhi + 1):
        q = residual(alphas, betas, n, k)
        qm = residual(alphas, betas, n - 1, k)
        qp = residual(alphas, betas, n + 1, k)
        for r in sp.real_roots(q):
            if not (sp.And(r > 0, r < 1) == sp.true):
                continue
            vm = sp.simplify(qm.as_expr().subs(p, r))
            vp = sp.simplify(qp.as_expr().subs(p, r))
            prod = sp.simplify(vp * vm)
            assert prod < 0, f"Dhat_{{{n+1}}}·Dhat_{{{n-1}}} = {prod} >= 0 at root {r}"
            tested += 1
        # the dual family carries the sign twist (-1)^{delta_1 + m}; (A) survives
        # the reflection only when the two neighboring exponents share parity
        e_p = delta1(n + 1, k, a, b) + (n + 1 - k - delta0(n + 1, k, a, b)
                                        - delta1(n + 1, k, a, b))
        e_m = delta1(n - 1, k, a, b) + (n - 1 - k - delta0(n - 1, k, a, b)
                                        - delta1(n - 1, k, a, b))
        if b >= a:
            assert (e_p + e_m) % 2 == 0, f"dual twist not sign-neutral at n={n}"
    assert tested > 0, f"no interior zero tested for {label}"
    print(f"      {tested} interior zeros, all with Dhat_{{n+1}}·Dhat_{{n-1}} < 0.")
    if b >= a:
        print("      dual twist exponents are parity-matched at every n, so (A)")
        print("      survives the reflection p -> 1-p.")


# ----------------------------------------------------------------------------
# 3.  Which endpoint the equal-degree step absorbs at.
# ----------------------------------------------------------------------------

def interior_roots(q):
    out = [r for r in sp.real_roots(q) if sp.And(r > 0, r < 1) == sp.true]
    return sorted(out)


def check_absorption(alphas, betas, k, nlo, nhi, label):
    """Equal-degree steps: absorbed at p=0 when a > b, at p=1 when b > a.

    With x_0 < ... < x_{m-1} the zeros of Dhat_{n,k} and z the zeros of
    Dhat_{n+1,k} at the same count m, exactly one of

        LEFT   x_j < z_j < x_{j+1}   (x_m := 1)   -- nothing below x_0
        RIGHT  x_{j-1} < z_j < x_j   (x_{-1} := 0) -- nothing above x_{m-1}

    can hold, and which one it is fixes the direction of
    eq:equal-degree-alternation vs eq:equal-degree-alternation-dual.
    """
    a, b = len(alphas), len(betas)
    print(f"    equal-degree absorption for {label}:")
    seen = {"LEFT": 0, "RIGHT": 0, "increment": 0}
    for n in range(nlo, nhi + 1):
        d0, d1 = delta0(n, k, a, b), delta1(n, k, a, b)
        m = n - k - d0 - d1
        m1 = (n + 1) - k - delta0(n + 1, k, a, b) - delta1(n + 1, k, a, b)
        x = interior_roots(residual(alphas, betas, n, k))
        zz = interior_roots(residual(alphas, betas, n + 1, k))
        assert len(x) == m, f"root count {len(x)} != m = {m} at n={n}"
        assert len(zz) == m1, f"root count {len(zz)} != m = {m1} at n={n+1}"
        if m1 == m + 1:
            for j in range(m):
                assert zz[j] < x[j] < zz[j + 1], f"interlacing fails at n={n} j={j}"
            seen["increment"] += 1
            continue
        left = all(x[j] < zz[j] for j in range(m)) and \
            all(zz[j] < x[j + 1] for j in range(m - 1))
        right = all(zz[j] < x[j] for j in range(m)) and \
            all(x[j - 1] < zz[j] for j in range(1, m))
        assert left != right or m == 0, f"absorption side ambiguous at n={n}"
        side = "LEFT" if left else "RIGHT"
        expect = "LEFT" if a > b else "RIGHT"
        assert side == expect, \
            f"absorbed at {side}, expected {expect} (a={a} b={b}) at n={n}"
        seen[side] += 1
    print(f"      {seen['increment']} increment-1 steps (ordinary interlacing), "
          f"{seen['LEFT']} absorbed at p=0, {seen['RIGHT']} at p=1.")
    if a != b:
        assert seen["LEFT"] + seen["RIGHT"] > 0, f"no equal-degree step for {label}"
    else:
        assert seen["LEFT"] + seen["RIGHT"] == 0, "a = b produced an equal-degree step"


NUM = [sp.Integer(4), sp.Integer(3), sp.Integer(2), sp.Integer(1)]
DEN = [sp.Integer(1)]
check_signs(NUM, DEN, 3, 4, 7, "numerator-dominant  (a > b)")
check_toda(NUM, DEN, 3, 5, 7, "numerator-dominant")
check_absorption(NUM, DEN, 3, 4, 7, "numerator-dominant")

check_signs(DEN, NUM, 3, 4, 7, "denominator-dominant  (b > a)")
check_toda(DEN, NUM, 3, 5, 7, "denominator-dominant")
check_absorption(DEN, NUM, 3, 4, 7, "denominator-dominant")

BAL = [sp.Integer(3), sp.Integer(2), sp.Integer(1)]
BAL2 = [sp.Rational(5, 2), sp.Rational(3, 2), sp.Rational(1, 2)]
check_signs(BAL, BAL2, 1, 2, 6, "balanced  (a = b)")
check_toda(BAL, BAL2, 1, 3, 6, "balanced")
check_absorption(BAL, BAL2, 1, 2, 6, "balanced")

print("=" * 74)
print("VERDICT")
print("  Arithmetic: delta_0(k,k) = delta_1(k,k) = 0, both increments lie in {0,1}")
print("  for k < R and can exceed 1 once k >= R, the excesses are exclusive, and")
print("  a = b kills both.  So m_{k,k} = 0 and m_{n+1,k} - m_{n,k} in {0,1}.")
print("  Signs: sgn Dhat(1) = (-1)^{delta_1}, sgn Dhat(0) = (-1)^{delta_1+m},")
print("  lead cD_{n,k} > 0, and delta_1 + m = n - k wherever delta_0 vanishes.")
print("  Hence Dhat_n itself is an abstract Sturm family when a > b, and")
print("  (-1)^{n-k} Dhat_n(1-p) is one when b > a -- one abstract theorem,")
print("  applied twice through eq:D-duality.")
print("  Absorption: the equal-degree step takes the smallest zero to p = 0 when")
print("  a > b and the largest to p = 1 when b > a, matching the paper's split")
print("  between eq:equal-degree-alternation and eq:equal-degree-alternation-dual.")
print("ALL PASS")
