r"""Paper sections 4, 6 and 10 -- sec:duality, subsec:dual-polynomial;
cor:principal-minor-transform (sec:transfer); rem:rational-fugacity-atoms
(sec:rational).

Edrei duality in the fugacity coordinate is reversal of the coefficient list.

The unnormalized transform of eq:fugacity-pencil is

    Z#_{n,k}(xi) = (1-xi)^m P_{n,k}(1/(1-xi)) = det(T_{n,k} - xi S_n^k)
                 = sum_C Delta_C xi^{|C|},        m = n-k,

with the staircase minors Delta_C of eq:app-DeltaC.  The parameter reflection
p -> 1-p of thm:exterior-duality is xi -> 1/xi in this coordinate, because
p(1-p) = -xi/(1-xi) = p(1/xi); so eq:P-duality transports to

    Z#^f_{n,k}(xi) = (-1)^{k(n+1)+m} xi^m Z#^{f^vee}_{n,k}(1/xi),

and at ODD k the two signs cancel, k(n+1) + (n-k) = 2(n+1) - (k+1)(1-k) ... more
directly, (-1)^{k(n+1)} = (-1)^{n+1} and (-1)^{n-k} = (-1)^{n+1}, so

    Z#^f_{n,k}(xi) = xi^{n-k} Z#^{f^vee}_{n,k}(1/xi)          (k odd).

CHECKED HERE, each as a failing assertion, in exact rational arithmetic.

  (1) The elementary half: xi(1-p) = 1/xi(p) as an identity of rational
      functions, and p(1/xi) = 1 - p(xi).

  (2) eq:fugacity-pencil itself, all three members equal as exact polynomials,
      on strict and non-strict cells alike, at odd k.  Also checked at even k,
      where the first two members still agree -- the algebra is parity-free --
      but the third acquires the sign (-1)^{(k+1)|C|} of lem:app-Laplace, so
      the coefficients are NOT nonnegative there.  That sign is what the odd-k
      hypothesis of eq:fugacity-pencil buys.

  (3) THE REVERSAL, at odd k, sign-free: the coefficient list of Z#^f_{n,k} is
      the reverse of that of Z#^{f^vee}_{n,k}, padded to length m+1.  Run on a
      two-sided rational symbol, on one with gamma > 0 (nonrational, so every
      cell is strict), and on a self-dual symbol, where it becomes palindromy.

  (4) The mechanism, and it is sharper than (3): the staircase minors match
      ONE BY ONE under complementation,

          Delta^f_C = Delta^{f^vee}_{C^c},      C^c = {0..m-1} \ C,

      at every k, even as well as odd, and with no sign.  Summing over |C| = r
      gives sum_{|C|=r} Delta^f_C = sum_{|C|=m-r} Delta^{f^vee}_C, which is (3)
      read off eq:fugacity-pencil.

      Also checked: Delta_C = Delta_{rev(C)} under c -> m-1-c, which is
      persymmetry of the Toeplitz array [d_{k+j-i}] and is why complementation
      and reverse-complementation both match.

  (7) The mechanism behind (4), step by step, on the unitriangular Toeplitz
      matrix L = L(D), L_{uv} = d_{u-v}:

        (a) L^{-1} = E L(D^vee) E with E = diag((-1)^u), since 1/D(z) =
            D^vee(-z) -- this is \cite[Lem. 2]{Aissen1952GeneratingFunctions},
            already cited by the proof of prop:degree-parity-new;
        (b) det L = 1, so Jacobi's complementary-minor identity carries no
            denominator, and its sign (-1)^{sum A + sum B} cancels against the
            E-signature of (a), leaving det L^vee[A,B] = det L[B^c,A^c] with NO
            sign -- checked here, against the three other orientations, which
            all fail;
        (c) the dictionary Delta_C = det L[{k..k+n-1} \ K, {0..n-1} \ K] with
            K = C + k;
        (d) the tail: det L[B^c,A^c] does not depend on the truncation N used to
            take complements, and equals Delta^f_{C^c}.

      (a)-(c) are one line each; (d) is the step that would need a real argument
      in prose, the complementary sets carrying {0..k-1} and a growing
      unitriangular tail that has to be factored out.  Checked numerically at
      three truncations, not proved here.

  (5) The sign at even k really is -1 somewhere, so the sign-free form of (3)
      is a statement about odd k and not an accident of the examples.

  (6) rem:rational-fugacity-atoms, both halves, and that the reversal exchanges
      them.  For b > a and odd k > a the constant term Delta_{n,k} vanishes and
      ord_{xi=0} Z# = delta_1(n,k) of eq:delta1 while deg Z# = m; for the dual
      symbol a^vee > b^vee and the mirror statement holds with delta_0 of
      eq:delta0, and delta_0^{f^vee}(n,k) = delta_1^f(n,k) because duality
      swaps a and b.  So the second half of the remark is the first half read
      through (3).

Not duplicated here: eq:D-duality in cleared form is already checked exactly by
item (A) of verify_rational_signs_dual.py, and eq:principal-minor-transform by
verify_principal_minor_transform.py.  The self-dual band consequence
xi(p_{k,-}) = 1/xi(p_{k,+}) is item (5) of verify_fugacity_transport.py, which
is the limiting-band reading; neither the reversal (3) nor the minor identity
(4) is checked anywhere else in scripts/.

Exact throughout: Fraction coefficients, sympy Poly over QQ.  No floating point.
"""
from fractions import Fraction as F
from itertools import combinations

import sympy as sp

p, xi = sp.symbols("p xi")


# --------------------------------------------------------------------------
# symbols: D(z) = e^{gamma z} prod(1 + alpha_i z) / prod(1 - beta_j z)
# --------------------------------------------------------------------------
class Symbol:
    def __init__(self, alphas, betas, gamma=0, name=""):
        self.alphas = [F(a) for a in alphas]
        self.betas = [F(b) for b in betas]
        self.gamma = F(gamma)
        self.a, self.b = len(self.alphas), len(self.betas)
        self.name = name

    def dual(self):
        """eq:dual-def: D^vee(z) = 1/D(-z) swaps (alpha_i) and (beta_j)."""
        return Symbol(self.betas, self.alphas, self.gamma, self.name + "^vee")

    def d(self, N):
        """Exact d_0..d_N of eq:SE-symbol, via the logarithmic derivative."""
        # (log D)'(z) = gamma + sum a/(1+a z) + sum b/(1-b z); L[m] = [z^m](log D)'
        L = []
        for m in range(N + 1):
            v = self.gamma if m == 0 else F(0)
            for a in self.alphas:
                v += a * (-a) ** m
            for b in self.betas:
                v += b ** (m + 1)
            L.append(v)
        d = [F(1)] + [F(0)] * N
        for n in range(N):
            s = F(0)
            for m in range(n + 1):
                s += L[m] * d[n - m]
            d[n + 1] = s / (n + 1)
        return d


def sanity_d(sym, N=6):
    """Guard the recursion against a typo: compare with a direct series product."""
    num = [F(1)] + [F(0)] * N
    for a in sym.alphas:                       # multiply by (1 + a z)
        num = [num[i] + (a * num[i - 1] if i else F(0)) for i in range(N + 1)]
    den = [F(1)] + [F(0)] * N
    for b in sym.betas:                        # multiply by 1/(1 - b z) = sum b^n z^n
        den = [sum(den[i - t] * b ** t for t in range(i + 1)) for i in range(N + 1)]
    ex = [F(0)] * (N + 1)                      # e^{gamma z}
    fact = F(1)
    for i in range(N + 1):
        ex[i] = sym.gamma ** i / fact
        fact *= i + 1
    out = [F(0)] * (N + 1)
    for i in range(N + 1):
        for j in range(N + 1 - i):
            for l in range(N + 1 - i - j):
                out[i + j + l] += num[i] * den[j] * ex[l]
    return out


# --------------------------------------------------------------------------
# the staircase objects
# --------------------------------------------------------------------------
def dget(d, m):
    """d_m extended by zero for m < 0 (subsec:setup-pencils)."""
    return d[m] if 0 <= m < len(d) else F(0)


def T_mat(d, n, k):
    """T_{n,k} = [d_{k+j-i}]_{i,j=0}^{n-1}."""
    return [[dget(d, k + j - i) for j in range(n)] for i in range(n)]


def Sk_mat(n, k):
    """S_n^k, the k-th power of the nilpotent lower shift: 1 at i - j = k."""
    return [[1 if i - j == k else 0 for j in range(n)] for i in range(n)]


def to_sympy(M):
    return sp.Matrix([[sp.Rational(x.numerator, x.denominator)
                       if isinstance(x, F) else sp.Integer(x) for x in row]
                      for row in M])


def cD_poly(d, n, k):
    """cD_{n,k}(p) = det(p T_{n,k} + (1-p) S_n^k), eq:pencil-matrix."""
    T, S = to_sympy(T_mat(d, n, k)), to_sympy(Sk_mat(n, k))
    return sp.Poly(sp.expand((p * T + (1 - p) * S).det(method="berkowitz")), p)


def P_poly(d, n, k):
    """P_{n,k} = cD_{n,k}/p^k, eq:Pnk; the division is exact."""
    D = cD_poly(d, n, k)
    q, r = sp.div(D, sp.Poly(p ** k, p))
    assert r.is_zero, ("p^k does not divide cD", n, k, r)
    return q


def Zsharp_det(d, n, k):
    """det(T_{n,k} - xi S_n^k), the middle member of eq:fugacity-pencil."""
    T, S = to_sympy(T_mat(d, n, k)), to_sympy(Sk_mat(n, k))
    return sp.Poly(sp.expand((T - xi * S).det(method="berkowitz")), xi)


def Zsharp_from_P(d, n, k):
    """(1-xi)^m P_{n,k}(1/(1-xi)), the left member of eq:fugacity-pencil."""
    m = n - k
    P = P_poly(d, n, k)
    e = sp.cancel(sp.expand((1 - xi) ** m * P.as_expr().subs(p, 1 / (1 - xi))))
    return sp.Poly(sp.expand(e), xi)


def deltas(d, n, k):
    """{|C|: sum of Delta_C} over C subset {0..n-k-1}, from eq:app-DeltaC."""
    out = {}
    per_C = {}
    base = range(n)
    for r in range(n - k + 1):
        acc = F(0)
        for C in combinations(range(n - k), r):
            I = [i for i in base if i not in {c + k for c in C}]
            J = [j for j in base if j not in set(C)]
            M = to_sympy([[dget(d, k + j - i) for j in J] for i in I])
            v = M.det(method="berkowitz") if I else sp.Integer(1)
            v = F(sp.Rational(v).p, sp.Rational(v).q)
            per_C[C] = v
            acc += v
        out[r] = acc
    return out, per_C


def deltas_one(d, n, k, C):
    """Delta_C alone, eq:app-DeltaC, without building the whole family."""
    I = sorted(set(range(n)) - {c + k for c in C})
    J = sorted(set(range(n)) - set(C))
    if not I:
        return F(1)
    M = to_sympy([[dget(d, k + j - i) for j in J] for i in I])
    v = sp.Rational(M.det(method="berkowitz"))
    return F(v.p, v.q)


def coeffs(P, m):
    """Coefficient list c_0..c_m of a Poly in xi, zero-padded."""
    c = [P.as_expr().coeff(xi, r) for r in range(m + 1)]
    assert sp.expand(P.as_expr() - sum(c[r] * xi ** r for r in range(m + 1))) == 0
    return [sp.Rational(x) for x in c]


# ==========================================================================
S_RAT = Symbol([1, F(1, 2)], [F(1, 3), F(1, 4)], 0, "S_rat (a=b=2)")
S_GAM = Symbol([F(1, 2)], [F(1, 3)], 1, "S_gam (gamma=1, nonrational)")
S_SD = Symbol([1, F(1, 3)], [1, F(1, 3)], 0, "S_sd (self-dual)")
S_UP = Symbol([F(1, 2)], [F(1, 3), F(1, 5), F(1, 7), F(1, 9)], 0, "S_up (a=1,b=4)")

print("=" * 74)
print("(0) the d_n recursion agrees with a direct series product")
print("=" * 74)
for s in (S_RAT, S_GAM, S_SD, S_UP, S_UP.dual()):
    assert s.d(6) == sanity_d(s, 6), s.name
    print(f"  {s.name}: d_0..d_6 = {[str(x) for x in s.d(6)]}")

print()
print("=" * 74)
print("(1) xi(1-p) = 1/xi(p): the reflection is inversion in the coordinate")
print("=" * 74)
xi_of = -(1 - p) / p
assert sp.cancel(xi_of.subs(p, 1 - p) - 1 / xi_of) == 0
p_of = 1 / (1 - xi)
assert sp.cancel(p_of.subs(xi, 1 / xi) - (1 - p_of)) == 0
print("  xi(1-p) - 1/xi(p) = 0 and p(1/xi) - (1 - p(xi)) = 0, identically")

print()
print("=" * 74)
print("(2) eq:fugacity-pencil: the three members, and the role of odd k")
print("=" * 74)
for s in (S_RAT, S_GAM, S_UP):
    d = s.d(14)
    for k in (1, 3, 2):
        for n in range(k, k + 5):
            m = n - k
            Zl, Zd = Zsharp_from_P(d, n, k), Zsharp_det(d, n, k)
            assert sp.expand(Zl.as_expr() - Zd.as_expr()) == 0, (s.name, n, k)
            agg, _ = deltas(d, n, k)
            cs = coeffs(Zd, m)
            for r in range(m + 1):
                want = sp.Rational(agg[r].numerator, agg[r].denominator)
                if k % 2 == 1:
                    assert cs[r] == want, (s.name, n, k, r, cs[r], want)
                else:
                    assert cs[r] == (-1) ** r * want, (s.name, n, k, r)
                assert want >= 0, ("Delta_C sum negative", s.name, n, k, r)
        par = "odd" if k % 2 else "even"
        print(f"  {s.name} k={k} ({par}): left = middle for n={k}..{k+4}; "
              f"right matches with sign (-1)^{{(k+1)|C|}}"
              + ("" if k % 2 else ", so coefficients alternate"))

print()
print("=" * 74)
print("(3) THE REVERSAL at odd k, sign-free")
print("=" * 74)
for s in (S_RAT, S_GAM, S_SD, S_UP):
    sv = s.dual()
    d, dv = s.d(14), sv.d(14)
    for k in (1, 3, 5):
        for n in range(k, k + 5):
            m = n - k
            cf = coeffs(Zsharp_det(d, n, k), m)
            cv = coeffs(Zsharp_det(dv, n, k), m)
            assert cf == cv[::-1], (s.name, n, k, cf, cv)
            # the same statement as a functional identity
            Zf = Zsharp_det(d, n, k).as_expr()
            Zv = Zsharp_det(dv, n, k).as_expr()
            assert sp.cancel(Zf - xi ** m * Zv.subs(xi, 1 / xi)) == 0, (s.name, n, k)
    extra = "  (self-dual: palindromic)" if s.name.startswith("S_sd") else ""
    print(f"  {s.name}: coefficient list reverses against {sv.name} "
          f"at k=1,3,5, n=k..k+4{extra}")

print()
print("=" * 74)
print("(4) the minors match one by one under complementation")
print("=" * 74)
for s in (S_RAT, S_UP, S_GAM):
    sv = s.dual()
    d, dv = s.d(16), sv.d(16)
    for k in (1, 2, 3, 4):
        for n in range(k + 1, k + 5):
            m = n - k
            _, per = deltas(d, n, k)
            aggv, perv = deltas(dv, n, k)
            for C, v in per.items():
                Cc = tuple(c for c in range(m) if c not in set(C))
                assert v == perv[Cc], (s.name, n, k, C, v, perv[Cc])
                # persymmetry of [d_{k+j-i}]: reversing C leaves the minor alone
                Cr = tuple(sorted(m - 1 - c for c in C))
                assert v == per[Cr], ("persymmetry", s.name, n, k, C)
            # the aggregate that (3) is read off
            agg, _ = deltas(d, n, k)
            for r in range(m + 1):
                assert agg[r] == aggv[m - r], (s.name, n, k, r)
    print(f"  {s.name}: Delta^f_C = Delta^fvee_{{C^c}} for every C, k=1..4, "
          f"n=k+1..k+4; and Delta_C = Delta_{{rev(C)}}")
# the one-line consequence, checked as a consequence rather than re-derived
for s in (S_RAT, S_UP):
    d, dv = s.d(16), s.dual().d(16)
    for k in (1, 3):
        for n in range(k + 1, k + 5):
            m = n - k
            agg, _ = deltas(d, n, k)
            aggv, _ = deltas(dv, n, k)
            lhs = sum(sp.Rational(agg[r].numerator, agg[r].denominator) * xi ** r
                      for r in range(m + 1))
            rhs = xi ** m * sum(sp.Rational(aggv[r].numerator, aggv[r].denominator)
                                * xi ** (-r) for r in range(m + 1))
            assert sp.cancel(lhs - rhs) == 0, (s.name, n, k)
print("  summing over |C| = r turns that into the reversal (3), odd k")

print()
print("=" * 74)
print("(5) at even k the sign is genuinely -1 somewhere")
print("=" * 74)
signs = set()
for s in (S_RAT, S_UP):
    sv = s.dual()
    d, dv = s.d(14), sv.d(14)
    for k in (2, 4):
        for n in range(k, k + 4):
            m = n - k
            Zf = Zsharp_det(d, n, k).as_expr()
            Zv = Zsharp_det(dv, n, k).as_expr()
            sgn = (-1) ** (k * (n + 1) + m)
            assert sp.cancel(Zf - sgn * xi ** m * Zv.subs(xi, 1 / xi)) == 0, \
                (s.name, n, k)
            signs.add(sgn)
assert -1 in signs, "no negative sign found; the odd-k cancellation is untested"
print("  the general form holds with (-1)^{k(n+1)+m} at k=2,4; both signs occur,")
print("  and k(n+1)+(n-k) is even exactly when k is odd")

print()
print("=" * 74)
print("(6) rem:rational-fugacity-atoms: the two halves are one, via (3)")
print("=" * 74)


def delta0(n, k, a, b):
    """eq:delta0."""
    if a > b and k > b:
        return sum(-((-(n - a - j + 1)) // (a - b)) for j in range(1, k - b + 1))
    return 0


def delta1(n, k, a, b):
    """eq:delta1."""
    if b > a and k > a:
        return sum(-((-(n - b - j + 1)) // (b - a)) for j in range(1, k - a + 1))
    return 0


s, sv = S_UP, S_UP.dual()
d, dv = s.d(20), sv.d(20)
k = 3
assert s.b > s.a and k > s.a and k < max(s.a, s.b)
assert sv.a > sv.b and k > sv.b
for n in range(k + 1, k + 8):
    m = n - k
    cf = coeffs(Zsharp_det(d, n, k), m)
    cv = coeffs(Zsharp_det(dv, n, k), m)
    ordf = min(r for r in range(m + 1) if cf[r] != 0)
    degf = max(r for r in range(m + 1) if cf[r] != 0)
    ordv = min(r for r in range(m + 1) if cv[r] != 0)
    degv = max(r for r in range(m + 1) if cv[r] != 0)
    d1, d0v = delta1(n, k, s.a, s.b), delta0(n, k, sv.a, sv.b)
    assert d1 == d0v, (n, d1, d0v)                    # duality swaps a and b
    assert ordf == d1, (n, ordf, d1)                  # theta_1 side: Delta_{n,k}=0
    assert degf == m, (n, degf, m)                    # degree is full
    assert ordv == 0, (n, ordv)                       # theta_0 side: Delta_{n,k}>0
    assert degv == m - d0v, (n, degv, m - d0v)        # degree drops by delta_0
    assert ordf == m - degv and degf == m - ordv, (n,)  # (3) exchanges the two
    print(f"  n={n}: f (b>a): ord={ordf}=delta_1, deg={degf}=m  |  "
          f"f^vee (a>b): ord={ordv}, deg={degv}=m-delta_0  |  reversal matches")

print()
print("=" * 74)
print("(7) the mechanism: L^-1 = E L^vee E, det L = 1, Jacobi, and the tail")
print("=" * 74)


def L_minor(d, rows, cols):
    """det L[rows, cols] for the unitriangular Toeplitz L_{uv} = d_{u-v}."""
    if not rows:
        return sp.Integer(1)
    return sp.Matrix([[sp.Rational(dget(d, u - v).numerator,
                                   dget(d, u - v).denominator)
                       for v in cols] for u in rows]).det(method="berkowitz")


s = S_GAM
sv = s.dual()
d, dv = s.d(60), sv.d(60)

# (a) and (b) on a truncation
NL = 10
Lm = sp.Matrix(NL, NL, lambda u, v: sp.Rational(dget(d, u - v).numerator,
                                                dget(d, u - v).denominator))
Lv = sp.Matrix(NL, NL, lambda u, v: sp.Rational(dget(dv, u - v).numerator,
                                                dget(dv, u - v).denominator))
E = sp.diag(*[(-1) ** u for u in range(NL)])
assert Lm.det() == 1, "L is not unitriangular"
assert sp.simplify(Lm.inv() - E * Lv * E) == sp.zeros(NL, NL)
print(f"  (a) L^-1 = E L(D^vee) E exactly at N={NL}; (b) det L = 1")

n, k, NN = 7, 3, 20
m = n - k
orient = {"L[B^c,A^c], no sign": 0, "L[B^c,A^c], signed": 0,
          "L[A^c,B^c], no sign": 0, "L[A^c,B^c], signed": 0}
for r in range(m + 1):
    for C in combinations(range(m), r):
        K = {c + k for c in C}
        A = sorted(set(range(k, k + n)) - K)          # rows of L^vee
        B = sorted(set(range(n)) - K)                 # cols of L^vee
        # (c) the dictionary
        assert L_minor(dv, A, B) == sp.Rational(deltas_one(dv, n, k, C)), (C,)
        lhs = L_minor(dv, A, B)
        Ac = sorted(set(range(NN)) - set(A))
        Bc = sorted(set(range(NN)) - set(B))
        sgn = (-1) ** (sum(A) + sum(B))
        orient["L[B^c,A^c], no sign"] += (lhs == L_minor(d, Bc, Ac))
        orient["L[B^c,A^c], signed"] += (lhs == sgn * L_minor(d, Bc, Ac))
        orient["L[A^c,B^c], no sign"] += (lhs == L_minor(d, Ac, Bc))
        orient["L[A^c,B^c], signed"] += (lhs == sgn * L_minor(d, Ac, Bc))
tot = 2 ** m
assert orient["L[B^c,A^c], no sign"] == tot, orient
for other in ("L[B^c,A^c], signed", "L[A^c,B^c], no sign", "L[A^c,B^c], signed"):
    assert orient[other] == 0, (other, orient[other])
print(f"  (c) Delta_C = det L[{{k..k+n-1}}\\K, {{0..n-1}}\\K] on all {tot} subsets")
print(f"  (b) det L^vee[A,B] = det L[B^c,A^c] sign-free on {tot}/{tot}; the "
      f"three other orientations score 0")

# (d) the complementary minor is truncation-independent and lands on C^c
for r in range(m + 1):
    for C in combinations(range(m), r):
        K = {c + k for c in C}
        A = sorted(set(range(k, k + n)) - K)
        B = sorted(set(range(n)) - K)
        vals = set()
        for N2 in (k + n, NN, NN + 10):
            Ac = sorted(set(range(N2)) - set(A))
            Bc = sorted(set(range(N2)) - set(B))
            vals.add(L_minor(d, Bc, Ac))
        assert len(vals) == 1, ("truncation-dependent", C, vals)
        Cc = tuple(c for c in range(m) if c not in set(C))
        assert vals.pop() == sp.Rational(deltas_one(d, n, k, Cc)), C
print(f"  (d) det L[B^c,A^c] is the same at N = {k+n}, {NN}, {NN+10} and equals "
      f"Delta^f_{{C^c}}: all {tot} subsets")

print()
print("PASS  check_dual_fugacity.py")
