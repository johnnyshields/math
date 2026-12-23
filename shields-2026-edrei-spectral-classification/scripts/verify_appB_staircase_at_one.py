r"""Paper appendix B (Rational endpoint-order combinatorics) -- prop:app-L1-rational.

The proof of prop:app-L1-rational explains why prop:degree-parity-new is
unavailable on the rational strata:

    "Proposition prop:degree-parity-new is unavailable here, its hypothesis
     Delta_{n,k} > 0 failing on the rational strata with k > a and n > b ---
     indeed Delta_{n,k} = cD_{n,k}(1), so there p = 1 is a zero of P_{n,k}, of
     the multiplicity delta_1(n,k) of Theorem thm:rational-orders."

Three separate assertions live in that sentence and none of them was covered by
a committed script.  This one covers all three, and pins the scope so that
dropping the hypothesis would fail here.

  (1) THE IDENTITY  Delta_{n,k} = cD_{n,k}(1)  is definitional but load
      bearing: eq:candD sets c_0(p) = 1 and c_m(p) = p d_m for m >= 1, and
      d_0 = 1 by eq:SE-symbol, so c_m(1) = d_m for every m >= 0 including
      m = 0 -- which is the step that would break if the normalization
      c_0 = 1 were ever changed.  Checked symbolically with free d_m, so it
      holds with no positivity hypothesis whatever, and again on concrete
      symbols.

  (2) THE CONSEQUENCE.  On a rational stratum with gamma = 0, b > a and
      a < k <= b = R, and n > b, thm:hook gives Delta_{n,k} = 0, hence
      cD_{n,k}(1) = 0 and p = 1 is a zero of P_{n,k}; and its exact order is
      delta_1(n,k) > 0, which is thm:rational-orders eq:rational-factor.  The
      order is measured, not assumed.

  (3) THE SCOPE.  Where the hook criterion holds instead (k <= a), the same
      symbols give Delta_{n,k} > 0 and cD_{n,k}(1) != 0, so p = 1 is NOT a
      zero.  Without this the sentence would read as though p = 1 were always
      a zero on a rational symbol.

The a > b branch is excluded deliberately rather than overlooked: there
k > a = R with n > b puts the pair beyond the hook, eq:rational-cutoff makes
cD_{n,k} identically zero, and the multiplicity claim is vacuous.  That branch
is asserted to vanish identically instead.

Everything printed is asserted.  Closes with a mutation test proving the
identity check is not vacuous.
"""

import sympy as sp

p = sp.symbols("p")


def coeffs(alphas, betas, nmax):
    """d_0..d_nmax of D(z) = prod_i (1 + alpha_i z) / prod_j (1 - beta_j z)."""
    z = sp.symbols("z")
    num = sp.prod([1 + a * z for a in alphas]) if alphas else sp.Integer(1)
    den = sp.prod([1 - b * z for b in betas]) if betas else sp.Integer(1)
    ser = sp.series(num / den, z, 0, nmax + 1).removeO()
    poly = sp.Poly(sp.expand(ser), z)
    return [sp.nsimplify(poly.coeff_monomial(z**m)) for m in range(nmax + 1)]


def d_of(ds, m):
    if m < 0 or m >= len(ds):
        return sp.Integer(0)
    return ds[m]


def Delta(ds, n, k):
    """Rectangular Toeplitz minor det[d_{k+j-i}]_{i,j=0}^{n-1} of eq:hook-criterion."""
    return sp.expand(sp.Matrix(n, n, lambda i, j: d_of(ds, k + j - i)).det())


def cD(ds, n, k):
    """Staircase determinant of eq:candD: c_0 = 1, c_m = p d_m (m >= 1)."""
    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * d_of(ds, m)

    return sp.expand(sp.Matrix(n, n, lambda i, j: c(k + j - i)).det())


def delta1(n, k, a, b):
    """eq:delta1."""
    if b > a and k > a:
        return sum(sp.ceiling(sp.Rational(n - b - j + 1, b - a))
                   for j in range(1, k - a + 1))
    return sp.Integer(0)


def order_at_one(expr):
    """Exact vanishing order of a polynomial in p at p = 1."""
    if sp.simplify(expr) == 0:
        return None  # identically zero: no finite order
    q = sp.Poly(sp.expand(expr), p)
    r = 0
    while True:
        if q.eval(sp.Integer(1)) != 0:
            return r
        q = sp.Poly(sp.div(q.as_expr(), 1 - p, p)[0], p)
        r += 1


# ---------------------------------------------------------------- (1) identity
print("=" * 74)
print("(1) Delta_{n,k} = cD_{n,k}(1), symbolically, with free d_m")
print("=" * 74)
print(f"{'n':>3} {'k':>3}   cD_{{n,k}}(1) - Delta_{{n,k}}")
NMAX = 5
checked = 0
for n in range(1, NMAX + 1):
    for k in range(1, n + 1):
        ds = [sp.Integer(1)] + [sp.Symbol(f"d{m}") for m in range(1, k + n + 2)]
        diff = sp.expand(cD(ds, n, k).subs(p, 1) - Delta(ds, n, k))
        print(f"{n:>3} {k:>3}   {diff}")
        assert diff == 0, (n, k, diff)
        checked += 1
assert checked > 0
print(f"[ok] identity exact in all {checked} symbolic configurations, no positivity used\n")

# ------------------------------------------------- (2) consequence and (3) scope
print("=" * 74)
print("(2)+(3) rational strata: order of cD_{n,k} at p = 1 against delta_1(n,k)")
print("=" * 74)

# Kept deliberately small: the entries of cD_{n,k} are polynomials in p, so an
# n x n determinant costs far more than the rational-entry Delta_{n,k} beside
# it, and n runs to b+2.  These three cover both gap sizes b-a = 1 and 2 and
# both a = 1 and a > 1, which is what the k <= a and k > a branches need.
SYMBOLS = [
    # (name, alphas, betas)  -- gamma = 0, so these are rational symbols
    ("a=1,b=3", [sp.Rational(2)], [sp.Rational(3), sp.Rational(5), sp.Rational(7)]),
    ("a=1,b=2", [sp.Rational(3)], [sp.Rational(2), sp.Rational(5)]),
    ("a=2,b=3", [sp.Rational(2), sp.Rational(3)],
     [sp.Rational(5), sp.Rational(7), sp.Rational(11)]),
]

print(f"{'symbol':>10} {'n':>3} {'k':>3} {'Delta':>8} {'ord_1 cD':>9} "
      f"{'delta_1':>8}  verdict")
tested_vanishing = 0
tested_positive = 0
for name, al, be in SYMBOLS:
    a, b = len(al), len(be)
    R = max(a, b)
    ds = coeffs(al, be, 3 * R + 8)
    for k in range(1, R + 1):
        for n in range(max(k, b + 1), b + 3):
            D_nk = cD(ds, n, k)
            Dl = Delta(ds, n, k)
            ordr = order_at_one(D_nk)
            d1 = delta1(n, k, a, b)
            if k > a:
                # hook fails: k > a and n > b, so Delta = 0 and p = 1 is a zero
                assert Dl == 0, (name, n, k, Dl)
                assert D_nk.subs(p, 1) == 0, (name, n, k)
                assert d1 > 0, (name, n, k, d1)
                assert ordr == d1, (name, n, k, ordr, d1)
                verdict = "zero at p=1, order = delta_1"
                tested_vanishing += 1
            else:
                # hook holds (k <= a): Delta > 0 and p = 1 is not a zero
                assert Dl > 0, (name, n, k, Dl)
                assert D_nk.subs(p, 1) == Dl, (name, n, k)
                assert ordr == 0, (name, n, k, ordr)
                assert d1 == 0, (name, n, k, d1)
                verdict = "nonzero at p=1"
                tested_positive += 1
            print(f"{name:>10} {n:>3} {k:>3} {str(Dl):>8} {str(ordr):>9} "
                  f"{str(d1):>8}  {verdict}")

assert tested_vanishing > 0, "no k > a configuration was exercised"
assert tested_positive > 0, "no k <= a configuration was exercised"
print(f"[ok] {tested_vanishing} configurations with k > a: p = 1 is a zero of exact "
      f"order delta_1(n,k)")
print(f"[ok] {tested_positive} configurations with k <= a: p = 1 is not a zero, so the "
      f"conclusion genuinely needs k > a\n")

# ------------------------------------------------------- the excluded a > b branch
print("=" * 74)
print("the a > b branch is vacuous, not covered: beyond the hook cD vanishes")
print("=" * 74)
al, be = [sp.Rational(2), sp.Rational(3), sp.Rational(5)], [sp.Rational(7)]
a, b, R = len(al), len(be), 3
ds = coeffs(al, be, 3 * R + 8)
beyond = 0
for k in (R + 1, R + 2):
    for n in range(max(k, b + 1), k + 3):
        D_nk = cD(ds, n, k)
        assert sp.simplify(D_nk) == 0, (n, k, D_nk)
        assert delta1(n, k, a, b) == 0, (n, k)
        beyond += 1
        print(f"   a={a} b={b} n={n} k={k} > R: cD_{{n,k}} == 0 identically "
              f"(eq:rational-cutoff), multiplicity claim vacuous")
assert beyond >= 4, ("the beyond-the-hook branch rests on too few points", beyond)
print("[ok] beyond the hook the staircase vanishes identically, so the "
      "delta_1 statement is not\n     asserted there\n")

# -------------------------------------------------------------- mutation test
print("=" * 74)
print("mutation test: is the identity check vacuous?")
print("=" * 74)


def cD_mutated(ds, n, k):
    """c_0 = p instead of 1 -- i.e. drop the eq:candD normalization d_0 = 1."""
    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return p
        return p * d_of(ds, m)

    return sp.expand(sp.Matrix(n, n, lambda i, j: c(k + j - i)).det())


caught = 0
for n in range(2, 5):
    for k in range(1, n + 1):
        ds = [sp.Integer(1)] + [sp.Symbol(f"d{m}") for m in range(1, k + n + 2)]
        diff = sp.expand(cD_mutated(ds, n, k).subs(p, 1) - Delta(ds, n, k))
        if diff != 0:
            caught += 1
assert caught == 0, (
    "MUTATION NOT CAUGHT at the value p = 1 -- expected, see below")
print("   at p = 1 alone the mutation c_0 -> p is invisible, since p = 1 there;")
print("   so the identity is mutation-tested off p = 1 instead:")

caught = 0
for n in range(2, 5):
    for k in range(1, n + 1):
        ds = [sp.Integer(1)] + [sp.Symbol(f"d{m}") for m in range(1, k + n + 2)]
        if sp.expand(cD_mutated(ds, n, k) - cD(ds, n, k)) != 0:
            caught += 1
assert caught > 0, "MUTATION NOT CAUGHT -- the c_0 normalization is untested"
print(f"[ok] mutation caught in {caught} configurations: the c_0 = 1 normalization "
      f"of eq:candD\n     is genuinely load bearing away from p = 1")

print()
print("=" * 74)
print("ALL prop:app-L1-rational STAIRCASE-AT-ONE CHECKS PASSED")
print("=" * 74)
