r"""Ground truth for the statements the Lean development formalizes.

Four claims that a formal proof has to get exactly right, each re-derived here before it is
written down in Lean rather than transcribed from the manuscript:

  (1) `cor:joint-minors` -- the Boolean equivalence, exhaustively over a bounded range and
      including the infinite parameter counts;
  (2) `eq:D-duality` -- the sign `(-1)^{k(n+1)}`, and that the row and column signs really do
      cancel, checked symbolically on the `k x k` determinant;
  (3) `eq:Toda-new` -- the Desnanot--Jacobi index bookkeeping on the staircase minor;
  (4) `rem:zero-inflation` -- the scaling exponent `r^{kn} N^{-n}`.

Every claim is an `assert`.
"""
import itertools
import sympy as sp

INF = None  # stands for an infinite parameter count


def le(x, y):
    """x <= y with y possibly infinite."""
    return True if y is INF else x <= y


def maxi(x, y):
    return INF if (x is INF or y is INF) else max(x, y)


def mini(x, y):
    return y if x is INF else (x if y is INF else min(x, y))


def le2(x, y):
    """x <= y where BOTH may be infinite."""
    if y is INF:
        return True
    if x is INF:
        return False
    return x <= y


# ------------------------------------------------------------------ (1) cor:joint-minors
print("(1) cor:joint-minors -- ((k<=a or n<=b) and (n<=a or k<=b))")
print("                       <-> (max(n,k)<=max(a,b) or min(n,k)<=min(a,b))")
vals = [0, 1, 2, 3, 4, 5, INF]
bad = []
for a, b in itertools.product(vals, repeat=2):
    for n, k in itertools.product(range(1, 7), repeat=2):
        lhs = (le(k, a) or le(n, b)) and (le(n, a) or le(k, b))
        rhs = le2(max(n, k), maxi(a, b)) or le2(min(n, k), mini(a, b))
        if lhs != rhs:
            bad.append((a, b, n, k, lhs, rhs))
assert not bad, "counterexamples to cor:joint-minors: %s" % bad[:5]
print("  no counterexample over a,b in {0..5, inf}, n,k in {1..6}: EQUIVALENCE HOLDS")

print("\n  cor:hierarchy-retention -- (for all n,k>=1: k<=a or n<=b) <-> (a=inf or b=inf)")
bad = []
for a, b in itertools.product(vals, repeat=2):
    lhs = all(le(k, a) or le(n, b) for n in range(1, 12) for k in range(1, 12))
    rhs = (a is INF) or (b is INF)
    if lhs != rhs:
        bad.append((a, b, lhs, rhs))
assert not bad, "counterexamples: %s" % bad[:5]
print("  holds over the same range (n,k up to 11): EQUIVALENCE HOLDS")

# ------------------------------------------------------------------ (2) eq:D-duality sign
print("\n(2) eq:D-duality -- det[(-1)^{n-i+j+1} u B'_{n-i+j}]_{i,j=1..k}")
print("                    =? (-1)^{k(n+1)} u^k det[B'_{n-i+j}]_{i,j=1..k}")
u = sp.symbols('u')
for k in range(1, 6):
    for n in range(k, k + 5):
        Bp = {m: sp.Symbol('B%d' % m) for m in range(0, n + k + 2)}
        M = sp.Matrix(k, k, lambda i, j: (-1) ** (n - (i + 1) + (j + 1) + 1) * u
                      * Bp[n - (i + 1) + (j + 1)])
        N = sp.Matrix(k, k, lambda i, j: Bp[n - (i + 1) + (j + 1)])
        lhs = sp.expand(M.det())
        rhs = sp.expand((-1) ** (k * (n + 1)) * u ** k * N.det())
        assert sp.simplify(lhs - rhs) == 0, (k, n)
print("  verified symbolically for k = 1..5, n = k..k+4: SIGN IS CORRECT AS PRINTED")
for k in range(1, 8):
    assert (-1) ** (k * (k + 1)) == 1
print("  (-1)^{k(k+1)} = 1 for k = 1..7: the row/column signs do cancel")

# ------------------------------------------------------------------ (3) eq:Toda-new
print("\n(3) eq:Toda-new -- D_{n,k}^2 = D_{n+1,k} D_{n-1,k} + D_{n,k-1} D_{n,k+1}")
p = sp.symbols('p')


def cD(dseq, n, k):
    """cD_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0..n-1}, c_0 = 1, c_m = p d_m (m>=1), c_m = 0 (m<0)."""
    if n == 0 or k == 0:
        return sp.Integer(1)

    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return p * dseq[m]
    return sp.expand(sp.Matrix(n, n, lambda i, j: c(k + j - i)).det())


dsym = [sp.Integer(1)] + [sp.Symbol('d%d' % m) for m in range(1, 14)]
ok = 0
for n in range(1, 5):
    for k in range(1, 4):
        lhs = sp.expand(cD(dsym, n, k) ** 2)
        rhs = sp.expand(cD(dsym, n + 1, k) * cD(dsym, n - 1, k)
                        + cD(dsym, n, k - 1) * cD(dsym, n, k + 1))
        assert sp.simplify(lhs - rhs) == 0, ("Toda fails at", n, k)
        ok += 1
print("  verified symbolically at %d index pairs (n=1..4, k=1..3): HOLDS AS PRINTED" % ok)
print("  note the convention it needs: cD_{0,k} = cD_{n,0} = 1, and cD is the")
print("  n x n `eq:candD` form, not the k x k dual form")

# ------------------------------------------------------------------ (4) rem:zero-inflation
print("\n(4) rem:zero-inflation -- c'_m = c_m r^m / N  =>  D'_{n,k} = r^{kn} N^{-n} D_{n,k}")
r, N = sp.symbols('r N', positive=True)
for n in range(1, 5):
    for k in range(0, 4):
        def c(m):
            if m < 0:
                return sp.Integer(0)
            if m == 0:
                return sp.Integer(1)
            return p * dsym[m]
        A = sp.Matrix(n, n, lambda i, j: c(k + j - i))
        Ap = sp.Matrix(n, n, lambda i, j: c(k + j - i) * r ** (k + j - i) / N)
        lhs = sp.expand(sp.cancel(Ap.det()))
        rhs = sp.expand(sp.cancel(r ** (k * n) * N ** (-n) * A.det()))
        assert sp.simplify(lhs - rhs) == 0, ("scaling fails at", n, k)
print("  verified symbolically for n = 1..4, k = 0..3: EXPONENT r^{kn} N^{-n} IS CORRECT")

print("\nALL PASS")
