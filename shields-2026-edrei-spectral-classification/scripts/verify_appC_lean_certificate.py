r"""Paper appendix C (`app:operators`), `prop:app-cross-rank` -- the data a machine-checked
proof needs.

`verify_appC_cross_rank_certificate.py` establishes the counterexample with Sturm counts.
Sturm's theorem is not available in a proof assistant here, so this script produces the two
substitutes a formal proof can consume directly:

  (1) interior rational points inside `(41/50, 47/50)` at which `P_{10,1}` changes sign, so
      that two roots there follow from the intermediate value theorem alone;

  (2) a Bernstein positivity certificate for `P_{10,3}` on `[41/50, 47/50]`: the coefficients
      of `(1+u)^d P((r + s u)/(1+u))`.  All of one strict sign means no root in `(r,s)`,
      because `u |-> (r + s u)/(1 + u)` maps `(0, infinity)` onto `(r, s)`.

Exact rational arithmetic throughout; every claim is an `assert`.
"""
import sympy as sp

p = sp.symbols('p')
u = sp.symbols('u')
q = sp.Rational(1, 2)


def qpoch(n):
    r = sp.Integer(1)
    for i in range(1, n + 1):
        r *= (1 - q ** i)
    return r


def d(N):
    s = sp.Integer(0)
    for j in range(N + 1):
        s += q ** sp.Rational(j * (j - 1), 2) / (qpoch(j) * qpoch(N - j))
    return sp.Rational(s)


ds = [sp.Integer(1)] + [d(N) for N in range(1, 15)]
assert ds[1:6] == [sp.Integer(4), sp.Integer(8), sp.Rational(80, 7),
                   sp.Rational(96, 7), sp.Rational(3264, 217)], "Euler coefficients disagree"
print("d_0..d_12 (exact):")
for N in range(13):
    print("  d_%-2d = %s" % (N, ds[N]))

# B_0 = 1,  B_n = p sum_{j=1}^n (-1)^{j+1} d_j B_{n-j}
B = [sp.Integer(1)]
for n in range(1, 14):
    B.append(sp.expand(p * sum((-1) ** (j + 1) * ds[j] * B[n - j] for j in range(1, n + 1))))

n = 10


def staircase(k):
    """cD_{n,k} = det[B_{n-i+j}]_{i,j=1..k}  (eq:dualJT-main)."""
    M = sp.Matrix(k, k, lambda i, j: B[n - (i + 1) + (j + 1)])
    return sp.expand(M.det())


P1 = sp.Poly(sp.cancel(staircase(1) / p ** 1), p)
P3 = sp.Poly(sp.cancel(staircase(3) / p ** 3), p)
assert P1.degree() == 9 and P3.degree() == 7, (P1.degree(), P3.degree())
print("\ndeg P_(10,1) = %d,  deg P_(10,3) = %d" % (P1.degree(), P3.degree()))


def integerize(P):
    den = sp.ilcm(*[sp.Rational(c).q for c in P.all_coeffs()])
    Q = sp.Poly(sp.expand(P.as_expr() * den), p)
    g = sp.igcd(*[sp.Integer(c) for c in Q.all_coeffs()])
    return sp.Poly(sp.expand(Q.as_expr() / g), p)


P1i, P3i = integerize(P1), integerize(P3)
assert all(c.is_integer for c in P1i.all_coeffs())
assert all(c.is_integer for c in P3i.all_coeffs())
print("\ninteger coefficients, leading first:")
print("  P_(10,1) :", P1i.all_coeffs())
print("  P_(10,3) :", P3i.all_coeffs())

r, s = sp.Rational(41, 50), sp.Rational(47, 50)

# ---------------------------------------------------------------- (1) sign changes of P_{10,1}
print("\n(1) interior sign changes of P_(10,1) on (41/50, 47/50)")
grid = [r + (s - r) * sp.Rational(i, 60) for i in range(61)]
signs = [(x, sp.sign(P1i.eval(x))) for x in grid]
changes = [(signs[i][0], signs[i + 1][0]) for i in range(len(signs) - 1)
           if signs[i][1] * signs[i + 1][1] < 0]
assert len(changes) >= 2, "expected at least two sign changes, found %d" % len(changes)
witness = [grid[0]]
for a, b in changes:
    witness.append(b)
wpts = [changes[0][0], changes[0][1], changes[1][1]]
# tighten to three points with alternating signs
x0, x1, x2 = wpts
sg = [sp.sign(P1i.eval(x)) for x in (x0, x1, x2)]
assert sg[0] * sg[1] < 0 and sg[1] * sg[2] < 0, sg
print("  P_(10,1) at %s -> %s" % (x0, sg[0]))
print("  P_(10,1) at %s -> %s" % (x1, sg[1]))
print("  P_(10,1) at %s -> %s" % (x2, sg[2]))
print("  41/50 < %s < %s < %s < 47/50 : %s"
      % (x0, x1, x2, r < x0 and x0 < x1 and x1 < x2 and x2 < s))
assert r < x0 < x1 < x2 < s
print("  => two distinct roots of P_(10,1) in (41/50, 47/50) by the IVT alone")
print("  exact values:")
for x in (x0, x1, x2):
    print("    P_(10,1)(%s) = %s" % (x, P1i.eval(x)))

# ---------------------------------------------------------------- (2) Bernstein certificate
print("\n(2) Bernstein certificate for P_(10,3) on [41/50, 47/50]")


def bernstein(P, a, b):
    """Coefficients of (1+u)^deg P((a + b u)/(1+u)), in u, ascending."""
    dg = P.degree()
    e = sp.expand(sp.together((1 + u) ** dg * P.as_expr().subs(p, (a + b * u) / (1 + u))))
    return sp.Poly(sp.cancel(e), u).all_coeffs()[::-1]


def certify(P, a, b, depth=0, maxdepth=8):
    """Return (ok, [(a,b,depth)]) -- subdivide until every piece is one-signed."""
    co = bernstein(P, a, b)
    if all(c > 0 for c in co) or all(c < 0 for c in co):
        return True, [(a, b, depth, co)]
    if depth >= maxdepth:
        return False, [(a, b, depth, co)]
    m = (a + b) / 2
    ok1, l1 = certify(P, a, m, depth + 1, maxdepth)
    ok2, l2 = certify(P, m, b, depth + 1, maxdepth)
    return ok1 and ok2, l1 + l2


ok, pieces = certify(P3i, r, s)
assert ok, "P_(10,3) has no one-signed Bernstein certificate on [41/50,47/50]"
print("  subdivisions needed: %d piece(s)" % len(pieces))
for a, b, dep, co in pieces:
    sgn = '+' if co[0] > 0 else '-'
    print("    [%s, %s] depth %d : all coefficients %s" % (a, b, dep, sgn))
    assert all(c > 0 for c in co) or all(c < 0 for c in co)
print("  => P_(10,3) has no root in (41/50, 47/50), certified by sign of coefficients only")

# endpoints too: closed interval
for x in (r, s):
    assert P3i.eval(x) != 0
print("  P_(10,3)(41/50) = %s,  P_(10,3)(47/50) = %s" % (P3i.eval(r), P3i.eval(s)))

# ---------------------------------------------------------------- outer sign changes
print("\n(3) the two flanking roots of P_(10,3)")
for a, b in ((sp.Rational(4, 5), r), (s, sp.Rational(24, 25))):
    va, vb = P3i.eval(a), P3i.eval(b)
    assert va * vb < 0, (a, b, va, vb)
    print("  sign change on (%s, %s): %s -> %s" % (a, b, sp.sign(va), sp.sign(vb)))

print("\nALL PASS")
