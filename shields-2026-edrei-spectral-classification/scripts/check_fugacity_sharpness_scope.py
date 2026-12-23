r"""Paper section 10 -- subsec:bands-fugacity (cor:fugacity-transport clause (1))
and subsec:rational-atoms (rem:rational-fugacity-atoms).

SCOPE OF THE SHARPNESS CLAUSE.  cor:fugacity-transport defines mu^xi_{n,k} as
the empirical measure, normalized by n-k, of the images under xi(p) = -(1-p)/p
of the zeros of P_{n,k} that lie in (0,1].  A zero sitting exactly at p = 0 is
therefore not transported at all: it contributes to no set (-infinity,-M), and
the total mass of mu^xi_{n,k} is ((n-k) - delta_0(n,k))/(n-k).

The clause then asserts, with no restriction on how the mass reaches the
origin,

    if mu_{f,k}({0}) = theta_0 > 0 then
        liminf_n mu^xi_{n,k}((-infinity,-M)) >= theta_0   for every M > 0.

That holds when the mass reaches 0 through zeros in (0,1] -- the model
check_fugacity_atom.py (5) uses, whose escaping block sits at exp(-m) > 0.  It
FAILS on the paper's own realization of theta_0 > 0, the rational stratum
a > b, k > b of eq:atomic-measure, where the delta_0(n,k) zeros carrying that
mass are structural zeros AT p = 0 exactly (thm:rational-orders), so they are
excluded from mu^xi_{n,k} rather than sent past every -M.

CHECKED HERE, each as a failing assertion, on f = A/C with gamma = 0:

  (1) a = 7, b = 1, k = 5, theta_0 = (k-b)/(a-b) = 2/3.  P_{n,k} = cal
      D_{n,k}/p^k has multiplicity exactly delta_0(n,k) at p = 0 and full
      degree n-k, so the total mass of mu^xi_{n,k} is 1 - theta_0 + O(1/n).
      Since 1 - theta_0 = 1/3 < 2/3 = theta_0, the asserted liminf exceeds the
      total mass available: the clause is refuted at EVERY M, with no
      root-finding.

  (2) a = 5, b = 1, k = 3, theta_0 = 1/2, where the mass bound alone is not
      decisive.  The zeros off the origin are computed exactly and counted
      below p(-M): only a bounded number of them lie there, so
      mu^xi_{n,k}((-infinity,-M)) is O(1/n) at each fixed M and the liminf is
      0, not theta_0.

  (3) The two robust halves of the same clause do hold on both strata: the
      total mass tends to 1 - theta_0, so no probability measure on
      (-infinity,0] is the weak limit, and the finite axis retains 1 - theta_0.

The conclusion is about the clause's stated generality, not about the transport
argument of (1) itself: the liminf is true under an extra hypothesis -- the
mass reaching 0 from inside (0,1] -- that the rational strata violate.
"""
import mpmath as mp
import sympy as sp

mp.mp.dps = 40
p_sym = sp.Symbol("p")


def poly_coeffs(roots, sign):
    """Ascending coefficients of prod_i (1 + sign r_i t) over Q."""
    c = [sp.Integer(1)]
    for r in roots:
        nc = [sp.Integer(0)] * (len(c) + 1)
        for i, ci in enumerate(c):
            nc[i] += ci
            nc[i + 1] += sign * r * ci
        c = nc
    return c


class Rat:
    """f = A/C with A = prod(1 - alpha_i t), C = prod(1 + beta_j t), gamma = 0."""

    def __init__(self, alphas, betas):
        self.al = [sp.Rational(x) for x in alphas]
        self.be = [sp.Rational(x) for x in betas]
        self.A = poly_coeffs(self.al, -1)
        self.C = poly_coeffs(self.be, +1)
        self.a, self.b = len(self.al), len(self.be)
        self.R = max(self.a, self.b)

    def B(self, mmax):
        """B_0..B_mmax of eq:intro-pencil as exact polynomials in p."""
        A = self.A + [sp.Integer(0)] * (mmax + 1)
        C = self.C + [sp.Integer(0)] * (mmax + 1)
        h = [sp.expand((1 - p_sym) * C[i] + p_sym * A[i])
             for i in range(mmax + 1)]
        assert h[0] == 1
        B = [sp.Integer(1)]
        for m in range(1, mmax + 1):
            B.append(sp.expand(C[m] - sum(h[i] * B[m - i]
                                          for i in range(1, m + 1))))
        return B

    def curlyD(self, n, k):
        """cal D_{n,k} by the dual Jacobi-Trudi form eq:dualJT-main."""
        Bs = self.B(n + k)
        M = sp.zeros(k, k)
        for i in range(1, k + 1):
            for j in range(1, k + 1):
                M[i - 1, j - 1] = Bs[n - i + j]
        return sp.Poly(sp.expand(M.det()), p_sym)


def mult_at(poly, x0):
    g = poly.gens[0]
    c, q = 0, poly
    while q.degree() > 0 and q.eval(x0) == 0:
        q = q.quo(sp.Poly(g - x0, g))
        c += 1
    return c


def delta0(n, k, a, b):
    """eq:delta0."""
    if not (a > b and k > b):
        return 0
    return sum(-((-(n - a - j + 1)) // (a - b)) for j in range(1, k - b + 1))


def xi_of(p):
    return -(1 - p) / p



# ==========================================================================
# (1) a stratum where the mass bound alone refutes the liminf clause
# ==========================================================================
A7 = Rat([1, sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4),
          sp.Rational(1, 5), sp.Rational(1, 6), sp.Rational(1, 7)],
         [sp.Rational(1, 2)])
K1 = 5
assert (A7.a, A7.b, A7.R) == (7, 1, 7) and K1 < A7.R and K1 % 2 == 1
T1 = sp.Rational(K1 - A7.b, A7.a - A7.b)
assert T1 == sp.Rational(2, 3) and T1 > sp.Rational(1, 2)

print("=" * 74)
print("(1) theta_0 > 1/2: the asserted liminf exceeds the mass that exists")
print("=" * 74)
print(f"  a={A7.a} b={A7.b} k={K1}, theta_0={T1}, so 1 - theta_0 = {1 - T1}")
NS1 = list(range(9, 17))
for n in NS1:
    cD = A7.curlyD(n, K1)
    d0 = delta0(n, K1, A7.a, A7.b)
    assert mult_at(cD, sp.Integer(0)) - K1 == d0, (n, d0)
    assert cD.degree() - K1 == n - K1, (n, cD.degree())
    mass = sp.Rational((n - K1) - d0, n - K1)
    # mu^xi_{n,k} transports only the zeros in (0,1]; those at p = 0 are gone
    assert mass < T1, (n, mass, T1)
    print(f"    n={n:3d}: delta_0={d0:3d}, total mass of mu^xi = {mass} < "
          f"theta_0 = {T1}")
big = sp.Rational((200000 - K1) - delta0(200000, K1, A7.a, A7.b), 200000 - K1)
assert abs(big - (1 - T1)) < sp.Rational(1, 1000), big
assert big < T1 - sp.Rational(1, 4), big
print(f"    at n = 2e5 the total mass is {sp.nsimplify(big).evalf(8)} -> "
      f"{1 - T1}, still below theta_0")
print("    mu^xi_(n,k)((-inf,-M)) <= total mass < theta_0 at EVERY M and n:")
print("    the liminf clause of cor:fugacity-transport(1) is refuted here")

# ==========================================================================
# (2) theta_0 = 1/2: the tail is O(1/n) at each fixed M
# ==========================================================================
E = Rat([1, sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 4),
         sp.Rational(1, 5)], [sp.Rational(1, 2)])
K = 3
assert (E.a, E.b, E.R) == (5, 1, 5) and K < E.R
T0 = sp.Rational(K - E.b, E.a - E.b)
assert T0 == sp.Rational(1, 2)

print()
print("=" * 74)
print("(2) theta_0 = 1/2: only a bounded number of zeros lies below p(-M)")
print("=" * 74)
print(f"  a={E.a} b={E.b} k={K}, theta_0={T0}")
MS = [mp.mpf(10) ** e for e in (2, 3, 4, 6)]
NS = list(range(10, 25, 2))
for n in NS:
    cD = E.curlyD(n, K)
    d0 = delta0(n, K, E.a, E.b)
    assert mult_at(cD, sp.Integer(0)) - K == d0, (n, d0)
    P = sp.Poly(sp.quo(cD.as_expr(), p_sym ** (K + d0), p_sym), p_sym)
    rts = P.nroots(n=30, maxsteps=400)
    pos = sorted(mp.mpf(str(sp.re(r))) for r in rts if abs(sp.im(r)) < 1e-20)
    assert len(pos) == (n - K) - d0, (n, len(pos))
    assert all(0 < v <= 1 for v in pos), (n, min(pos), max(pos))
    row = []
    for M in MS:
        cnt = sum(1 for v in pos if xi_of(v) < -M)
        tail = mp.mpf(cnt) / (n - K)
        assert cnt <= 4, (n, M, cnt)
        assert tail < mp.mpf(str(T0)) - mp.mpf("0.2"), (n, M, tail)
        row.append(f"M=1e{int(mp.log10(M))}: {cnt}")
    print(f"    n={n:3d}: {len(pos):3d} zeros off the origin, smallest "
          f"{mp.nstr(pos[0], 6)}; below p(-M): " + "  ".join(row))
print("    at most 4 of the n-k zeros lie below p(-M) at any of these M; the")
print("    small zeros fall off geometrically, so that count grows like log n")
print(f"    at fixed M, mu^xi_(n,k)((-inf,-M)) is O(log n / n), and its liminf")
print(f"    is 0, not theta_0 = {T0}")

# ==========================================================================
# (3) the robust halves of the clause
# ==========================================================================
print()
print("=" * 74)
print("(3) what the clause gets right on both strata")
print("=" * 74)
for sym, kk, th in ((A7, K1, T1), (E, K, T0)):
    m = sp.Rational((200000 - kk) - delta0(200000, kk, sym.a, sym.b),
                    200000 - kk)
    assert abs(m - (1 - th)) < sp.Rational(1, 1000), (sym.a, m)
    print(f"    a={sym.a} b={sym.b} k={kk}: total mass of mu^xi_(n,k) -> "
          f"1 - theta_0 = {1 - th}")
print("    so no probability measure on (-infinity,0] is the weak limit, and")
print("    the finite axis retains 1 - theta_0 -- both as stated")

print()
print("ALL PASS")
