r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

prop:app-residual-degree, for odd k < R: cD_{n,k} has total degree n, and after
the factorization eq:app-full-factor,

    cD_{n,k}(p) = p^{k+delta0(n,k)} (1-p)^{delta1(n,k)} cDhat_{n,k}(p),

the residual has degree exactly

    m_{n,k} = n - k - delta0(n,k) - delta1(n,k),

with increment m_{n+1,k} - m_{n,k} in {0,1} -- the increment being zero exactly
when one endpoint multiplicity increases at that step.

Five things are checked, since that is five separate claims:

  (1) deg cD_{n,k} = n;
  (2) the endpoint exponents actually stripped from the determinant equal
      k + delta0 and delta1 as eq:delta0 / eq:delta1 compute them, and the
      residual degree equals m_{n,k}.  This is the identity, tested against real
      determinants rather than assumed;
  (3) the increment lies in {0,1} on the determinants, and the ledger balances
      exactly:
          1 = (m_{n+1,k} - m_{n,k}) + (delta0 increment) + (delta1 increment),
      so a degree not gained by the residual is a degree gained by an endpoint;
  (4) the same increment claim on an arithmetic sweep far past the range a
      determinant reaches, together with the proof's own mechanism -- the
      delta0 increment is the number of j in {1,...,s} with r | (n-a-j+1),
      s = k-b and r = a-b -- and that count is at most one precisely because
      s < r, i.e. because k < a;
  (5) that k < R is load-bearing and not decoration: past it the count exceeds
      one and the increment leaves {0,1}, which is exhibited rather than
      assumed.

The hypothesis "k odd" is a hypothesis of the proposition but not of the
identity: the parity is what thm:rational-sturm needs downstream.  The even and
k = R ranks are therefore measured too and reported separately, so the range
over which eq:app-residual-degree actually holds is on the record rather than
inferred.

cD_{n,k} is rebuilt from eq:candD out of the Taylor coefficients d_j of
D(z) = prod(1 + alpha_i z) / prod(1 - beta_j z), the same construction
verify_appB_endpoint_orders.py and verify_appB_even_rank_positivity.py use.
The shapes cover a > b, a < b, a = b and b = 0; the last is the pure-polynomial
stratum of cor:app-pure-polynomial, which neither even-rank positivity script
carries, so prop:app-even-positive is re-checked there too.

sympy exact rationals; the ceilings are integer arithmetic, since the ceiling
sum is part of the statement under test and must not route through float.
"""
import sympy as sp

p, x = sp.symbols('p x')
H = sp.Rational


def ceil_div_int(num, den):
    """Ceiling of num/den over the integers, num of either sign, den > 0."""
    assert den > 0
    return -((-num) // den)


def dlist(al, be, N):
    """Taylor coefficients d_0..d_N of prod(1+alpha z)/prod(1-beta z)."""
    Dz = sp.prod([(1 + a * x) for a in al]) / sp.prod([(1 - b * x) for b in be])
    P = sp.Poly(sp.expand(sp.series(Dz, x, 0, N + 1).removeO()), x)
    return [sp.expand(P.coeff_monomial(x ** i)) for i in range(N + 1)]


def cD(dl, n, k):
    """eq:candD: the n x n staircase determinant with entries 1 or p*d_j."""
    def dd(i):
        return dl[i] if 0 <= i < len(dl) else sp.Integer(0)
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            if idx == 0:
                M[i, j] = sp.Integer(1)
            elif idx > 0:
                M[i, j] = p * dd(idx)
    return sp.expand(M.det())


def delta0(n, k, a, b):
    """eq:delta0.  Integer ceilings: the arguments n-a-j+1 go negative."""
    if not (b < a and b < k):
        return 0
    return sum(ceil_div_int(n - a - j + 1, a - b) for j in range(1, k - b + 1))


def delta1(n, k, a, b):
    """eq:delta1, the mirror of eq:delta0 with a and b exchanged."""
    return delta0(n, k, b, a)


def m_res(n, k, a, b):
    """m_{n,k} of eq:app-residual-degree."""
    return n - k - delta0(n, k, a, b) - delta1(n, k, a, b)


def strip(poly_p):
    """Divide out the endpoint factors, returning (e0, e1, residual)."""
    res = sp.Poly(poly_p, p)
    e0 = 0
    while res.eval(H(0)) == 0:
        res = res.quo(sp.Poly(p, p))
        e0 += 1
    e1 = 0
    while res.eval(H(1)) == 0:
        res = res.quo(sp.Poly(1 - p, p))
        e1 += 1
    return e0, e1, res


cases = [([1, 2, 3], [H(1, 2), H(1, 3)], 3, 2, "a=3,b=2  (a>b)"),
         ([1, 2], [H(1, 2), H(1, 3), 1], 2, 3, "a=2,b=3  (a<b)"),
         ([1, 2, 3], [H(1, 2), H(1, 3), 1], 3, 3, "a=b=3"),
         ([1, 2, 3, 4, 5], [H(1, 2), H(1, 3)], 5, 2, "a=5,b=2  (a>b, R=5)"),
         ([1, 2, 3], [], 3, 0, "a=3,b=0  (pure polynomial)"),
         ([H(3, 2), 2], [], 2, 0, "a=2,b=0  (pure polynomial)")]

NMAX = 8

# ---------------------------------------------------------------------------
# (1)+(2)+(3): the factorization and its increment, on real determinants.
# ---------------------------------------------------------------------------

print("(1)+(2)+(3) eq:app-full-factor and eq:app-residual-degree on determinants")
in_range = 0
out_range = []          # (tag, k, n, what failed) for k outside the hypothesis
out_range_ok = 0
saw_zero_incr = False

for al, be, a, b, tag in cases:
    R = max(a, b)
    dl = dlist(al, be, 2 * NMAX + 8)
    print(f"\n-- {tag}, R={R} --")
    resid = {}
    for k in range(0, R + 1):
        for n in range(max(k, 1), NMAX + 1):
            paper = (k % 2 == 1) and k < R      # the stated hypothesis
            D = cD(dl, n, k)
            assert D != 0, (tag, k, n, "cD vanished at k <= R")
            e0, e1, res = strip(D)
            d0, d1 = delta0(n, k, a, b), delta1(n, k, a, b)
            resid[(k, n)] = res.degree()
            checks = [(sp.Poly(D, p).degree() == n, "deg cD = n"),
                      (e0 == k + d0, f"p-order {e0} vs {k + d0}"),
                      (e1 == d1, f"(1-p)-order {e1} vs {d1}"),
                      (res.degree() == m_res(n, k, a, b),
                       f"residual degree {res.degree()} vs {m_res(n, k, a, b)}")]
            bad = [msg for ok, msg in checks if not ok]
            if paper:
                assert not bad, (tag, k, n, bad)
                in_range += 1
            elif bad:
                out_range.append((tag, k, n, bad[0]))
            else:
                out_range_ok += 1
    # (3) the increment, from the same residual degrees.
    for k in range(0, R + 1):
        for n in range(max(k, 1), NMAX):
            if not ((k % 2 == 1) and k < R):
                continue
            inc = resid[(k, n + 1)] - resid[(k, n)]
            di0 = delta0(n + 1, k, a, b) - delta0(n, k, a, b)
            di1 = delta1(n + 1, k, a, b) - delta1(n, k, a, b)
            assert inc in (0, 1), (tag, k, n, "residual degree jump", inc)
            assert inc + di0 + di1 == 1, (tag, k, n, inc, di0, di1)
            if inc == 0:
                saw_zero_incr = True
    odd_ks = [k for k in range(1, R) if k % 2 == 1]
    print(f"   odd k in {odd_ks}, n = k..{NMAX}: deg cD = n, "
          f"e0 = k+delta0, e1 = delta1, deg residual = m_(n,k), "
          f"increment in (0,1) with the ledger balanced  OK")

assert in_range > 0
print(f"\n   eq:app-residual-degree verified on {in_range} (symbol, k, n) cells "
      f"inside the hypothesis odd k < R: OK")
assert saw_zero_incr, \
    "no cell inside the hypothesis lost a degree; the increment claim is untested"
print("   the increment 0 is realized, so the {0,1} claim is not vacuous: OK")

# Reported, not asserted: the ranks the proposition does not speak for.
print(f"\n   outside the hypothesis (even k, k = 0, or k = R): "
      f"{out_range_ok} cells satisfy eq:app-residual-degree anyway, "
      f"{len(out_range)} do not.  Grouped by (symbol, k):")
groups = {}
for tag, k, n, msg in out_range:
    groups.setdefault((tag, k), []).append(n)
for (tag, k), ns in sorted(groups.items(), key=lambda kv: (kv[0][0], kv[0][1])):
    print(f"     {tag}, k={k}: fails at n in {ns}")
print("   These lie outside prop:app-residual-degree and are not asserted.")
print("   k = 0 gives cD = 1 identically, so deg cD = n fails there by design;")
print("   at k = R, cor:app-terminal-cases replaces eq:app-residual-degree.")


# ---------------------------------------------------------------------------
# (4): the arithmetic sweep, over a range no determinant reaches.
# ---------------------------------------------------------------------------

print("\n(4) the arithmetic sweep on eq:delta0 / eq:delta1, odd k < R")
sweep = 0
saw_zero = saw_one = False
for a in range(0, 8):
    for b in range(0, 8):
        R = max(a, b)
        for k in range(1, R, 2):
            for n in range(max(k, a, b), 80):
                inc = m_res(n + 1, k, a, b) - m_res(n, k, a, b)
                di0 = delta0(n + 1, k, a, b) - delta0(n, k, a, b)
                di1 = delta1(n + 1, k, a, b) - delta1(n, k, a, b)
                assert inc in (0, 1), (a, b, k, n, "increment", inc)
                assert inc + di0 + di1 == 1, (a, b, k, n, inc, di0, di1)
                assert di0 >= 0 and di1 >= 0, (a, b, k, n, di0, di1)
                assert not (di0 > 0 and di1 > 0), \
                    (a, b, k, n, "both endpoints grew", di0, di1)
                # the proof's mechanism: the delta0 increment counts the
                # j in {1,...,k-b} with (a-b) | (n-a-j+1), and that is 0 or 1
                # exactly because k-b < a-b.
                if b < a and b < k:
                    hits = [j for j in range(1, k - b + 1)
                            if (n - a - j + 1) % (a - b) == 0]
                    assert di0 == len(hits), (a, b, k, n, di0, hits)
                    assert len(hits) <= 1, (a, b, k, n, "s < r violated", hits)
                if a < b and a < k:
                    hits = [j for j in range(1, k - a + 1)
                            if (n - b - j + 1) % (b - a) == 0]
                    assert di1 == len(hits), (a, b, k, n, di1, hits)
                    assert len(hits) <= 1, (a, b, k, n, "s < r violated", hits)
                if inc == 0:
                    saw_zero = True
                else:
                    saw_one = True
                sweep += 1
assert saw_zero and saw_one, (saw_zero, saw_one)
print(f"   {sweep} (a,b,k,n) cells, a,b <= 7, odd k < R, n < 80: OK")
print("   both increments realized; delta0 and delta1 never grow together: OK")

# The claim survives dropping "odd" and relaxing k < R to k <= R, which is the
# form the Lean statement takes: the packing hypothesis is s <= r, not s < r.
relaxed = 0
for a in range(0, 8):
    for b in range(0, 8):
        for k in range(0, max(a, b) + 1):
            for n in range(max(k, a, b), 80):
                inc = m_res(n + 1, k, a, b) - m_res(n, k, a, b)
                assert inc in (0, 1), (a, b, k, n, "relaxed increment", inc)
                relaxed += 1
print(f"   the increment stays in (0,1) on the wider range k <= R "
      f"(any parity), {relaxed} cells: OK")


# ---------------------------------------------------------------------------
# (5): k > R, where the packing hypothesis fails.
# ---------------------------------------------------------------------------

print("\n(5) k > R, where s <= r fails")
escapes = []
for a in range(1, 8):
    for b in range(0, a):
        for k in range(a + 1, a + 9):
            for n in range(max(k, a), 80):
                inc = m_res(n + 1, k, a, b) - m_res(n, k, a, b)
                if inc not in (0, 1):
                    escapes.append((a, b, k, n, inc))
assert escapes, "k > R produced no escape; the hypothesis would be decoration"
ea, eb, ek, en, einc = escapes[0]
print(f"   first escape: a={ea}, b={eb}, k={ek} (> R={max(ea, eb)}), n={en}, "
      f"increment {einc} not in (0,1)")
print(f"   {len(escapes)} escaping cells: the bound k <= R is necessary, "
      f"not decorative  OK")


# ---------------------------------------------------------------------------
# prop:app-even-positive on the pure-polynomial stratum b = 0.
# ---------------------------------------------------------------------------

print("\nprop:app-even-positive at b = 0 (a stratum the R=3 / R=5 files omit)")
even_tested = 0
for al, be, a, b, tag in cases:
    if b != 0:
        continue
    R = a
    dl = dlist(al, be, 2 * NMAX + 8)
    for m in [mm for mm in range(2, R + 1) if mm % 2 == 0]:
        for n in range(m, m + 4):
            D = cD(dl, n, m)
            assert D != 0, (tag, m, n)
            e0, e1, res = strip(D)
            # exact: no residual root in the closed [0,1] plus one positive
            # value is a proof of positivity on the open interval, which a grid
            # of samples would not be.
            nin = sp.polys.polytools.count_roots(res, H(0), H(1))
            assert nin == 0, (tag, m, n, f"{nin} residual roots in [0,1]")
            assert res.eval(H(1, 2)) > 0, (tag, m, n)
            assert all(sp.Poly(D, p).eval(H(j, 13)) > 0 for j in range(1, 13))
            even_tested += 1
            print(f"   {tag}, m={m}, n={n}: p^{e0}(1-p)^{e1} stripped, "
                  f"residual roots in [0,1]={nin}, cD > 0 on (0,1)  OK")
assert even_tested > 0, "no even rank m <= R was exercised at b = 0"
print(f"   prop:app-even-positive holds at b = 0 in {even_tested} "
      f"configurations: OK")

print()
print("ALL CHECKS PASSED")
