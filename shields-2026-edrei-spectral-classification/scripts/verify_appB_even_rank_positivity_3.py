r"""Paper appendix B (Rational endpoint-order combinatorics) -- app:rational-combinatorics.

prop:app-even-positive, checked along the two routes a formalization can take,
rather than through a Sturm root count of the finished polynomial.

The proposition says cD_{n,m}(p) > 0 on (0,1) for even m <= R and n >= m.  The
Laplace expansion eq:app-Laplace makes every term nonnegative at even m, so all
that is needed is ONE strictly positive amplitude.  Two disjoint supplies:

  Route A, m <= a.  The amplitude at C = empty is the full-window Toeplitz minor
  Delta_{n,m} = det[d_{m+j-i}], and thm:hook on the full window (an n x m
  rectangle holds no (b+1) x (a+1) block when m <= a) makes it strictly
  positive.  No constraint relating b to a.

  Route B, a < m <= b.  Here Delta_{n,m} = 0 for n > b by eq:hook-criterion, so
  route A is unavailable.  eq:D-duality carries the question to the dual symbol,
  whose numerator degree is b >= m, and at EVEN m the duality constant
  (-1)^{m(n+1)} is +1:

      (1-p)^m cD^f_{n,m}(p) = p^m cD^{f-dual}_{n,m}(1-p).

What is asserted here, per configuration:

  (1) all amplitudes of eq:app-Laplace are >= 0 at even m;
  (2) the Laplace expansion reproduces cD_{n,m} exactly;
  (3) Delta_{n,m} > 0 exactly when m <= a or n <= b (eq:hook-criterion);
  (4) the cleared duality identity above, at even m with constant +1;
  (5) cD_{n,m} > 0 on (0,1), by an exact Sturm count plus one sample.

(3) with a < m is the load-bearing negative: it exhibits configurations where
cD_{n,m} > 0 on (0,1) while the hook minor vanishes identically, so
"prop:app-even-positive reduces to Delta_{n,m} != 0" is false as a necessary
condition, not merely unproved.  sympy exact rationals throughout.
"""
import itertools
import sympy as sp

p, x, u = sp.symbols('p x u')
H = sp.Rational


def dlist(al, be, N):
    """Taylor coefficients d_j of D(z) = prod(1+alpha z)/prod(1-beta z)."""
    Dz = sp.prod([(1 + a * x) for a in al]) / sp.prod([(1 - b * x) for b in be])
    P = sp.Poly(sp.expand(sp.series(Dz, x, 0, N + 1).removeO()), x)
    return [sp.expand(P.coeff_monomial(x ** i)) for i in range(N + 1)]


def dd(dl, i):
    return dl[i] if 0 <= i < len(dl) else sp.Integer(0)


def candD(dl, n, k, var=p):
    """eq:candD: det of the n x n matrix with 1 on the shift diagonal and
    p*d_{k+j-i} above it."""
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = k + j - i
            if idx == 0:
                M[i, j] = sp.Integer(1)
            elif idx > 0:
                M[i, j] = var * dd(dl, idx)
    return sp.expand(M.det())


def hookMinor(dl, n, k):
    """Delta_{n,k} = det[d_{k+j-i}]_{i,j<n} of eq:hook-criterion."""
    return sp.expand(sp.Matrix(n, n, lambda i, j: dd(dl, k + j - i)).det())


def symbolWindow(dl, n, k):
    """The window whose minors are the amplitudes: entry (i,j) is d_{k+i-j},
    zero where the index is negative.  Rows indexed by the selection s."""
    return sp.Matrix(n, n, lambda i, j: dd(dl, k + i - j) if k + i - j >= 0 else sp.Integer(0))


def shiftPow(n, k):
    """The shift factor: 1 exactly on the entries (i, i+k)."""
    return sp.Matrix(n, n, lambda i, j: sp.Integer(1) if j == i + k else sp.Integer(0))


def minor(M, rows, cols):
    """Minor on increasing index lists; 0 when the two sides differ in size."""
    if len(rows) != len(cols):
        return sp.Integer(0)
    if not rows:
        return sp.Integer(1)
    return sp.expand(M[list(rows), list(cols)].det())


def laplace_terms(dl, n, k):
    """eq:app-Laplace: cD_{n,k} = det(p*W + (1-p)*S) expanded over pairs (s,t)
    of equal size, the term at (s,t) being

        p^{|s|} (1-p)^{n-|s|} * (-1)^{sum(s)+sum(t)} * minor(W)_{s,t} * minor(S)_{s^c,t^c}.

    The amplitude of the appendix is the unsigned product
    minor(W)_{s,t} * minor(S)_{s^c,t^c}; at even k the sign in front of it is +1,
    which is the collapse the proposition rests on.  Returned as
    (s, t, amplitude, sign)."""
    W = symbolWindow(dl, n, k)
    S = shiftPow(n, k)
    idx = list(range(n))
    out = []
    for r in range(n + 1):
        for s in itertools.combinations(idx, r):
            sc = tuple(i for i in idx if i not in s)
            for t in itertools.combinations(idx, r):
                tc = tuple(i for i in idx if i not in t)
                a1 = minor(W, s, t)
                if a1 == 0:
                    continue
                a2 = minor(S, sc, tc)
                if a2 == 0:
                    continue
                sign = (-1) ** (sum(s) + sum(t))
                out.append((s, t, sp.expand(a1 * a2), sign))
    return out


CASES = [
    # (alphas, betas, tag).  R = max(a, b).
    ([1, 2, 3], [H(1, 2), H(1, 3)], "a=3,b=2,R=3"),          # b < a
    ([1, 2, 3], [H(1, 2), H(1, 3), 1], "a=b=3,R=3"),         # a = b
    ([1], [H(1, 2), H(1, 3), H(1, 5), H(1, 7)], "a=1,b=4,R=4"),  # a < b, route B bites
    ([H(3, 2), 2], [1, H(1, 3), H(1, 4), H(1, 6)], "a=2,b=4,R=4"),
]

tested = 0
saw_routeB = 0
saw_vanishing_hook = 0

for al, be, tag in CASES:
    a, b = len(al), len(be)
    R = max(a, b)
    N = 16
    dl = dlist(al, be, N)
    # the dual symbol of eq:D-duality exchanges the two alphabets
    dld = dlist(be, al, N)
    print(f"\n-- {tag} --")
    for m in [0, 2, 4]:
        if m > R:
            continue
        for n in [5, 6]:
            if n < m:
                continue
            D = candD(dl, n, m)
            assert D != 0, (tag, m, n, "cD vanished at m <= R")

            # (1) + (2): at even m every sign collapses to +1, every amplitude is
            # nonnegative, and the expansion reproduces cD exactly.
            terms = laplace_terms(dl, n, m)
            rebuilt = sp.Integer(0)
            for s, t, amp, sign in terms:
                assert sign == 1, (tag, m, n, s, t, "sign did not collapse at even m")
                assert sp.simplify(amp) >= 0, (tag, m, n, s, t, amp)
                rebuilt += p ** len(s) * (1 - p) ** (n - len(s)) * amp
            assert sp.expand(rebuilt - D) == 0, (tag, m, n, "Laplace expansion mismatch")

            # (3) eq:hook-criterion, both directions.
            Delta = hookMinor(dl, n, m)
            if m <= a or n <= b:
                assert Delta > 0, (tag, m, n, "hook minor not positive where it must be", Delta)
            else:
                assert Delta == 0, (tag, m, n, "hook minor not vanishing above the hook", Delta)
                saw_vanishing_hook += 1

            # The amplitude route A uses: C = empty, i.e. the full-window minor.
            # It is the hook minor, and it is exactly the term of top p-degree.
            full = [amp for s, t, amp, _ in terms if len(s) == n]
            assert len(full) <= 1, (tag, m, n, "the full selection is not unique")
            if Delta == 0:
                assert full == [], (tag, m, n, "C = empty carries an amplitude but Delta = 0")
            else:
                assert len(full) == 1, (tag, m, n, "route A has no C = empty amplitude")
                assert sp.expand(full[0] - Delta) == 0, (tag, m, n,
                                                        "C = empty amplitude is not Delta")

            # (4) eq:D-duality in cleared form, with the even-rank constant +1.
            Dd = candD(dld, n, m, var=u)
            lhs = sp.expand((1 - p) ** m * D)
            rhs = sp.expand((p ** m * Dd).subs(u, 1 - p))
            assert sp.expand(lhs - rhs) == 0, (tag, m, n, "cleared duality identity failed")

            # (5) positivity on the open interval: strip the structural endpoint
            # factors of eq:app-full-factor, count roots exactly, sample once.
            Pp = sp.Poly(D, p)
            res, e0, e1 = Pp, 0, 0
            while res.eval(H(0)) == 0:
                res = res.quo(sp.Poly(p, p)); e0 += 1
            while res.eval(H(1)) == 0:
                res = res.quo(sp.Poly(1 - p, p)); e1 += 1
            nin = sp.polys.polytools.count_roots(res, H(0), H(1))
            assert nin == 0, (tag, m, n, f"{nin} residual roots in [0,1]")
            assert res.eval(H(1, 2)) > 0, (tag, m, n, res.eval(H(1, 2)))
            for j in range(1, 13):
                assert Pp.eval(H(j, 13)) > 0, (tag, m, n, j)

            route = "A (m <= a)" if m <= a else "B (a < m <= b, via the dual)"
            if m > a:
                saw_routeB += 1
            tested += 1
            print(f"   m={m},n={n}: {len(terms)} nonzero amplitudes, all >= 0; "
                  f"Delta_{{{n},{m}}}={'>0' if Delta > 0 else '=0'}; "
                  f"structural p^{e0}(1-p)^{e1}; roots in [0,1]={nin}; route {route}  OK")

# eq:hook-criterion on its own, at every rank and both parities.  The amplitude
# route A rests on Delta_{n,m} > 0 for m <= a with no parity hypothesis and no
# relation between a and b, so the odd ranks are checked here too.
print("\n-- eq:hook-criterion, both parities --")
hook_rows = 0
for al, be, tag in CASES:
    a, b = len(al), len(be)
    dl = dlist(al, be, 16)
    for m in range(0, 6):
        for n in [1, 2, 5, 6]:
            Delta = hookMinor(dl, n, m)
            if m <= a or n <= b:
                assert Delta > 0, (tag, m, n, "hook minor not positive where m <= a or n <= b")
            else:
                assert Delta == 0, (tag, m, n, "hook minor not vanishing above the hook")
            hook_rows += 1
    print(f"   {tag}: eq:hook-criterion holds at every (n,m) checked")
assert hook_rows > 0

assert tested > 0, "no configuration was exercised"
assert saw_routeB > 0, "no a < m <= b configuration was reached, so route B is untested"
assert saw_vanishing_hook > 0, (
    "no configuration with a vanishing hook minor was reached, so the claim that "
    "prop:app-even-positive does not need Delta_{n,m} != 0 is untested")

print(f"\nprop:app-even-positive holds in all {tested} configurations.")
print(f"{saw_routeB} of them have a < m <= b, where route A is unavailable and the "
      f"duality route supplies the positive amplitude.")
print(f"{saw_vanishing_hook} of them have Delta_{{n,m}} = 0 while cD_{{n,m}} > 0 on (0,1): "
      f"even-rank positivity does NOT require a nonzero hook minor.")
print()
print("ALL CHECKS PASSED")
