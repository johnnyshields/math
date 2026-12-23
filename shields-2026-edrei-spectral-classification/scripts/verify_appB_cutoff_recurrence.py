r"""Paper appendix B (Rational endpoint-order combinatorics) -- prop:app-cutoff,
and section 10 -- eq:rational-cutoff, thm:terminal-rank.

The elementary route to the cutoff, in the shape a determinant-algebra
formalization can consume.  prop:app-cutoff argues through the supersymmetric
hook of s_{(n^k)}(X_p | beta), which needs supersymmetric Schur functions.  The
route checked here needs only one linear recurrence:

    C_+(z) = prod_j (1 - beta_j z)  has degree b and constant term 1, and
    D(z) C_+(z) = A_+(z) = prod_i (1 + alpha_i z)  has degree a, so

        sum_{r=0}^{b} cc_r d_{m-r} = 0     for every m > a,   cc_r = (-1)^r [t^r]C,

    and since c_0(p) = 1 with c_m(p) = p d_m for m >= 1,

        sum_{r=0}^{b} cc_r c_{m-r}(p) = 0  for every m > R = max(a,b).

    The threshold moves from a to R because the lift needs m - r >= 1 for every
    r <= b, i.e. m > b as well.  A window of n > b consecutive rows of
    [c_{k+j-i}] with k > R then has its first b+1 rows linearly dependent, so
    cD_{n,k} = 0.  That is eq:rational-cutoff's vanishing half.

Checked here, all exactly over Q:

  (A) cD_{n,k} in the eq:candD form (n x n, coefficients c) equals the
      eq:dualJT-main form (k x k, coefficients B of F_p = C/H_p).
  (B) cD_{n,k}(1) = Delta_{n,k}, symbolically with free d_m and on the symbols.
  (C) the d-recurrence above, valid from m > a.
  (D) the lifted c-recurrence, valid from m > R -- and FAILING at some
      a < m <= R whenever a < b, so the shift of threshold is load bearing and
      not a free weakening.
  (E) the full iff  cD_{n,k} == 0  <==>  k > R and n > b  over five shapes
      (a>b, a<b, a=b, b=0, a=0), sweeping the corners k=R, n=k, n<k, n<=b.
  (F) the b = 0 anchor: the eq:dualJT-main matrix at n = 0 is unitriangular, so
      cD_{0,R} = 1 with no resultant evaluation, and eq:terminal-general then
      reads cD_{n,R}(p) = (p A_*)^n -- an unconditional witness that rank R
      survives, which is what makes R terminal rather than merely admissible.
  (G) cD_{1,k}(p) = p d_k, the n = 1 row of the iff.
  (H) sharpness of the second hypothesis: on D(z) = 1/(1-yz) (a=0, b=1, R=1)
      the minor vanishes for k > 1 and n > 1, and does NOT vanish at n = 1.

Anti-vacuity guards close each block.
"""

import sympy as sp

p, t, z = sp.symbols("p t z")


# ---------------------------------------------------------------- the symbol
def dcoeffs(alphas, betas, N):
    """d_0..d_N of D(z) = prod_i (1 + alpha_i z) / prod_j (1 - beta_j z)."""
    num = sp.prod([1 + a * z for a in alphas]) if alphas else sp.Integer(1)
    den = sp.prod([1 - b * z for b in betas]) if betas else sp.Integer(1)
    ser = sp.series(num / den, z, 0, N + 1).removeO()
    poly = sp.Poly(sp.expand(ser), z)
    return [sp.nsimplify(poly.coeff_monomial(z**m)) for m in range(N + 1)]


def dext(ds, m):
    """The paper's extension d_m = 0 for m < 0; Lean's `coeffExt`."""
    if m < 0 or m >= len(ds):
        return sp.Integer(0)
    return ds[m]


def ccoeff(ds, m):
    """eq:candD -- c_0(p) = 1, c_m(p) = p d_m for m >= 1; Lean's `candCoeff`."""
    if m < 0:
        return sp.Integer(0)
    if m == 0:
        return sp.Integer(1)
    return p * dext(ds, m)


def candMinor(ds, k, n):
    """eq:candD -- cD_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}."""
    if n == 0:
        return sp.Integer(1)
    return sp.expand(sp.Matrix(n, n, lambda i, j: ccoeff(ds, k + j - i)).det())


def Delta(ds, n, k):
    """eq:hook-criterion -- Delta_{n,k} = det[d_{k+j-i}]_{i,j=0}^{n-1}."""
    if n == 0:
        return sp.Integer(1)
    return sp.expand(sp.Matrix(n, n, lambda i, j: dext(ds, k + j - i)).det())


def Bcoeffs(alphas, betas, N):
    """B_0..B_N of F_p(t) = C(t)/H_p(t), H_p = (1-p)C + pA, of eq:Hp."""
    A = sp.prod([1 - a * t for a in alphas]) if alphas else sp.Integer(1)
    C = sp.prod([1 + b * t for b in betas]) if betas else sp.Integer(1)
    Hp = sp.Poly(sp.expand((1 - p) * C + p * A), t)
    Cp = sp.Poly(sp.expand(C), t)
    cc = [Cp.coeff_monomial(t**i) for i in range(N + 1)]
    hh = [Hp.coeff_monomial(t**i) for i in range(N + 1)]
    B = [sp.Integer(0)] * (N + 1)
    for m in range(N + 1):
        s = cc[m]
        for i in range(1, m + 1):
            s -= hh[i] * B[m - i]
        B[m] = sp.expand(s / hh[0])
    return B


def staircaseMinor(Bs, k, n):
    """eq:dualJT-main -- cD_{n,k}(p) = det[B_{n-i+j}(p)]_{i,j=1}^{k}."""
    if k == 0:
        return sp.Integer(1)

    def Bm(m):
        return Bs[m] if 0 <= m < len(Bs) else sp.Integer(0)

    return sp.expand(sp.Matrix(k, k, lambda i, j: Bm(n - i + j)).det())


def recCoeff(betas, r):
    """cc_r = (-1)^r [t^r]C(t) = (-1)^r e_r(beta), the recurrence of C_+(z)."""
    C = sp.Poly(sp.expand(sp.prod([1 + b * t for b in betas]) if betas
                          else sp.Integer(1)), t)
    return sp.expand((-1) ** r * C.coeff_monomial(t**r))


# five shapes; every one has gamma = 0 and finite a, b
CASES = [
    ("a>b", [sp.Integer(2), sp.Integer(5)], [sp.Integer(3)]),
    ("a<b", [sp.Integer(2)], [sp.Integer(3), sp.Integer(5), sp.Integer(7)]),
    ("a=b", [sp.Integer(2), sp.Integer(5)], [sp.Integer(3), sp.Integer(7)]),
    ("b=0", [sp.Integer(2), sp.Integer(3), sp.Integer(5)], []),
    ("a=0", [], [sp.Integer(3), sp.Integer(5)]),
]

BAR = "=" * 76


# ------------------------------------------------ (A) the two forms agree
print(BAR)
print("(A) eq:candD (n x n in c) equals eq:dualJT-main (k x k in B)")
print(BAR)
checked = 0
for name, al, be in CASES:
    a, b = len(al), len(be)
    R = max(a, b)
    ds = dcoeffs(al, be, 2 * (R + 4) + 2)
    Bs = Bcoeffs(al, be, 2 * (R + 4) + 2)
    for n in range(1, R + 4):
        for k in range(1, R + 4):
            lhs = candMinor(ds, k, n)
            rhs = staircaseMinor(Bs, k, n)
            assert sp.simplify(lhs - rhs) == 0, (name, n, k, lhs, rhs)
            checked += 1
    print(f"   {name:>4}  a={a} b={b} R={R}: the two forms agree on every "
          f"(n,k) with 1 <= n,k <= {R + 3}")
assert checked >= 100, checked
print(f"[ok] {checked} configurations, exact over Q\n")


# ------------------------------------------------ (B) cD_{n,k}(1) = Delta_{n,k}
print(BAR)
print("(B) cD_{n,k}(1) = Delta_{n,k}")
print(BAR)
checked = 0
for n in range(1, 6):
    for k in range(1, 6):
        free = [sp.Integer(1)] + [sp.Symbol(f"d{m}") for m in range(1, n + k + 2)]
        diff = sp.expand(candMinor(free, k, n).subs(p, 1) - Delta(free, n, k))
        assert diff == 0, (n, k, diff)
        checked += 1
print(f"[ok] symbolic with free d_m: identity exact in {checked} configurations")
concrete = 0
for name, al, be in CASES:
    R = max(len(al), len(be))
    ds = dcoeffs(al, be, 2 * (R + 4) + 2)
    for n in range(1, R + 4):
        for k in range(1, R + 4):
            assert candMinor(ds, k, n).subs(p, 1) == Delta(ds, n, k), (name, n, k)
            concrete += 1
print(f"[ok] and on the five symbols: {concrete} configurations\n")


# ------------------------------------------------ (C) the d-recurrence
print(BAR)
print("(C) sum_{r=0}^{b} cc_r d_{m-r} = 0 for m > a,   cc_r = (-1)^r [t^r]C")
print(BAR)
checked = 0
for name, al, be in CASES:
    a, b = len(al), len(be)
    R = max(a, b)
    ds = dcoeffs(al, be, 4 * R + 12)
    cc = [recCoeff(be, r) for r in range(b + 1)]
    assert cc[0] == 1, (name, cc[0])
    for m in range(a + 1, 3 * R + 8):
        s = sp.expand(sum(cc[r] * dext(ds, m - r) for r in range(b + 1)))
        assert s == 0, (name, m, s)
        checked += 1
    # and it FAILS at m = a when a >= 1, so "m > a" is not slack
    if a >= 1:
        s = sp.expand(sum(cc[r] * dext(ds, a - r) for r in range(b + 1)))
        assert s != 0, (name, "m = a should not satisfy the recurrence")
    print(f"   {name:>4}  a={a} b={b}: cc = {cc}; recurrence holds for every "
          f"m in [{a + 1}, {3 * R + 7}]" + (f", fails at m = {a}" if a >= 1 else ""))
assert checked >= 50, checked
print(f"[ok] {checked} indices\n")


# ------------------------------------------------ (D) the lifted c-recurrence
print(BAR)
print("(D) sum_{r=0}^{b} cc_r c_{m-r}(p) = 0 for m > R -- and the threshold R")
print(BAR)
checked = 0
lifted_failures = 0
for name, al, be in CASES:
    a, b = len(al), len(be)
    R = max(a, b)
    ds = dcoeffs(al, be, 4 * R + 12)
    cc = [recCoeff(be, r) for r in range(b + 1)]
    for m in range(R + 1, 3 * R + 8):
        s = sp.expand(sum(cc[r] * ccoeff(ds, m - r) for r in range(b + 1)))
        assert s == 0, (name, m, s)
        checked += 1
    # where a < b the window a < m <= R = b is exactly where the d-recurrence
    # holds but the lift does not: some index m - r hits 0, where c_0 = 1
    # rather than p*d_0 = p, and the sum picks up (1 - p) * cc_{m}.
    bad = []
    for m in range(a + 1, R + 1):
        s = sp.expand(sum(cc[r] * ccoeff(ds, m - r) for r in range(b + 1)))
        if s != 0:
            bad.append((m, sp.factor(s)))
    if a < b:
        assert bad, (name, "expected the lift to fail below m = R")
        lifted_failures += len(bad)
        shown = ", ".join(f"m={m}: {val}" for m, val in bad)
        print(f"   {name:>4}  a={a} b={b} R={R}: holds for m > {R}; "
              f"fails below it at {shown}")
    else:
        print(f"   {name:>4}  a={a} b={b} R={R}: holds for m > {R} "
              f"(here R = a, so no gap to test)")
assert checked >= 50, checked
assert lifted_failures > 0, "the R-vs-a threshold was never exercised"
print(f"[ok] {checked} indices; the lift genuinely needs m > R in "
      f"{lifted_failures} places\n")


# ------------------------------------------------ (E) the full iff
print(BAR)
print("(E) cD_{n,k} == 0  <==>  k > R and n > b")
print(BAR)
rows = 0
saw_vanish = 0
saw_survive = 0
saw_above_hook_survive = 0
for name, al, be in CASES:
    a, b = len(al), len(be)
    R = max(a, b)
    ds = dcoeffs(al, be, 2 * (R + 5) + 2)
    for n in range(1, R + 5):
        for k in range(1, R + 5):
            vanishes = sp.simplify(candMinor(ds, k, n)) == 0
            predicted = (k > R and n > b)
            assert vanishes == predicted, (name, a, b, R, n, k, vanishes, predicted)
            rows += 1
            if vanishes:
                saw_vanish += 1
            else:
                saw_survive += 1
                if k > R:
                    saw_above_hook_survive += 1
    print(f"   {name:>4}  a={a} b={b} R={R}: iff exact on "
          f"1 <= n,k <= {R + 4}")
assert saw_vanish > 0 and saw_survive > 0
assert saw_above_hook_survive > 0, (
    "no k > R survivor was exercised, so 'n > b' is untested")
print(f"[ok] {rows} pairs: {saw_vanish} vanish, {saw_survive} survive, of which "
      f"{saw_above_hook_survive}\n     sit above the hook (k > R) and survive "
      f"only because n <= b\n")

# the corners the staircase domain hides
print("   corners, spelled out:")
for name, al, be in CASES:
    a, b = len(al), len(be)
    R = max(a, b)
    ds = dcoeffs(al, be, 2 * (R + 5) + 2)
    kR = sp.factor(candMinor(ds, R, R))
    knn = sp.factor(candMinor(ds, R, R + 2))
    assert kR != 0 and knn != 0, (name, "terminal rank must survive")
    print(f"   {name:>4}  cD_{{{R},{R}}} = {kR}")
    print(f"   {name:>4}  cD_{{{R + 2},{R}}} = {knn}")
print()


# ------------------------------- (F) the b = 0 anchor and the terminal formula
print(BAR)
print("(F) b = 0: the eq:dualJT-main anchor at n = 0 is 1, and "
      "cD_{n,R}(p) = (p A_*)^n")
print(BAR)
anchors = 0
for name, al, be in CASES:
    if be:
        continue
    a, b = len(al), len(be)
    R = max(a, b)
    Astar = sp.prod(al)
    Bs = Bcoeffs(al, be, 3 * R + 10)
    anchor = sp.simplify(staircaseMinor(Bs, R, 0))
    assert anchor == 1, (name, anchor)
    print(f"   {name:>4}  a={a} b=0 R={R}: cD_{{0,{R}}} = {anchor} "
          f"(upper triangular, B_0 = 1)")
    ds = dcoeffs(al, be, 3 * R + 10)
    for n in range(1, R + 4):
        got = sp.expand(candMinor(ds, R, n))
        want = sp.expand((p * Astar) ** n)
        assert got == want, (name, n, got, want)
        assert got != 0
        anchors += 1
        print(f"        cD_{{{n},{R}}}(p) = {sp.factor(got)}   = (p A_*)^{n} "
              f"with A_* = {Astar}")
assert anchors >= 3, anchors
print(f"[ok] {anchors} terminal minors, all nonzero: rank R survives at every "
      f"n, unconditionally\n")


# ------------------------------------------------ (G) the n = 1 row
print(BAR)
print("(G) cD_{1,k}(p) = p d_k")
print(BAR)
checked = 0
for name, al, be in CASES:
    a, b = len(al), len(be)
    R = max(a, b)
    ds = dcoeffs(al, be, R + 8)
    for k in range(1, R + 5):
        got = sp.expand(candMinor(ds, k, 1))
        want = sp.expand(p * dext(ds, k))
        assert got == want, (name, k, got, want)
        checked += 1
    zeros = [k for k in range(1, R + 5) if dext(ds, k) == 0]
    if b == 0:
        assert zeros == list(range(a + 1, R + 5)), (name, zeros)
        print(f"   {name:>4}  a={a} b=0: d_k = 0 exactly for k > a = R, so "
              f"cD_{{1,k}} == 0 exactly for k > R")
    else:
        assert not zeros, (name, zeros)
        print(f"   {name:>4}  a={a} b={b}: d_k != 0 for every k, so cD_{{1,k}} "
              f"never vanishes -- consistent with n = 1 <= b")
assert checked >= 20, checked
print(f"[ok] {checked} values of k\n")


# ------------------------------------------------ (H) sharpness of "n > b"
print(BAR)
print("(H) prop:app-cutoff sharpness on D(z) = 1/(1-yz): a=0, b=1, R=1")
print(BAR)
y = sp.Integer(3)
ds_geo = [y**m for m in range(24)]
# the order-1 recurrence: d_m - y d_{m-1} = 0 for m > 0 = a
for m in range(1, 20):
    assert sp.expand(dext(ds_geo, m) - y * dext(ds_geo, m - 1)) == 0, m
print(f"   d_m = {y}^m obeys d_m - {y} d_{{m-1}} = 0 for m > a = 0 "
      f"(order b = 1), so R = 1")
vanish_rows, survive_rows = 0, 0
for k in range(2, 6):
    v1 = sp.factor(candMinor(ds_geo, k, 1))
    assert v1 != 0, k
    survive_rows += 1
    print(f"   k={k} > R,  n=1 <= b=1:  cD_{{1,{k}}}(p) = {v1}   NOT zero")
    for n in range(2, 5):
        vn = sp.simplify(candMinor(ds_geo, k, n))
        assert vn == 0, (k, n, vn)
        vanish_rows += 1
    print(f"   k={k} > R,  n=2..4 > b=1: cD_{{n,{k}}} == 0")
assert survive_rows > 0 and vanish_rows > 0
print(f"[ok] {survive_rows} surviving rows at n = 1 and {vanish_rows} vanishing "
      f"rows at n > 1:\n     the hypothesis n > b of prop:app-cutoff is load "
      f"bearing, not decoration\n")


print(BAR)
print("ALL prop:app-cutoff / eq:rational-cutoff RECURRENCE CHECKS PASSED")
print(BAR)
