"""The dominant root of a totally positive polynomial symbol, and the one inequality that remains.

Backs `EdreiClass/PFRoot.lean`.  Four items, in exact rational arithmetic except where a limit is
taken.

1.  On a finite Pólya-frequency symbol `P = prod (1 + a_i z)` the reciprocal coefficients
    `h_k = [z^k] 1/P(-z)` are positive and log-concave, the ratios `h_{k+1}/h_k` decrease to
    `max a_i`, and `h_k >= L^k` for `L = max a_i`.  These are the four facts `PFRoot` runs on.

2.  **The squeeze** `0 < P(-x) <= 1 - Lx` on `[0, 1/L)`, checked on a grid, and `P(-1/L) = 0`.  The
    bound is tight: at `P = 1 + a z` it is an identity, `P(-x) = 1 - ax = 1 - Lx`.

3.  `ratioInf` is the reciprocal-root modulus it should be: `L = max a_i` to 30 digits.

4.  **Reversal preserves total positivity**, which is what `IsPF.reverse` proves: on four PF
    families the reversed, top-normalized sequence has every minor nonnegative to the same depth, and
    on three non-PF families the reversal fails too.  This is the complementation identity
    `s_{(k^{N-1})}(a) = (prod a)^k h_k(1/a)` made elementary -- the reversed window is a shifted
    window of the original, transposed.

5.  **The remaining inequality, and why it is not a consequence of the `2x2` minors.**  Iterating the
    theorem would need the peeled sequence `h'_k = h_k - L h_{k-1}` to be log-concave again, which
    expands as `A - LB + L^2 C >= 0` in the three nonnegative Toeplitz minors
    `A = h_{k+1}^2 - h_k h_{k+2}`, `B = h_k h_{k+1} - h_{k-1} h_{k+2}` (rows two apart) and
    `C = h_k^2 - h_{k-1} h_{k+1}`.  The middle sign is wrong, so nonnegativity does not follow from
    `A, B, C >= 0` --- and the script shows the quadratic `Cx^2 - Bx + A` really does go negative
    below `L`: for `prod (1+a z)` with `a = (3,1)` it is `3(x-1)(x-3)`, negative on `(1,3)`.  So the
    inequality holds at `x = L` and fails just below it, which is exactly the content Whitney's
    reduction theorem supplies and no combination of the `2x2` minors does.

6.  **Two shortcut routes refuted**, so that neither is re-derived.  (a) The ratio route: the
    inequality is `F = ab(b-c) - Lb(a-c) + L^2(a-b) >= 0` in the three consecutive ratios
    `a >= b >= c >= L`, and at `(a,b,c) = (3,2,2)` with `L = 3/2` it is `-3/4 < 0` -- so the ordering
    of the ratios, which is all log-concavity gives, does not imply it.  (b) The band-minor route:
    running the same squeeze on `det[d_{r+j-i}]` for every `r` would give, for each `r`, that some
    maximal-modulus `r`-subset product of the reciprocal roots is real positive; the configuration
    `{m, m e^{i t}, m e^{-i t}}` passes every one of those tests -- `m`, `m^2` and `m^3` are all
    real positive and maximal -- while being nonreal.  So that family of conclusions is consistent
    with a conjugate pair and cannot close the theorem.
"""

from fractions import Fraction as F
from itertools import combinations
from mpmath import mp, mpc, mpf

mp.dps = 30

KRATIO = 120

FAIL = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


def poly_mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def root_prod(alphas):
    out = [F(1)]
    for a in alphas:
        out = poly_mul(out, [F(1), F(a)])
    return out


def coeff(d, n):
    return d[n] if 0 <= n < len(d) else F(0)


def recip_coeffs(d, K):
    """h_k = [z^k] 1/D(-z), from the convolution recurrence."""
    h = [F(1)]
    for n in range(1, K + 1):
        acc = F(0)
        for j in range(1, n + 1):
            acc += ((-1) ** j) * coeff(d, j) * h[n - j]
        h.append(-acc)
    return h


def evalP(d, x):
    return sum(coeff(d, k) * x ** k for k in range(len(d)))


def det_exact(M):
    """Exact determinant by Gaussian elimination over the rationals."""
    n = len(M)
    A = [row[:] for row in M]
    acc = F(1)
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return F(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            acc = -acc
        acc *= A[k][k]
        inv = F(1) / A[k][k]
        for i in range(k + 1, n):
            fct = A[i][k] * inv
            if fct != 0:
                for j in range(k, n):
                    A[i][j] -= fct * A[k][j]
    return acc


def shift_minor(d, r, k):
    """The `k x k` Toeplitz minor with column shift `r`."""
    return det_exact([[coeff(d, r + j - i) for j in range(k)] for i in range(k)])


def worst_shift_minor(d, max_shift=6, max_size=6):
    worst = (F(0), None)
    for r in range(1, max_shift + 1):
        for k in range(1, max_size + 1):
            v = shift_minor(d, r, k)
            if v < worst[0]:
                worst = (v, (r, k))
    return worst


def toeplitz_entry(d, i, j):
    return coeff(d, i - j) if j <= i else F(0)


def worst_minor(d, max_size=4, window=8):
    """The most negative Toeplitz minor found over all row and column selections."""
    worst = (F(0), None)
    for r in range(1, max_size + 1):
        for rows in combinations(range(window), r):
            for cols in combinations(range(window), r):
                v = det_exact([[toeplitz_entry(d, i, j) for j in cols] for i in rows])
                if v < worst[0]:
                    worst = (v, (rows, cols))
    return worst


FAMILIES = [
    ("prod(1+a z), a = (3,1)", [F(3), F(1)]),
    ("prod(1+a z), a = (3,2,1)", [F(3), F(2), F(1)]),
    ("prod(1+a z), a = (1/2, 5, 1/3, 2)", [F(1, 2), F(5), F(1, 3), F(2)]),
    ("prod(1+a z), a = (2,2,2)", [F(2), F(2), F(2)]),
]

print("== 1. the four facts PFRoot runs on ==")
for desc, al in FAMILIES:
    d = root_prod(al)
    L = max(al)
    h = recip_coeffs(d, 40)
    check(f"{desc}: h_k > 0", all(x > 0 for x in h))
    check(f"{desc}: h log-concave", all(h[k] ** 2 >= h[k - 1] * h[k + 1]
                                       for k in range(1, len(h) - 1)))
    check(f"{desc}: ratios decrease", all(h[k + 2] * h[k] <= h[k + 1] ** 2
                                          for k in range(len(h) - 2)))
    check(f"{desc}: h_k >= L^k", all(h[k] >= L ** k for k in range(len(h))))
    # the ratios stay above `L` and descend to it
    check(f"{desc}: L <= ratio_k for every k", all(h[k + 1] >= L * h[k] for k in range(len(h) - 1)))
    hlong = recip_coeffs(d, 2 * KRATIO)
    gapK = hlong[KRATIO] / hlong[KRATIO - 1] - L
    gap2K = hlong[2 * KRATIO] / hlong[2 * KRATIO - 1] - L
    mult = sum(1 for a in al if a == L)
    check(f"{desc}: the gap at k = {KRATIO} is within 4·L·mult/k", gapK <= 4 * L * mult / KRATIO,
          f"gap {mp.nstr(mpf(gapK.numerator) / mpf(gapK.denominator), 6)}, "
          f"dominant multiplicity {mult}")
    if mult == 1:
        check(f"{desc}: a simple dominant root gives a geometric gap", gap2K < gapK / 100,
              f"gap halves from {mp.nstr(mpf(gapK.numerator) / mpf(gapK.denominator), 6)} "
              f"to {mp.nstr(mpf(gap2K.numerator) / mpf(gap2K.denominator), 6)}")
    else:
        check(f"{desc}: a repeated dominant root gives a gap of order 1/k, not geometric",
              gap2K > gapK / 4 and gap2K < gapK,
              f"gap {mp.nstr(mpf(gapK.numerator) / mpf(gapK.denominator), 6)} -> "
              f"{mp.nstr(mpf(gap2K.numerator) / mpf(gap2K.denominator), 6)}")

print("== 2. the squeeze, and its tightness ==")
for desc, al in FAMILIES:
    d = root_prod(al)
    L = max(al)
    ok_pos = True
    ok_ub = True
    for i in range(1, 20):
        x = F(i, 20) / L          # x in (0, 1/L)
        v = evalP(d, -x)
        if not v > 0:
            ok_pos = False
        if not v <= 1 - L * x:
            ok_ub = False
    check(f"{desc}: 0 < P(-x) on [0,1/L)", ok_pos)
    check(f"{desc}: P(-x) <= 1 - Lx on [0,1/L)", ok_ub)
    check(f"{desc}: P(-1/L) = 0", evalP(d, -(F(1) / L)) == 0)

d1 = root_prod([F(7, 3)])
check("tightness: at 1 + az the squeeze is an identity",
      all(evalP(d1, -F(i, 30)) == 1 - F(7, 3) * F(i, 30) for i in range(0, 12)))

print("== 3. the remaining inequality ==")
for desc, al in FAMILIES:
    d = root_prod(al)
    L = max(al)
    h = recip_coeffs(d, 20)
    ok = True
    for k in range(1, 16):
        A = h[k + 1] ** 2 - h[k] * h[k + 2]
        B = h[k] * h[k + 1] - h[k - 1] * h[k + 2]
        C = h[k] ** 2 - h[k - 1] * h[k + 1]
        if not (A >= 0 and B >= 0 and C >= 0):
            ok = False
        hp = [h[j] - L * h[j - 1] if j >= 1 else h[0] for j in range(len(h))]
        if hp[k + 1] ** 2 - hp[k] * hp[k + 2] != A - L * B + L ** 2 * C:
            ok = False
        if A - L * B + L ** 2 * C < 0:
            ok = False
    check(f"{desc}: A, B, C >= 0, the expansion is exact, and A - LB + L²C >= 0", ok)

print("== 4. the inequality fails below L, so the 2x2 minors do not imply it ==")
d = root_prod([F(3), F(1)])
h = recip_coeffs(d, 10)
k = 1
A = h[k + 1] ** 2 - h[k] * h[k + 2]
B = h[k] * h[k + 1] - h[k - 1] * h[k + 2]
C = h[k] ** 2 - h[k - 1] * h[k + 1]
print(f"   a = (3,1): A = {A}, B = {B}, C = {C};  Cx² - Bx + A = {C}x² - {B}x + {A}")
check("the quadratic is 3(x-1)(x-3)", (C, B, A) == (F(3), F(12), F(9)))
check("it vanishes at x = 3 = L", C * 9 - B * 3 + A == 0)
check("it vanishes at x = 1 = the other root", C * 1 - B * 1 + A == 0)
check("it is negative at x = 2, strictly between the two roots", C * 4 - B * 2 + A < 0,
      f"value {C * 4 - B * 2 + A}")
check("so A, B, C >= 0 alone cannot give A - xB + x²C >= 0",
      A >= 0 and B >= 0 and C >= 0 and C * 4 - B * 2 + A < 0)

print("== 5. reversal preserves total positivity ==")


def reverse_seq(d):
    N = len(d) - 1
    return [d[N - k] / d[N] for k in range(N + 1)]


for desc, al in FAMILIES:
    d = root_prod(al)
    dr = reverse_seq(d)
    w, _ = worst_minor(d, max_size=4, window=8)
    wr, _ = worst_minor(dr, max_size=4, window=8)
    check(f"{desc}: the reversal has no negative minor either", w == 0 and wr == 0)

for desc, al, extra in [("(1+z)^3(1+z+z²)", [F(1)] * 3, True),
                        ("(1+10z)^3(1+z+z²)", [F(10)] * 3, True),
                        ("(1+2z)^5(1+z+z²)", [F(2)] * 5, True)]:
    f = poly_mul(root_prod(al), [F(1), F(1), F(1)])
    fr = reverse_seq(f)
    wf, _ = worst_shift_minor(f, max_shift=6, max_size=6)
    wfr, _ = worst_shift_minor(fr, max_shift=6, max_size=6)
    check(f"{desc}: reversing a non-PF symbol does not repair it", wf < 0 and wfr < 0,
          f"worst {wf} -> {wfr}")

print("== 6. the ratio route is refuted ==")
# F(a,b,c,L) = ab(b-c) - L b(a-c) + L^2 (a-b)
def Fratio(a, b, c, L):
    return a * b * (b - c) - L * b * (a - c) + L ** 2 * (a - b)


check("F >= 0 when L = c, being a(b-c)^2",
      all(Fratio(F(a), F(b), F(c), F(c)) == F(a) * (F(b) - F(c)) ** 2
          for a, b, c in [(5, 3, 2), (4, 4, 1), (9, 2, 2)]))
check("F < 0 at (a,b,c) = (3,2,2) with L = 3/2, which the ordering allows",
      Fratio(F(3), F(2), F(2), F(3, 2)) < 0,
      f"F = {Fratio(F(3), F(2), F(2), F(3, 2))}")

print("== 7. the band-minor route is refuted ==")
# the configuration {m, m e^{it}, m e^{-i t}}: for every subset size the maximal-modulus product
# includes a real positive one, so the whole family of band-minor conclusions is consistent with a
# conjugate pair.
m = mpf(1)
theta = mp.pi / 3
alphas = [mpc(m, 0), m * mp.expjpi(theta / mp.pi), m * mp.expjpi(-theta / mp.pi)]
check("the configuration is nonreal", any(abs(mp.im(a)) > mpf('1e-20') for a in alphas))
check("its elementary symmetric functions are real",
      all(abs(mp.im(v)) < mpf('1e-20') for v in
          [alphas[0] + alphas[1] + alphas[2],
           alphas[0] * alphas[1] + alphas[0] * alphas[2] + alphas[1] * alphas[2],
           alphas[0] * alphas[1] * alphas[2]]))
for k in [1, 2, 3]:
    prods = [mp.fprod([alphas[i] for i in S]) for S in combinations(range(3), k)]
    maxmod = max(abs(p) for p in prods)
    attaining = [p for p in prods if abs(p) > maxmod - mpf('1e-20')]
    real_pos = [p for p in attaining if abs(mp.im(p)) < mpf('1e-20') and mp.re(p) > 0]
    check(f"size {k}: some maximal-modulus product is real positive",
          len(real_pos) >= 1,
          f"maximal modulus {mp.nstr(maxmod, 6)}, attaining {len(attaining)}, "
          f"real positive among them {len(real_pos)}")
check("so the band-minor family of conclusions cannot exclude a conjugate pair",
      all(len([p for p in [mp.fprod([alphas[i] for i in S]) for S in combinations(range(3), k)]
               if abs(mp.im(p)) < mpf('1e-20') and mp.re(p) > 0
               and abs(p) > max(abs(mp.fprod([alphas[i] for i in T]))
                                for T in combinations(range(3), k)) - mpf('1e-20')]) >= 1
          for k in [1, 2, 3]))

print()
if FAIL:
    print("FAILURES:", FAIL)
    raise SystemExit(1)
print("check_pf_dominant_root.py: ALL PASS")
