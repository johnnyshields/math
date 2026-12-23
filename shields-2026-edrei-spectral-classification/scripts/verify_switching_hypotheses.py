r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

Checks the hypotheses and the elementary cores that the Lean formalization of
lem:no-escape, lem:rank-critical-points, lem:real-switching and
lem:switching-parity rests on.  Complements the three scripts already covering
that section: verify_real_switching.py checks the conclusion of
lem:real-switching, verify_switching_parity.py counts zeros directly, and
verify_no_escape_indicator.py covers the gamma > 0 ray-growth branch of
lem:no-escape.  What is checked here is disjoint from all three:

  A.  Non-vacuity of the hypothesis bundle.  lem:pick-rigidity and
      lem:circular-rigidity enter the Lean development as typed fields, so a
      concrete symbol must satisfy them together with the normalization,
      coprimality and real-coefficient fields; otherwise every theorem in the
      file is empty.  Two symbols are checked, one entire transcendental and
      one rational.

  B.  The gamma = 0 coefficient obstruction of lem:no-escape, which
      verify_no_escape_indicator.py explicitly leaves open ("at gamma = 0 both
      limits are 0, so this route gives nothing").  With
      A(t) = sum (-1)^m e_m(alpha) t^m and C(t) = sum e_m(beta) t^m, a
      polynomial A + qC forces (-1)^m e_m(alpha) + q e_m(beta) = 0 above the
      degree, and two consecutive m contradict positivity.

  C.  The growth statement the gamma > 0 branch of lem:no-escape needs and
      which the Lean file does not carry, Mathlib having no order or type
      theory of entire functions: log|P(r)|/r -> 0 for a nonzero polynomial P,
      so a nonzero exponential factor cannot cancel against a polynomial.

  D.  The argument-principle sign bookkeeping of lem:switching-parity, checked
      exhaustively against the case table, and the sign trichotomy of the level
      value c = 1 - 1/z.

  E.  The sorting half of the ordered-moduli continuity used in the proof of
      lem:no-escape: the k-th order statistic is 1-Lipschitz for the sup norm.

Every printed quantity is asserted.
"""
import itertools
import random

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

FAIL = []


def check(name, cond, detail=""):
    print(f"    {'ok  ' if cond else 'FAIL'}  {name}{('  ' + detail) if detail else ''}")
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------------------
# A.  The hypothesis bundle is non-vacuous.
#
#     Fields: A(0) = C(0) = 1; A, C entire; no common zero; real Taylor
#     coefficients (A(conj t) = conj A(t)); pick -- a nonzero root of the
#     Wronskian A'C - AC' is real; circular -- |w| = |t| and A(w)C(t) = A(t)C(w)
#     with A(w) != 0 forces w = t or w = conj t.
# ---------------------------------------------------------------------------
print("=" * 74)
print("A.  the SwitchingData bundle is non-vacuous")
print("=" * 74)

SYMBOLS = {
    "f = e^{-t}   (gamma=1, a=b=0)": (lambda t: mp.e**(-t), lambda t: mp.mpf(1)),
    "f = (1-t)(1-t/2)/(1+t/3)": (lambda t: (1 - t)*(1 - t/2), lambda t: 1 + t/3),
}


def wronskian(Af, Cf, t):
    return mp.diff(Af, t)*Cf(t) - Af(t)*mp.diff(Cf, t)


for label, (Af, Cf) in SYMBOLS.items():
    print(f"  {label}")
    check("A(0) = 1", abs(Af(mp.mpf(0)) - 1) < mp.mpf('1e-30'))
    check("C(0) = 1", abs(Cf(mp.mpf(0)) - 1) < mp.mpf('1e-30'))

    # real Taylor coefficients
    dev = max(abs(Af(mp.conj(t)) - mp.conj(Af(t))) + abs(Cf(mp.conj(t)) - mp.conj(Cf(t)))
              for t in (mp.mpc('0.3', '0.7'), mp.mpc(-2, 1), mp.mpc('1.5', '-0.4')))
    check("A, C have real coefficients", dev < mp.mpf('1e-30'), f"max dev = {mp.nstr(dev, 4)}")

    # no common zero: sample the zero set of A and evaluate C there
    zeros_A = ([] if label.startswith("f = e")
               else [mp.mpf(1), mp.mpf(2)])
    check("A and C share no zero",
          all(abs(Cf(t0)) > mp.mpf('1e-20') for t0 in zeros_A),
          f"({len(zeros_A)} zero(s) of A tested)")

    # pick: hunt the Wronskian on a grid off the real axis; none may vanish
    worst = mp.inf
    for xi in range(-24, 25):
        for yi in range(1, 17):
            t = mp.mpc(mp.mpf(xi)/6, mp.mpf(yi)/6)
            if abs(t) < mp.mpf('1e-6') or abs(Cf(t)) < mp.mpf('1e-9'):
                continue
            worst = min(worst, abs(wronskian(Af, Cf, t)))
    check("pick: Wronskian has no nonzero root off R",
          worst > mp.mpf('1e-12'), f"min |A'C - AC'| = {mp.nstr(worst, 5)}")

    # circular: |w| = |t|, equal f-value, A(w) != 0  =>  w = t or w = conj t
    viol = 0
    tested = 0
    for r in (mp.mpf('0.4'), mp.mpf(1), mp.mpf('2.5'), mp.mpf(5)):
        for i in range(48):
            for j in range(48):
                th1 = 2*mp.pi*i/48
                th2 = 2*mp.pi*j/48
                w, t = r*mp.expj(th1), r*mp.expj(th2)
                if abs(Cf(w)) < mp.mpf('1e-9') or abs(Cf(t)) < mp.mpf('1e-9'):
                    continue
                if abs(Af(w)) < mp.mpf('1e-9'):
                    continue
                tested += 1
                if abs(Af(w)*Cf(t) - Af(t)*Cf(w)) > mp.mpf('1e-14'):
                    continue
                if abs(w - t) < mp.mpf('1e-9') or abs(w - mp.conj(t)) < mp.mpf('1e-9'):
                    continue
                viol += 1
    check("circular: equal modulus + equal f-value => equal or conjugate",
          viol == 0, f"({tested} pairs tested, {viol} violations)")
    print()

# ---------------------------------------------------------------------------
# B.  lem:no-escape at gamma = 0: the coefficient obstruction.
#
#     A(t) = prod (1 - alpha_i t) = sum_m (-1)^m e_m(alpha) t^m
#     C(t) = prod (1 + beta_j t)  = sum_m e_m(beta) t^m
#     A + qC polynomial of degree < M  =>  for every m >= M
#         (-1)^m e_m(alpha) + q e_m(beta) = 0.
#     With a_m = e_m(alpha) > 0 and b_m = e_m(beta) >= 0 this is impossible.
# ---------------------------------------------------------------------------
print("=" * 74)
print("B.  lem:no-escape at gamma = 0: the elementary-symmetric contradiction")
print("=" * 74)

a0, a1, b0, b1, q, s = sp.symbols('a0 a1 b0 b1 q s')
h0 = s*a0 + q*b0                    # m = M,     (-1)^M = s
h1 = -s*a1 + q*b1                   # m = M + 1, (-1)^(M+1) = -s
combo = sp.expand(b1*h0 - b0*h1 - s*(a0*b1 + a1*b0))
check("b1*h0 - b0*h1 = (-1)^M (a0 b1 + a1 b0)", sp.simplify(combo) == 0,
      f"residual = {combo}")

# b_M = 0 forces a_M = 0, so positivity of a rules the degenerate branch out
sol = sp.solve(sp.Eq(h0.subs(b0, 0), 0), a0)
check("b_M = 0 forces a_M = 0", sol == [0], f"solve gives a_M in {sol}")

# the contradiction itself: all four positive, s = +-1, sum cannot vanish
for sv in (1, -1):
    vals = [(sp.Rational(p, 1), sp.Rational(r, 1), sp.Rational(u, 1), sp.Rational(v, 1))
            for p in (1, 3) for r in (2, 5) for u in (1, 4) for v in (3, 7)]
    ok = all(sv*(A0*B1 + A1*B0) != 0 for A0, A1, B0, B1 in vals)
    check(f"s = {sv}: s(a0 b1 + a1 b0) != 0 for positive a, b", ok,
          f"({len(vals)} tuples)")

# a concrete infinite pair: no single q can serve two consecutive m
alpha = [mp.mpf(1)/mp.mpf(i)**2 for i in range(1, 61)]
beta = [mp.mpf(1)/mp.mpf(j)**2 for j in range(1, 61)]


def esymm(xs, m):
    """e_m via the generating polynomial prod (1 + x t), Newton-free."""
    coeff = [mp.mpf(1)] + [mp.mpf(0)]*m
    for x in xs:
        for k in range(m, 0, -1):
            coeff[k] += x*coeff[k - 1]
    return coeff[m]


qs = []
for m in range(4, 10):
    ea, eb = esymm(alpha, m), esymm(beta, m)
    check(f"e_{m}(alpha) > 0", ea > 0, f"e_{m} = {mp.nstr(ea, 6)}")
    qs.append(-((-1)**m)*ea/eb)
spread = max(qs) - min(qs)
check("no single q solves two consecutive coefficient equations",
      spread > mp.mpf('1e-3'),
      f"q required at m=4..9 ranges over {mp.nstr(spread, 5)}")

# Read off the Taylor coefficients of A + qC directly.  A single coefficient may
# vanish -- for alpha = beta and q = 1 every odd one does, and for q = -1 every
# even one -- which is why the contradiction is run on two CONSECUTIVE m, and why
# the Lean lemma no_escape_coefficients takes hypotheses at m and m+1.
for qv in (mp.mpf(1), mp.mpf(-1), mp.mpf('0.5'), mp.mpc(0, 1)):
    tail = [abs(((-1)**m)*esymm(alpha, m) + qv*esymm(beta, m)) for m in range(6, 12)]
    pairs = [max(tail[i], tail[i + 1]) for i in range(len(tail) - 1)]
    check(f"A + qC: no two consecutive coefficients vanish, q = {mp.nstr(qv, 4)}",
          min(pairs) > mp.mpf('1e-25'),
          f"min over pairs = {mp.nstr(min(pairs), 5)}, min single = {mp.nstr(min(tail), 5)}")

print()

# ---------------------------------------------------------------------------
# C.  lem:no-escape at gamma > 0: the growth obstruction.
#     A + qC = P e^{ct} with P a nonzero polynomial forces Re c = 0 = -gamma,
#     because log|P(r)|/r -> 0 along a ray.
# ---------------------------------------------------------------------------
print("=" * 74)
print("C.  log|P(r)|/r -> 0 for a nonzero polynomial P")
print("=" * 74)

for coeffs in ([1], [0, 0, 3], [-2, 1, 0, 5], [mp.mpf('1e-9'), 0, 0, 0, 1]):
    def P(x, c=coeffs):
        return sum(ci*x**i for i, ci in enumerate(c))
    vals = [abs(mp.log(abs(P(mp.mpf(10)**k)))/mp.mpf(10)**k) for k in range(3, 8)]
    check(f"coeffs {coeffs}: |log|P(r)||/r decreasing to 0",
          vals[-1] < mp.mpf('1e-5') and all(vals[i] >= vals[i + 1] for i in range(len(vals) - 1)),
          f"at r=1e7: {mp.nstr(vals[-1], 4)}")

print()

# ---------------------------------------------------------------------------
# D.  lem:switching-parity.
#
#     c = 1 - 1/z:   z in (0,1) => c < 0;  z < 0 or z > 1 => c > 0.
#     Radial signs (eq:radial-signs): sgn f(-r) = (-1)^P.
#     Winding count: n odd  <=>  c strictly between f(r) and f(-r);
#     total N = n + P, and the switching rank is k = N + 1.
#     c > 0 forces N odd (k even); c < 0 forces N even (k odd).
# ---------------------------------------------------------------------------
print("=" * 74)
print("D.  the sign bookkeeping of lem:switching-parity")
print("=" * 74)

for z in (mp.mpf('0.1'), mp.mpf('0.5'), mp.mpf('0.99')):
    check(f"z = {mp.nstr(z, 3)} in (0,1): c < 0", 1 - 1/z < 0, f"c = {mp.nstr(1 - 1/z, 5)}")
for z in (mp.mpf(-5), mp.mpf('-0.2'), mp.mpf('1.01'), mp.mpf(40)):
    check(f"z = {mp.nstr(z, 3)} outside [0,1]: c > 0", 1 - 1/z > 0,
          f"c = {mp.nstr(1 - 1/z, 5)}")

# exhaustive case table for the parity deduction
bad_pos, bad_neg, cases = 0, 0, 0
for P_par in (0, 1):
    for c_mag in (sp.Rational(1, 2), sp.Rational(3), sp.Rational(7, 3)):
        for fr_mag in (sp.Rational(0), sp.Rational(1, 5)):
            for fmr_mag in (sp.Rational(5), sp.Rational(11, 2)):
                for P in (P_par, P_par + 2, P_par + 4):
                    sign = (-1)**P
                    # c > 0 branch: |f(r)| < c < |f(-r)|, sgn f(-r) = (-1)^P
                    c = c_mag
                    fr = fr_mag * sp.Rational(1, 4)
                    fmr = sign*fmr_mag
                    if not (abs(fr) < c < abs(fmr)):
                        continue
                    cases += 1
                    n_odd = ((fr - c)*(fmr - c) < 0)
                    N = (1 if n_odd else 0) + P
                    if N % 2 != 1:
                        bad_pos += 1
                    # c < 0 branch
                    c = -c_mag
                    if not (abs(fr) < abs(c) < abs(fmr)):
                        continue
                    n_odd = ((fr - c)*(fmr - c) < 0)
                    N = (1 if n_odd else 0) + P
                    if N % 2 != 0:
                        bad_neg += 1
check("c > 0 forces N odd (rank k = N+1 even)", bad_pos == 0,
      f"({cases} cases, {bad_pos} violations)")
check("c < 0 forces N even (rank k = N+1 odd)", bad_neg == 0,
      f"({cases} cases, {bad_neg} violations)")

# the arithmetic step in isolation: odd + even = odd, even + odd = odd
check("odd n + even P is odd", all((n + p) % 2 == 1
                                   for n in range(1, 20, 2) for p in range(0, 20, 2)))
check("even n + odd P is odd", all((n + p) % 2 == 1
                                   for n in range(0, 20, 2) for p in range(1, 20, 2)))

print()

# ---------------------------------------------------------------------------
# E.  ordered moduli: the k-th order statistic is 1-Lipschitz for the sup norm.
#     This is the sorting half of the continuity paragraph in the proof of
#     lem:no-escape ("sorting by modulus is continuous for that metric").
# ---------------------------------------------------------------------------
print("=" * 74)
print("E.  the k-th order statistic is 1-Lipschitz for the sup norm")
print("=" * 74)

random.seed(20260802)
worst_ratio = 0.0
trials = 0
for _ in range(4000):
    n = random.randint(1, 7)
    x = [random.uniform(-5, 5) for _ in range(n)]
    y = [xi + random.uniform(-1, 1) for xi in x]
    sup = max(abs(xi - yi) for xi, yi in zip(x, y))
    if sup == 0:
        continue
    trials += 1
    sx, sy = sorted(x), sorted(y)
    worst_ratio = max(worst_ratio, max(abs(a - b) for a, b in zip(sx, sy))/sup)
check("|sort(x)_k - sort(y)_k| <= sup_i |x_i - y_i|", worst_ratio <= 1 + 1e-12,
      f"({trials} trials, worst ratio = {worst_ratio:.6f})")

# the min-max form the Lean proof uses:  sort(x)_k = min over (k+1)-subsets of the max
mism = 0
for _ in range(600):
    n = random.randint(1, 6)
    x = [random.uniform(-5, 5) for _ in range(n)]
    sx = sorted(x)
    for k in range(n):
        mm = min(max(x[i] for i in S)
                 for S in itertools.combinations(range(n), k + 1))
        if abs(mm - sx[k]) > 1e-12:
            mism += 1
check("sort(x)_k = min_{|S|=k+1} max_{i in S} x_i", mism == 0,
      f"({mism} mismatches)")

print()
print("=" * 74)
if FAIL:
    print(f"FAILED: {FAIL}")
    raise SystemExit(1)
print("ALL ASSERTIONS PASSED")
print("=" * 74)
