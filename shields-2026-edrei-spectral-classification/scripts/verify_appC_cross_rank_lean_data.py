r"""Paper appendix C (`app:operators`), `prop:app-cross-rank` -- exact data for the
Lean formalization of the finite cross-rank counterexample.

Recomputes the self-dual geometric q-Edrei model at q = 1/2 with
`fractions.Fraction` only (no sympy), independently of
`verify_appC_cross_rank_certificate.py`, and emits everything the Lean proof
consumes:

  * d_0 .. d_14 from Euler's identities, checked against the paper's
    d_1..d_5 = 4, 8, 80/7, 96/7, 3264/217;
  * the pencil coefficients B_n(p) = p sum_{j=1}^n (-1)^{j+1} d_j B_{n-j}(p),
    B_0 = 1, as exact rational coefficient lists;
  * P_{10,1} = B_10/p and P_{10,3} = det[B_{10-i+j}]_{i,j=1}^3 / p^3
    (`eq:dualJT-main`, `eq:Pnk`), with their degrees;
  * a chain of rational points at which the sign of D_{10,3} = p^3 P_{10,3}
    alternates enough times to bracket all seven zeros of P_{10,3}, none of the
    brackets meeting the middle window (41/50, 47/50);
  * three rational points inside that window at which B_10 = p P_{10,1}
    alternates in sign.

The Lean proof needs only signs, but the exact values are printed so the
`norm_num` chains can be checked against them.  Magnitudes (digit counts) are
printed because the Lean side has to survive kernel arithmetic on the literals.
"""

from fractions import Fraction as F
from math import gcd

Q = F(1, 2)


def qpoch(r):
    """(q;q)_r = prod_{s=1}^{r} (1 - q^s) at q = 1/2."""
    out = F(1)
    for s in range(1, r + 1):
        out *= 1 - Q ** s
    return out


def dcoef(N):
    """d_N = sum_{j+l=N} q^{j(j-1)/2} / ((q;q)_j (q;q)_l)."""
    out = F(0)
    for j in range(N + 1):
        out += Q ** (j * (j - 1) // 2) / (qpoch(j) * qpoch(N - j))
    return out


# ---------------------------------------------------------------- polynomials
# coefficient lists, little-endian: a[i] is the coefficient of x^i

def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0))
            for i in range(n)]


def pscale(c, a):
    return [c * x for x in a]


def pmul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def peval(a, x):
    out = F(0)
    for c in reversed(a):
        out = out * x + c
    return out


def ptrim(a):
    while len(a) > 1 and a[-1] == 0:
        a = a[:-1]
    return a


def deg(a):
    return len(ptrim(a)) - 1


def sgn(v):
    return (v > 0) - (v < 0)


def digits(n):
    return len(str(abs(n)))


def denom_lcm(a):
    out = 1
    for c in a:
        out = out * c.denominator // gcd(out, c.denominator)
    return out


# --------------------------------------------------------------------- step 1
NMAX = 14
d = [dcoef(N) for N in range(NMAX + 1)]

print("=== d_N, exact (q = 1/2) ===")
for N in range(NMAX + 1):
    print(f"  d_{N:<2} = {d[N]}")

paper = [F(4), F(8), F(80, 7), F(96, 7), F(3264, 217)]
assert d[0] == 1, "d_0 must be 1"
assert d[1:6] == paper, f"Euler coefficients disagree with the paper: {d[1:6]}"
print("  d_0 = 1, and d_1..d_5 match the paper: 4, 8, 80/7, 96/7, 3264/217")

# --------------------------------------------------------------------- step 2
# B_0 = 1;  B_n = p sum_{j=1}^{n} (-1)^{j+1} d_j B_{n-j}
B = [[F(1)]]
for n in range(1, 13):
    acc = [F(0)]
    for j in range(1, n + 1):
        acc = padd(acc, pscale(F((-1) ** (j + 1)) * d[j], B[n - j]))
    B.append(ptrim([F(0)] + acc))          # multiply by p

print()
print("=== pencil coefficients B_n(p) ===")
for n in range(13):
    L = denom_lcm(B[n])
    ints = [c * L for c in B[n]]
    print(f"  B_{n:<2} deg {deg(B[n]):<2}  common denom {digits(L)} digits, "
          f"max integer numerator {digits(max((abs(c.numerator) for c in ints), default=0))} digits")

# --------------------------------------------------------------------- step 3
assert B[10][0] == 0
P1 = B[10][1:]                       # P_{10,1} = B_10 / p

M = [[B[10 - (i + 1) + (j + 1)] for j in range(3)] for i in range(3)]
D3 = [F(0)]
for perm, s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
                ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
    D3 = padd(D3, pscale(F(s), pmul(pmul(M[0][perm[0]], M[1][perm[1]]), M[2][perm[2]])))
D3 = ptrim(D3)

# The same determinant through the 3x3 cofactor expansion the Lean proof uses
# (`Matrix.det_fin_three` on M i j = B_{10+j-i}), so that the six-term formula
# carried in the formal statement is checked against the permutation sum above
# rather than transcribed.
D3_fin3 = ptrim(padd(padd(padd(padd(padd(
    pmul(pmul(B[10], B[10]), B[10]),
    pscale(F(-1), pmul(pmul(B[10], B[11]), B[9]))),
    pscale(F(-1), pmul(pmul(B[11], B[9]), B[10]))),
    pmul(pmul(B[11], B[11]), B[8])),
    pmul(pmul(B[12], B[9]), B[9])),
    pscale(F(-1), pmul(pmul(B[12], B[10]), B[8]))))
assert D3_fin3 == D3, "the six-term cofactor expansion disagrees with the permutation sum"
print("  the six-term expansion B10^3 - B10 B11 B9 - B11 B9 B10 + B11^2 B8")
print("  + B12 B9^2 - B12 B10 B8 agrees with the permutation sum for D_(10,3)")

assert all(c == 0 for c in D3[:3]), "p^3 does not divide the rank-three minor"
P3 = ptrim(D3[3:])                   # P_{10,3} = D_{10,3} / p^3

print()
print("=== P_{10,1} and P_{10,3} ===")
for nm, P, want in (("P_{10,1}", P1, 9), ("P_{10,3}", P3, 7)):
    L = denom_lcm(P)
    ints = [int(c * L) for c in P]
    print(f"  {nm}: degree {deg(P)} (paper says {want}); "
          f"integer coefficients up to {max(digits(c) for c in ints)} digits")
    assert deg(P) == want, f"{nm} degree mismatch"
print(f"  deg D_(10,3) = {deg(D3)} (must be 10 = 3 + 7, the degree bound Lean needs)")
assert deg(D3) == 10

# --------------------------------------------------------------------- step 4
print()
print("=== the paper's four sign evaluations ===")
pts = [F(4, 5), F(41, 50), F(47, 50), F(24, 25)]
want = [-1, +1, +1, -1]
for pt, w in zip(pts, want):
    print(f"  p = {str(pt):<6} sgn P_(10,3) = {sgn(peval(P3, pt)):+d}   "
          f"sgn P_(10,1) = {sgn(peval(P1, pt)):+d}")
    assert sgn(peval(P3, pt)) == w, f"sign mismatch at {pt}"
print("  sign pattern (-,+,+,-) confirmed")

# --------------------------------------------------------------------- step 5
# Locate the seven zeros of P_{10,3} and build a chain of rational points whose
# consecutive sign changes bracket all of them, with no bracket meeting the
# middle window (41/50, 47/50).
LO, HI = F(41, 50), F(47, 50)


def bisect(a, b, P, iters=200):
    fa = sgn(peval(P, a))
    for _ in range(iters):
        m = (a + b) / 2
        if sgn(peval(P, m)) == fa:
            a = m
        else:
            b = m
    return (a + b) / 2


def scan(P, lo, hi, N):
    """rational brackets of every sign change of P on a uniform grid, plus the
    grid points that are exact zeros."""
    out, exact = [], []
    prev, sp = lo, sgn(peval(P, lo))
    seen_zero = sp == 0
    if seen_zero:
        exact.append(lo)
    for t in range(1, N + 1):
        x = lo + (hi - lo) * F(t, N)
        s = sgn(peval(P, x))
        if s == 0:
            exact.append(x)
            seen_zero = True
        else:
            if sp != 0 and s != sp and not seen_zero:
                out.append((prev, x))
            prev, sp, seen_zero = x, s, False
    return out, exact


br3, exact3 = scan(P3, F(1, 1000), F(999, 1000), 4000)
print()
print("=== zeros of P_(10,3) ===")
print(f"  bracketed sign changes on (1/1000, 999/1000): {len(br3)}")
print(f"  exact rational zeros hit by the grid: {[str(x) for x in exact3]}")
roots3 = sorted([bisect(a, b, P3) for (a, b) in br3] + exact3)
for r in roots3:
    print(f"    zero near {float(r):.12f}")
assert len(roots3) == 7, "expected seven zeros of P_(10,3) in (0,1)"
assert F(1, 2) in exact3, "p = 1/2 should be an exact zero (self-duality)"
assert peval(P3, F(1, 2)) == 0


def dyadic_between(a, b):
    """the dyadic rational of smallest denominator strictly inside (a, b).

    Dyadic separators keep every downstream rational a quotient of a power of
    two, which is what the exact-arithmetic evaluation of B_0..B_12 costs the
    least on."""
    for k in range(0, 60):
        q = 1 << k
        n = a.numerator * q // a.denominator + 1
        if F(n, q) < b:
            return F(n, q)
    raise RuntimeError("no dyadic rational found")


# Seven zeros: three below 1/2, the exact zero at 1/2, and three above.  Six
# brackets plus the exact zero, chosen so that no bracket meets the window.
lo3 = [r for r in roots3 if r < F(1, 2)]
hi3 = [r for r in roots3 if r > F(1, 2)]
assert len(lo3) == 3 and len(hi3) == 3

t0 = dyadic_between(F(0), lo3[0])
t1 = dyadic_between(lo3[0], lo3[1])
t2 = dyadic_between(lo3[1], lo3[2])
t3 = dyadic_between(lo3[2], F(1, 2))
t6 = dyadic_between(hi3[2], F(1))
brackets = [(t0, t1), (t1, t2), (t2, t3),
            (F(4, 5), LO), (HI, F(24, 25)), (F(24, 25), t6)]
chain3 = sorted({t0, t1, t2, t3, F(1, 2), F(4, 5), LO, HI, F(24, 25), t6})

print()
print("=== sign chain for P_(10,3), evaluated through D_(10,3) = p^3 P_(10,3) ===")
for x in chain3:
    print(f"  x = {str(x):<8} sgn P_(10,3) = {sgn(peval(P3, x)):+d}   "
          f"D_(10,3)(x) = {peval(D3, x)}")

print(f"  brackets ({len(brackets)}), each with a strict sign change:")
for (a, b) in brackets:
    sa, sb = sgn(peval(P3, a)), sgn(peval(P3, b))
    print(f"    ({a}, {b})  signs {sa:+d} -> {sb:+d}")
    assert sa * sb < 0, f"no sign change on ({a},{b})"
    assert b <= LO or a >= HI, f"bracket ({a},{b}) meets the middle window"
assert len(brackets) == 6, "six brackets plus the exact zero at 1/2 give seven"
for i in range(len(brackets) - 1):
    assert brackets[i][1] <= brackets[i + 1][0], "brackets must be disjoint"
assert brackets[2][1] <= F(1, 2) <= brackets[3][0], "1/2 must separate the brackets"
assert all(sgn(peval(P3, x)) != 0 for x in chain3 if x != F(1, 2))
print("  every bracket is disjoint from the middle window (41/50, 47/50),")
print("  the brackets are pairwise disjoint, and p = 1/2 separates them")
print(f"  the window is the gap between the zero in ({brackets[3][0]}, {brackets[3][1]})")
print(f"  and the zero in ({brackets[4][0]}, {brackets[4][1]}) -- adjacent zeros")

# --------------------------------------------------------------------- step 6
print()
print(f"=== sign alternation of P_(10,1) inside ({LO}, {HI}) ===")
br1, exact1 = scan(P1, LO, HI, 2000)
print(f"  sign changes of P_(10,1) inside the window: {len(br1)}")
assert len(br1) == 2 and exact1 == []
cands = sorted({F(a, b) for b in [1 << k for k in range(1, 10)]
                for a in range(1, b) if LO < F(a, b) < HI})
best = None
for i, a in enumerate(cands):
    sa = sgn(peval(P1, a))
    for b in cands[i + 1:]:
        sb = sgn(peval(P1, b))
        if sb != -sa:
            continue
        for c in cands:
            if c <= b:
                continue
            if sgn(peval(P1, c)) != sa:
                continue
            cost = a.denominator + b.denominator + c.denominator
            if best is None or cost < best[0]:
                best = (cost, (a, b, c), (sa, sb, sa))
assert best is not None, "no alternating triple found"
(_, triple, signs1) = best
print(f"  simplest alternating triple: "
      + ", ".join(f"{x} ({s:+d})" for x, s in zip(triple, signs1)))
for x in triple:
    print(f"    B_10({x}) = {peval(B[10], x)}   (= x P_(10,1)(x), sign "
          f"{sgn(peval(B[10], x)):+d})")

# --------------------------------------------------------------------- step 7
print()
print("=== exact B_n values at every Lean evaluation point ===")
allpts = sorted(set(chain3) | set(triple))
for x in allpts:
    top = 12 if x in chain3 else 10
    print(f"  p = {x}")
    for n in range(top + 1):
        print(f"    B_{n} = {peval(B[n], x)}")

# --------------------------------------------------------------------- step 8
# Cross-check against the primitive integer coefficient lists produced by the
# sympy route of `verify_appC_lean_certificate.py`.  Two computations that share
# no library agreeing on every coefficient is the strongest available check that
# the d_N, the recurrence, and the 3x3 determinant are all right.
print()
print("=== cross-check against the sympy route's primitive integer polynomials ===")
SYMPY_P1 = [1564638634496, -7040873855232, 13187668490752, -13299428393216,
            7801433467968, -2683718349088, 519418315616, -51207417456,
            2118238906, -24566373]
SYMPY_P3 = [1518058960310652800, -5313206361087284800, 7150424585710398688,
            -4593045561557784720, 1411098816109751144, -180205843150484396,
            6976576324954522, -50586330101619]


def primitive(P):
    """P rescaled to primitive integer coefficients, leading term first."""
    L = denom_lcm(P)
    ints = [int(c * L) for c in P]
    g = 0
    for c in ints:
        g = gcd(g, c)
    ints = [c // g for c in ints]
    if ints[-1] < 0:
        ints = [-c for c in ints]
    return ints[::-1]


for name, mine, theirs in (("P_(10,1)", P1, SYMPY_P1), ("P_(10,3)", P3, SYMPY_P3)):
    got = primitive(mine)
    sign = 1 if got == theirs else (-1 if [-c for c in got] == theirs else 0)
    assert sign != 0, f"{name}: primitive integer coefficients disagree"
    print(f"  {name}: all {len(theirs)} primitive integer coefficients agree "
          f"(overall sign {sign:+d}, a positive rescaling either way)")

# The sympy route's own witness triple for P_(10,1) inside the window, checked
# here against the Fraction-only polynomial.
for x, want in ((F(419, 500), -1), (F(21, 25), +1), (F(469, 500), -1)):
    got_sign = sgn(peval(P1, x))
    assert got_sign == want, (x, got_sign, want)
print("  the sympy route's window triple 419/500, 21/25, 469/500 reproduces "
      "signs (-,+,-)")

print()
print("=== Lean-ready summary ===")
print(f"  chain3 = {[str(x) for x in chain3]}")
print(f"  chain3 signs of D_(10,3) = {[sgn(peval(D3, x)) for x in chain3]}")
print(f"  window triple = {[str(x) for x in triple]}")
print(f"  window triple signs of B_10 = {[sgn(peval(B[10], x)) for x in triple]}")

print()
print("ALL PASS")
