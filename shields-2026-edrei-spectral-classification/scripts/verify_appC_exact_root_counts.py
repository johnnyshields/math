r"""Paper appendix C (`app:operators`), `prop:app-cross-rank` -- the *exact* degree
and root counts behind the Lean formalization's pigeonhole.

`verify_appC_cross_rank_lean_data.py` supplies the sign chain that brackets the
zeros of P_(10,3) and the three window points at which B_10 alternates.  That
chain proves "at least two" zeros of P_(10,1) inside the window and only bounds
the degree of P_(10,3) from above.  Upgrading both to exact counts needs two
further facts, which this script certifies:

  * deg P_(10,1) = 9 and deg P_(10,3) = 7 exactly.  The first is the leading
    coefficient of the pencil, coeff_n B_n = d_1^n = 4^10, so B_10 has degree 10
    and P_(10,1) = B_10/p has degree 9.  The second is the pigeonhole against
    the seven zeros of P_(10,3) already bracketed.

  * seven distinct zeros of P_(10,1) lie *outside* the window, in brackets whose
    endpoints avoid the whole region (4/5, 24/25) where the two window-defining
    zeros r5, r6 of P_(10,3) are known to sit.  With deg P_(10,1) = 9 that caps
    the window at two zeros, so the two already exhibited are all of them.

Every sign is computed in exact rational arithmetic (`fractions.Fraction`), so
the brackets are certificates rather than numerical estimates: the Lean proof
re-derives the same signs through its `norm_num` chains.
"""

from fractions import Fraction as F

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


# --------------------------------------------------------------------- step 1
d = [dcoef(N) for N in range(15)]
assert d[0] == 1
assert d[1:6] == [F(4), F(8), F(80, 7), F(96, 7), F(3264, 217)], d[1:6]

# B_0 = 1;  B_n = p sum_{j=1}^{n} (-1)^{j+1} d_j B_{n-j}
B = [[F(1)]]
for n in range(1, 13):
    acc = [F(0)]
    for j in range(1, n + 1):
        acc = padd(acc, pscale(F((-1) ** (j + 1)) * d[j], B[n - j]))
    B.append(ptrim([F(0)] + acc))          # multiply by p

assert B[10][0] == 0, "B_10 must vanish at p = 0"
P1 = ptrim(B[10][1:])                      # P_(10,1) = B_10 / p

M = [[B[10 - (i + 1) + (j + 1)] for j in range(3)] for i in range(3)]
D3 = [F(0)]
for perm, s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
                ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
    D3 = padd(D3, pscale(F(s), pmul(pmul(M[0][perm[0]], M[1][perm[1]]), M[2][perm[2]])))
D3 = ptrim(D3)
assert D3[:3] == [F(0), F(0), F(0)], "D_(10,3) must carry the factor p^3"
P3 = ptrim(D3[3:])                         # P_(10,3) = D_(10,3) / p^3

# --------------------------------------------------------------------- step 2
print("=== exact degrees ===")
print(f"  deg B_10     = {deg(B[10])}")
print(f"  deg P_(10,1) = {deg(P1)}")
print(f"  deg P_(10,3) = {deg(P3)}")

assert deg(B[10]) == 10, "B_10 must have degree exactly 10"
assert deg(P1) == 9, "P_(10,1) must have degree exactly 9"
assert deg(P3) == 7, "P_(10,3) must have degree exactly 7"

# The Lean route to deg B_10 = 10 is `pencilPoly_coeff_self`: coeff_n B_n = d_1^n.
assert B[10][10] == d[1] ** 10, "leading coefficient of B_10 must be d_1^10"
assert d[1] ** 10 == F(4) ** 10 == F(1048576), "d_1^10 = 4^10"
print(f"  leading coeff of B_10 = d_1^10 = 4^10 = {B[10][10]}")

# --------------------------------------------------------------------- step 3
# Locate every real zero of P_(10,1) by an exact sign scan.  A degree-9
# polynomial has at most 9 real zeros, so 9 sign changes account for all of them
# and each bracket holds exactly one.
print()
print("=== sign scan for P_(10,1) on a rational grid ===")

GRID_DEN = 2048
grid = [F(i, GRID_DEN) for i in range(1, 4 * GRID_DEN + 1)]   # (0, 2]

# A grid point can itself be an exact zero -- p = 1/2 is, being the self-dual
# point of the model -- so record those separately from the sign changes.
exact = [x for x in grid if peval(P1, x) == 0]
changes = []
prev_x, prev_s = None, 0
for x in grid:
    s = sgn(peval(P1, x))
    if s == 0:
        prev_x, prev_s = None, 0
        continue
    if prev_s != 0 and s != prev_s:
        changes.append((prev_x, x))
    prev_x, prev_s = x, s

print(f"  {len(exact)} exact grid zeros, {len(changes)} sign changes "
      f"on (0, 2] at denominator {GRID_DEN}")
for x in exact:
    print(f"    exact zero at {x}   ~ {float(x):.6f}")
for a, b in changes:
    print(f"    zero in ({a}, {b})   ~ {float(a):.6f} .. {float(b):.6f}")

assert exact == [F(1, 2)], f"expected p = 1/2 as the only exact grid zero, got {exact}"
assert len(exact) + len(changes) == 9, (
    f"expected 9 real zeros of P_(10,1), found {len(exact) + len(changes)}")
print("  9 located zeros = deg P_(10,1): every zero is real and located")

# --------------------------------------------------------------------- step 4
# The window is (r5, r6) with r5 in (4/5, 41/50) and r6 in (47/50, 24/25).  A
# zero of P_(10,1) is provably outside the window as soon as its bracket lies in
# (0, 4/5) or in (24/25, oo).
LO, HI = F(4, 5), F(24, 25)

outside = [(a, b) for a, b in changes if b <= LO or a >= HI]
outside_exact = [x for x in exact if x <= LO or x >= HI]
inside = [(a, b) for a, b in changes if a >= F(41, 50) and b <= F(47, 50)]
print()
print("=== window separation ===")
print(f"  r5 lies in (4/5, 41/50) = ({float(LO):.4f}, {float(F(41,50)):.4f})")
print(f"  r6 lies in (47/50, 24/25) = ({float(F(47,50)):.4f}, {float(HI):.4f})")
print(f"  {len(outside)} zeros bracketed clear of (4/5, 24/25)")
print(f"  {len(outside_exact)} exact zeros clear of (4/5, 24/25): {outside_exact}")
print(f"  {len(inside)} zeros bracketed strictly inside (41/50, 47/50)")

assert len(outside) + len(outside_exact) == 7, (
    f"need 7 zeros outside the window, got {len(outside) + len(outside_exact)}")
assert len(inside) == 2, f"need 2 zeros inside the window, got {len(inside)}"
assert len(outside) + len(outside_exact) + len(inside) == 9, "the 9 zeros must split 7 + 2"

# --------------------------------------------------------------------- step 5
# Round each outside bracket out to small-denominator endpoints, which is what
# the Lean `norm_num` chain evaluates.  Endpoints stay clear of (4/5, 24/25).
def widen(a, b, den):
    """Smallest bracket with denominator `den` containing (a, b)."""
    lo = F(int(a * den), den)
    hi = F(-((-b * den) // 1), den)
    return lo, hi


print()
print("=== Lean-ready brackets for P_(10,1) (sign of B_10 = p P_(10,1)) ===")
chain = []
for a, b in outside:
    for den in (2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048):
        lo, hi = widen(a, b, den)
        if lo <= F(0):
            continue
        if not (hi <= LO or lo >= HI):
            continue
        sl, sh = sgn(peval(P1, lo)), sgn(peval(P1, hi))
        if sl != 0 and sh != 0 and sl != sh:
            chain.append((lo, hi, sl, sh))
            break
    else:
        raise AssertionError(f"no small-denominator bracket for ({a}, {b})")

for lo, hi, sl, sh in chain:
    print(f"    P_(10,1) sign {sl:+d} at {lo}   ->   {sh:+d} at {hi}")
for x in outside_exact:
    print(f"    P_(10,1) exact zero at {x} (no bracket needed)")

assert len(chain) + len(outside_exact) == 7, (
    "seven located zeros outside the window required")

# every bracket endpoint is a point the Lean file evaluates, so record the
# full ordered list of evaluation points and their B_10 signs
points = sorted({p for lo, hi, _, _ in chain for p in (lo, hi)})
print()
print("  ordered evaluation points and sign of P_(10,1):")
for p in points:
    print(f"    p = {str(p):<12} sign {sgn(peval(P1, p)):+d}")

# the brackets must be pairwise disjoint, else they do not certify 7 *distinct*
# zeros
for i in range(len(chain) - 1):
    assert chain[i][1] <= chain[i + 1][0], (
        f"brackets {chain[i][:2]} and {chain[i+1][:2]} overlap")
print("  the seven brackets are pairwise disjoint: seven distinct zeros")

# --------------------------------------------------------------------- step 6
# The two window zeros the Lean file already exhibits, for completeness.
print()
print("=== the two window zeros (already in the Lean file) ===")
for p in (F(53, 64), F(7, 8), F(15, 16)):
    print(f"    p = {str(p):<8} sign of P_(10,1) = {sgn(peval(P1, p)):+d}")
assert sgn(peval(P1, F(53, 64))) == -1
assert sgn(peval(P1, F(7, 8))) == +1
assert sgn(peval(P1, F(15, 16))) == -1
assert F(41, 50) < F(53, 64) and F(15, 16) < F(47, 50), (
    "the window triple must sit strictly inside (41/50, 47/50)")

# --------------------------------------------------------------------- step 7
# The pigeonhole, stated as the Lean proof runs it.
print()
print("=== pigeonhole ===")
n_out = len(chain) + len(outside_exact)
print(f"  deg P_(10,1) = 9, so P_(10,1) has at most 9 distinct zeros")
print(f"  {n_out} distinct zeros are located outside the window")
print(f"  2 distinct zeros are exhibited inside the window")
print(f"  a third window zero would give {n_out + 3} > 9 distinct zeros")
assert n_out + 3 > 9, "the pigeonhole must actually bind"
print("  => exactly two zeros of P_(10,1) in the window")

print()
print("=== pigeonhole for deg P_(10,3) = 7 ===")
print("  seven distinct zeros of P_(10,3) are bracketed (six by sign change,")
print("  one exactly at the self-dual point p = 1/2), and deg P_(10,3) <= 7")
print("  from the pencil window bound, so deg P_(10,3) = 7 exactly")
assert sgn(peval(P3, F(1, 2))) == 0, "p = 1/2 must be an exact zero of P_(10,3)"
p3_chain = [F(1, 128), F(1, 32), F(1, 8), F(1, 4), F(4, 5), F(41, 50),
            F(47, 50), F(24, 25), F(127, 128)]
p3_signs = [sgn(peval(P3, x)) for x in p3_chain]
assert p3_signs == [-1, 1, -1, 1, -1, 1, 1, -1, 1], p3_signs
print(f"  chain signs of P_(10,3) reproduce the Lean file: {p3_signs}")


# --------------------------------------------------------------------- step 8
# The two chains the Lean file actually evaluates.  Both are shortened relative
# to the scan above: a bracket may skip a grid point whose sign repeats, and the
# exact zero at p = 1/2 is absorbed into a bracket (3/8, 5/8) rather than
# evaluated on the nose, which saves an evaluation and a sign-transfer lemma.
print()
print("=== the chains the Lean file evaluates ===")

# P_(10,3): nine points, seven brackets.  The evaluation runs through
# D_(10,3) = p^3 P_(10,3), so the recurrence is needed up to B_12.
LEAN3 = [F(1, 128), F(1, 32), F(1, 8), F(1, 4), F(4, 5), F(41, 50),
         F(47, 50), F(24, 25), F(127, 128)]
LEAN3_BRACKETS = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (7, 8)]

s3 = [sgn(peval(P3, x)) for x in LEAN3]
print(f"  P_(10,3) at {[str(x) for x in LEAN3]}")
print(f"           = {s3}")
assert s3 == [-1, 1, -1, 1, -1, 1, 1, -1, 1], s3
for i, j in LEAN3_BRACKETS:
    assert s3[i] * s3[j] < 0, f"({LEAN3[i]}, {LEAN3[j]}) is not a sign change"
assert len(LEAN3_BRACKETS) == 7
# pairwise disjoint as open intervals, hence seven distinct zeros
for k in range(len(LEAN3_BRACKETS) - 1):
    assert LEAN3[LEAN3_BRACKETS[k][1]] <= LEAN3[LEAN3_BRACKETS[k + 1][0]]
print(f"  {len(LEAN3_BRACKETS)} disjoint brackets from {len(LEAN3)} evaluations"
      f"  =>  deg P_(10,3) = 7 against the bound deg <= 7")

# P_(10,1): twelve points, nine brackets -- seven outside the window, two in.
LEAN1_OUT = [F(1, 64), F(1, 32), F(1, 8), F(1, 4), F(3, 8), F(5, 8), F(3, 4),
             F(31, 32), F(1)]
LEAN1_OUT_BRACKETS = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 8)]
LEAN1_IN = [F(53, 64), F(7, 8), F(15, 16)]

s1 = [sgn(peval(P1, x)) for x in LEAN1_OUT]
print(f"  P_(10,1) at {[str(x) for x in LEAN1_OUT]}")
print(f"           = {s1}")
assert s1 == [-1, 1, -1, 1, -1, 1, -1, -1, 1], s1
for i, j in LEAN1_OUT_BRACKETS:
    assert s1[i] * s1[j] < 0, f"({LEAN1_OUT[i]}, {LEAN1_OUT[j]}) is not a sign change"
assert len(LEAN1_OUT_BRACKETS) == 7
for k in range(len(LEAN1_OUT_BRACKETS) - 1):
    assert LEAN1_OUT[LEAN1_OUT_BRACKETS[k][1]] <= LEAN1_OUT[LEAN1_OUT_BRACKETS[k + 1][0]]
# every outside bracket must clear the region (4/5, 24/25) holding r5 and r6
for i, j in LEAN1_OUT_BRACKETS:
    lo, hi = LEAN1_OUT[i], LEAN1_OUT[j]
    assert hi <= LO or lo >= HI, f"bracket ({lo}, {hi}) meets the window region"

s1in = [sgn(peval(P1, x)) for x in LEAN1_IN]
print(f"  P_(10,1) at {[str(x) for x in LEAN1_IN]} = {s1in}")
assert s1in == [-1, 1, -1], s1in
assert LO < F(53, 64) and F(15, 16) < HI, "the window triple must clear (4/5, 24/25)"
# the nine zeros are strictly ordered, which is what the card-9 chain needs
assert LEAN1_OUT[6] <= F(53, 64), "s6's bracket must end at or below 53/64"
assert F(15, 16) <= LEAN1_OUT[7], "v's bracket must end at or below 31/32"
print(f"  {len(LEAN1_OUT_BRACKETS)} disjoint brackets outside + 2 inside = 9 = deg P_(10,1)")
print("  => the nine zeros are exactly located and strictly ordered:")
print("     s1 < s2 < s3 < s4 < s5 < s6 < u < v < s7")

print()
print("ALL PASS")
