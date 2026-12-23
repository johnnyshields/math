r"""Paper appendix B (Rational endpoint-order combinatorics) -- prop:app-L1-rational.

The proof of prop:app-L1-rational discards the degree-drop parameter with "That
parameter is Lebesgue-null, however, so it affects neither the L^1_loc limit nor
the distributional Laplacian".  The referee objects, correctly, that a null set
can carry a logarithmic singularity and hence an atom of the distributional
Laplacian, and asks for a local normal form: which root escapes, whether it is
selected, what it contributes to the selected product, and whether the potential
extends.

This script supplies exactly those four facts, which turn out to be short.

Q1  l(z) = [t^R] H_z = (1-z) C_R + z A_R is AFFINE in z with REAL coefficients,
    so the drop parameter is a single real point, and it is located exactly:
        a > b:  z_1 = 0            (structural endpoint, handled separately)
        b > a:  z_1 = 1            (structural endpoint, handled separately)
        a = b = R, R odd:   z_1 = P_beta/(P_beta + P_alpha) in (0,1)
        a = b = R, R even:  z_1 = P_beta/(P_beta - P_alpha) outside [0,1]
                            (and no drop at all when P_alpha = P_beta)
    with P_alpha = prod alpha_i, P_beta = prod beta_j.
Q2  the drop is harmful -- fewer than k+1 finite roots -- only when k = R-1, and
    for odd k that forces R EVEN, where Q1 puts z_1 outside [0,1].  So the
    harmful drop never meets (0,1), and lem:real-switching, applied on C \ R,
    never meets a real drop parameter at all.
Q3  the local normal form.  At the drop the escaping root is the LARGEST-modulus
    one, escaping like const/(z - z_1); the k selected roots stay in a fixed
    compact set; the selected product prod_{nu<=k} t_nu extends continuously and
    NONVANISHINGLY through z_1; hence U_{f,k} = -log|X_k(1/z)/a_k| is bounded
    near z_1 with no logarithmic singularity, and its distributional Laplacian
    carries no atom there.
Q4  the same three facts at a drop parameter that DOES lie in (0,1) (a = b = R
    with R odd), where the drop is harmless for the count but the potential
    claim still has to hold.

sympy exact for Q1 and Q2; mpmath at 50 digits for Q3 and Q4.
Companion prior-round scripts: check_root_subset_degree_drop.py (Q3 there locates
the drop) and check_confluence_amplitude_z0.py (Q2 there records the reality of
l(z)).  This script adds the escape/selection/potential half.
"""

import itertools

import mpmath as mp
import sympy as sp

mp.mp.dps = 50

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


t, z = sp.symbols("t z")

# ==================================================================== Q1
print("=" * 74)
print("Q1  l(z) = [t^R] H_z is affine with real coefficients; the drop parameter")
print("=" * 74)

for a, b in ((3, 3), (4, 4), (2, 4), (4, 2), (5, 5)):
    al = sp.symbols(f"al1:{a+1}", positive=True)
    be = sp.symbols(f"be1:{b+1}", positive=True)
    A = sp.expand(sp.prod([1 - u * t for u in al]))
    C = sp.expand(sp.prod([1 + v * t for v in be]))
    H = sp.expand((1 - z) * C + z * A)
    R = max(a, b)
    ell = sp.expand(sp.Poly(H, t).coeff_monomial(t**R))
    lin = sp.simplify(sp.diff(ell, z, 2)) == 0
    Pa, Pb = sp.prod(al), sp.prod(be)
    predicted = (1 - z) * (Pb if b == R else 0) + z * ((-1) ** a * Pa if a == R else 0)
    check(
        f"a={a} b={b}: l(z) = (1-z)C_R + z A_R, affine, real coefficients",
        lin and sp.simplify(sp.expand(ell - predicted)) == 0,
        f"l(z) = {ell}",
    )
    sols = sp.solve(sp.Eq(ell, 0), z)
    if a > b:
        ok = sols == [sp.Integer(0)]
        detail = "z_1 = 0"
    elif b > a:
        ok = sols == [sp.Integer(1)]
        detail = "z_1 = 1"
    else:
        zz = sp.simplify(sols[0])
        if R % 2 == 1:
            ok = sp.simplify(zz - Pb / (Pb + Pa)) == 0
            detail = f"z_1 = Pb/(Pb+Pa) in (0,1):  {zz}"
        else:
            ok = sp.simplify(zz - Pb / (Pb - Pa)) == 0
            detail = f"z_1 = Pb/(Pb-Pa) outside [0,1]:  {zz}"
    check(f"a={a} b={b}: the drop parameter is where Q1 predicts", ok, detail)

# a = b = R even: z_1 outside [0,1], on numeric instances
print("    numeric instances of a = b = R even:")
for Pa_, Pb_ in ((24, 5), (5, 24), (mp.mpf("1.5"), mp.mpf("0.4")), (mp.mpf("0.4"), mp.mpf("1.5"))):
    Pa_, Pb_ = mp.mpf(Pa_), mp.mpf(Pb_)
    z1 = Pb_ / (Pb_ - Pa_)
    check(
        f"      Pa={mp.nstr(Pa_,4)} Pb={mp.nstr(Pb_,4)}: z_1 outside [0,1]",
        not (0 <= z1 <= 1),
        f"z_1 = {mp.nstr(z1,10)}",
    )
# a = b = R odd: z_1 inside (0,1)
print("    numeric instances of a = b = R odd:")
for Pa_, Pb_ in ((24, 5), (5, 24), (mp.mpf("1.5"), mp.mpf("0.4"))):
    Pa_, Pb_ = mp.mpf(Pa_), mp.mpf(Pb_)
    z1 = Pb_ / (Pb_ + Pa_)
    check(
        f"      Pa={mp.nstr(Pa_,4)} Pb={mp.nstr(Pb_,4)}: z_1 in (0,1)",
        0 < z1 < 1,
        f"z_1 = {mp.nstr(z1,10)}",
    )

# ==================================================================== Q2
print()
print("=" * 74)
print("Q2  the drop is harmful only at k = R-1, which for odd k forces R even")
print("=" * 74)
harmful = []
for R in range(2, 13):
    for k in range(1, R, 2):          # odd k < R
        if R - 1 < k + 1:             # fewer than k+1 finite roots at the drop
            harmful.append((R, k))
check(
    "harmful (R, k) pairs are exactly R even with k = R-1",
    all(R % 2 == 0 and k == R - 1 for R, k in harmful) and harmful,
    f"{harmful}",
)
check(
    "every harmful pair has its drop parameter outside [0,1]",
    all(R % 2 == 0 for R, _ in harmful),
    "R even => z_1 = Pb/(Pb-Pa) not in [0,1] by Q1",
)

# ============================================================ symbol machinery


class Rational:
    def __init__(self, al, be):
        self.al = [mp.mpf(u) for u in al]
        self.be = [mp.mpf(v) for v in be]

    def _coeffs(self, rs, sign):
        c = [mp.mpf(1)]
        for r in rs:
            nc = [mp.mpf(0)] * (len(c) + 1)
            for i, ci in enumerate(c):
                nc[i] += ci
                nc[i + 1] += (sign * r) * ci
            c = nc
        return c

    def H(self, zv):
        ca, cc = self._coeffs(self.al, -1), self._coeffs(self.be, +1)
        d = max(len(ca), len(cc))
        ca += [mp.mpf(0)] * (d - len(ca))
        cc += [mp.mpf(0)] * (d - len(cc))
        return [(1 - zv) * cc[i] + zv * ca[i] for i in range(d)]

    def roots(self, zv, tol=mp.mpf(10) ** (-40)):
        ch = self.H(zv)
        while len(ch) > 1 and abs(ch[-1]) < tol:
            ch.pop()
        rs = mp.polyroots(list(reversed(ch)), maxsteps=600, extraprec=600)
        return sorted(rs, key=lambda r: abs(r))

    def selected_product(self, zv, k):
        v = mp.mpf(1)
        for u in self.roots(zv)[:k]:
            v *= u
        return v


def report_drop(al, be, k, label):
    sym = Rational(al, be)
    a, b = len(al), len(be)
    R = max(a, b)
    Pa = mp.mpf(1)
    for u in al:
        Pa *= mp.mpf(u)
    Pb = mp.mpf(1)
    for v in be:
        Pb *= mp.mpf(v)
    z1 = Pb / (Pb + Pa) if R % 2 else Pb / (Pb - Pa)
    print(f"    {label}: a=b=R={R}, k={k}, Pa={mp.nstr(Pa,6)}, Pb={mp.nstr(Pb,6)},"
          f" z_1={mp.nstr(z1,14)}")
    r1 = sym.roots(z1)
    check(f"      {label}: deg H drops by exactly one at z_1", len(r1) == R - 1,
          f"#finite roots = {len(r1)} (R = {R})")

    # the escaping root is the largest-modulus one and escapes like 1/(z - z_1).
    # Steps are relative to |z_1|, which is itself small here.
    scale = abs(z1)
    prev, mags, esc_ok = None, [], True
    for e in ("1e-4", "1e-6", "1e-8"):
        h = scale * mp.mpf(e)
        rr = sym.roots(z1 + h, tol=mp.mpf(0))
        big, others = abs(rr[-1]), abs(rr[-2])
        mags.append(big)
        if big <= 10 * others:
            esc_ok = False
        if prev is not None and not (50 < big / prev < 200):
            esc_ok = False
        prev = big
    check(f"      {label}: one root escapes like const/(z-z_1), and it is the largest",
          esc_ok, "|t_max| = " + ", ".join(mp.nstr(v, 6) for v in mags))

    # the k selected roots stay bounded, and the selected product is continuous
    vals = []
    for e in ("1e-4", "1e-6", "1e-8", "-1e-4", "-1e-6", "-1e-8"):
        h = scale * mp.mpf(e)
        vals.append(sym.selected_product(z1 + h, k))
    v0 = sym.selected_product(z1, k)
    # eq:Uk reads only the MODULUS of the selected product.  The complex product
    # can and does jump when z_1 happens to lie on Sigma_k, where the two
    # competing k-subsets are conjugate -- see verify_band_interval_and_selected_product.py.
    r1full = sym.roots(z1)
    # In the harmful case only k finite roots survive at z_1, so t_{k+1} is
    # infinite and the k | k+1 modulus gap is strict for trivial reasons.
    on_sigma = len(r1full) > k and abs(abs(r1full[k]) - abs(r1full[k - 1])) < mp.mpf(
        "1e-20"
    ) * abs(r1full[k - 1])
    spread = max(abs(abs(v) - abs(v0)) for v in vals)
    check(f"      {label}: |X_k| continuous and nonzero at z_1"
          + ("  [z_1 lies on Sigma_k: the complex product is two-valued there]" if on_sigma else ""),
          spread < mp.mpf("1e-3") * abs(v0) and abs(v0) > mp.mpf("1e-20"),
          f"|X_k(1/z_1)| = {mp.nstr(abs(v0),10)}, max deviation {mp.nstr(spread,4)}")

    # no logarithmic singularity: -log|selected product| is bounded nearby
    ubound = max(abs(mp.log(abs(v))) for v in vals + [v0])
    check(f"      {label}: -log|X_k| bounded near z_1, so no atom in its Laplacian",
          ubound < mp.mpf(50), f"max |log|X_k|| = {mp.nstr(ubound,8)}")

    # the escaping root is NOT selected: k < number of bounded roots
    check(f"      {label}: the escaping root is not selected (k <= R-1 bounded roots)",
          k <= R - 1, f"k = {k} <= R-1 = {R-1}")


# ==================================================================== Q3
print()
print("=" * 74)
print("Q3  local normal form at a harmful drop:  R even, k = R-1, z_1 off [0,1]")
print("=" * 74)
# a = b = R = 4, k = 3 = R-1: the count really does fall to k at the drop.
report_drop([4, 3, 2, 1], [mp.mpf(1) / 2, mp.mpf(1) / 3, mp.mpf(1) / 4, mp.mpf(1) / 5], 3, "R=4 k=3")

# ==================================================================== Q4
print()
print("=" * 74)
print("Q4  the same at a drop parameter inside (0,1):  R odd, k <= R-2")
print("=" * 74)
report_drop([3, 2, 1], [mp.mpf(1) / 2, mp.mpf(1) / 3, mp.mpf(1) / 4], 1, "R=3 k=1")
report_drop([5, 4, 3, 2, 1], [mp.mpf(1) / 2, mp.mpf(1) / 3, mp.mpf(1) / 4,
                              mp.mpf(1) / 5, mp.mpf(1) / 6], 3, "R=5 k=3")

print()
if FAIL:
    print(f"FAILURES: {FAIL}")
    raise SystemExit(1)
print("ALL ASSERTIONS PASSED.")
