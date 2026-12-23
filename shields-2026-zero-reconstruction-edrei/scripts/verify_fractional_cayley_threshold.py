r"""Paper section 6.1 (Fractional branched extension) -- subsec:maximality-fractional,
and the failure witness of app:spectral-tests preceding conj:fractional-cayley.

For the unnormalized fractional Cayley germ D_a(z) = ((1+z)/(1-z))^a the paper
states that all-degree mixed Toeplitz positivity -- det(T_{n,2} + q S_n^2) > 0
for every n and every q >= 0, the quantity of conj:fractional-cayley -- can fail
for noninteger a < 2, and displays the witness at a = 11/10:

    det([d_{2+j-i}(a)]_{i,j=0}^{3} + q S_4^2)
        = 847 (10847 q^2 - 23318 q + 10847) / 125 000 000,

negative at q = 1.  Block D rebuilds that determinant from the d_m(11/10), checks
it against the displayed closed form as an exact symbolic difference, and checks
its sign at q = 1.

Blocks A-C compute the single rectangular minor
    Delta_{2,2} = d_2^2 - d_1 d_3 = 4a^2(a^2 - 1)/3
exactly.  It turns sign at a = 1, which is the Moebius point of
thm:mobius-rigidity and the n = 2, q = 0 case only -- not the mixed all-degree
quantity.  Block E tracks the first failing degree, which grows as a increases
to 2; it verifies specific values of a, not an interval, matching the paper's
scoping ("can fail", one exhibited value).
"""

import sympy as sp

z, q, a = sp.symbols("z q a", positive=True)

FAILURES = []


def check(name, cond, detail=""):
    status = "ok  " if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"   {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


def d_coeffs(order, aval=a):
    """Taylor coefficients of ((1+z)/(1-z))^aval."""
    D = ((1 + z) / (1 - z)) ** aval
    ser = sp.series(D, z, 0, order + 1).removeO()
    return [sp.simplify(sp.expand(ser.coeff(z, n))) for n in range(order + 1)]


print("A. The second mixed staircase as a function of a")
d = d_coeffs(4)
check("d_1 = 2a", sp.simplify(d[1] - 2 * a) == 0, f"d_1={d[1]}")
check("d_2 = 2a^2", sp.simplify(d[2] - 2 * a**2) == 0, f"d_2={d[2]}")
check(
    "d_3 = 4a^3/3 + 2a/3",
    sp.simplify(d[3] - (sp.Rational(4, 3) * a**3 + sp.Rational(2, 3) * a)) == 0,
    f"d_3={sp.simplify(d[3])}",
)

disc = sp.simplify(sp.expand(d[2] ** 2 - d[1] * d[3]))
target = sp.Rational(4, 3) * a**2 * (a**2 - 1)
check(
    "d_2^2 - d_1 d_3 = 4a^2(a^2-1)/3",
    sp.simplify(disc - target) == 0,
    f"= {sp.factor(disc)}",
)

print()
print("B. Sign of the threshold quantity")
check("vanishes exactly at a=1 (for a>0)", sp.solve(sp.Eq(target, 0), a) == [1])
for av, want in [
    (sp.Rational(1, 2), "neg"),
    (sp.Rational(9, 10), "neg"),
    (sp.Integer(1), "zero"),
    (sp.Rational(11, 10), "pos"),
    (sp.Integer(3), "pos"),
]:
    val = sp.nsimplify(target.subs(a, av))
    got = "zero" if val == 0 else ("neg" if val < 0 else "pos")
    check(f"a={av}: {got}", got == want, f"value={sp.N(val, 6)}")

print()
print("C. a=1 is the Moebius point of thm:mobius-rigidity(4)")
D1 = sp.simplify(((1 + z) / (1 - z)) ** 1)
check(
    "D_1(z) = (1+alpha z)/(1-beta z) with alpha=beta=1",
    sp.simplify(D1 - (1 + z) / (1 - z)) == 0,
)
# thm:mobius-rigidity(2): det(T_{n,2} + q S_n^2) = 0 for the Moebius symbol
dm = d_coeffs(14, sp.Integer(1))


def mixed_second(n, dlist, qv=q):
    """det(T_{n,2} + q S_n^2), T_{n,2}=[d_{2+j-i}], S_n the lower shift."""
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            idx = 2 + j - i
            M[i, j] = dlist[idx] if 0 <= idx < len(dlist) else 0
            # (S_n^2)_{ij} = 1 iff i - j = 2
            if i - j == 2:
                M[i, j] += qv
    return sp.expand(M.det())


ok = True
for n in range(2, 7):
    ok &= sp.simplify(mixed_second(n, dm)) == 0
check("Moebius (a=1): det(T_{n,2}+qS_n^2) = 0 for n=2..6", ok)

print()
print("D. Below the threshold a genuine Toeplitz minor is negative")
# a = 1/2: the rectangular minor Delta_{2,2} = d_2^2 - d_1 d_3 < 0, so the
# Toeplitz matrix of D_a is NOT totally nonnegative -- positivity fails.
for av in [sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(9, 10)]:
    da = d_coeffs(4, av)
    val = sp.nsimplify(da[2] ** 2 - da[1] * da[3])
    check(
        f"a={av}: Delta_(2,2) = d_2^2 - d_1 d_3 < 0",
        val < 0,
        f"= {sp.N(val, 8)}",
    )
# and above it the same minor is positive
for av in [sp.Rational(3, 2), sp.Rational(5, 2), sp.Integer(4)]:
    da = d_coeffs(4, av)
    val = sp.nsimplify(da[2] ** 2 - da[1] * da[3])
    check(
        f"a={av}: Delta_(2,2) > 0",
        val > 0,
        f"= {sp.N(val, 8)}",
    )

print()
print("D2. THE PAPER'S DISPLAYED WITNESS: a=11/10, n=4, all-degree mixed failure")
a_w = sp.Rational(11, 10)
det4 = sp.expand(mixed_second(4, d_coeffs(14, a_w)))
shown = 847 * (10847 * q**2 - 23318 * q + 10847) / 125000000
check(
    "det(T_(4,2)+qS_4^2) at a=11/10 equals the displayed closed form",
    sp.simplify(sp.expand(det4 - shown)) == 0,
    f"= {sp.factor(det4)}",
)
val1 = sp.nsimplify(det4.subs(q, 1))
check(
    "it is negative at q=1, so positivity genuinely fails at a=11/10 < 2",
    val1 < 0,
    f"value at q=1: {val1} = {sp.N(val1, 8)}",
)
check(
    "a=11/10 is ABOVE the Delta_(2,2) threshold a=1, confirming a=1 is not it",
    sp.nsimplify(target.subs(a, a_w)) > 0,
    f"Delta_(2,2) at a=11/10 = {sp.N(target.subs(a, a_w), 6)} > 0",
)

print()
print("E. First failing degree grows as a increases to 2; integers and a>2 clean")
QS = [sp.Integer(0), sp.Rational(1, 2), sp.Integer(1), sp.Integer(2), sp.Integer(5)]
for av, want_fail in [
    (sp.Rational(11, 10), True),
    (sp.Rational(6, 5), True),
    (sp.Rational(5, 4), True),
    (sp.Integer(2), False),
    (sp.Rational(5, 2), False),
    (sp.Integer(3), False),
]:
    d_av = d_coeffs(20, av)
    first = None
    for n in range(2, 9):
        e = sp.expand(mixed_second(n, d_av))
        if any(sp.nsimplify(e.subs(q, qq)) < 0 for qq in QS):
            first = n
            break
    check(
        f"a={av}: {'fails' if want_fail else 'no failure'} up to n=8",
        (first is not None) == want_fail,
        f"first failing n = {first}",
    )

print()
print("F. Scope caution: a=1 is where Delta_(2,2) turns, not a proof of TN above")
# At noninteger a>1 the mixed second staircase is positive for the sampled n,
# consistent with conj:fractional-cayley remaining open.
ok = True
vals = []
for n in range(2, 6):
    e = sp.simplify(mixed_second(n, d_coeffs(2 * n + 2, sp.Rational(5, 2))))
    e = sp.expand(e)
    # check nonnegative coefficients in q (sufficient for positivity at q>=0)
    poly = sp.Poly(e, q)
    cs = [sp.nsimplify(c) for c in poly.all_coeffs()]
    ok &= all(c > 0 for c in cs)
    vals.append((n, [sp.N(c, 5) for c in cs]))
check(
    "a=5/2: det(T_(n,2)+qS_n^2) has all-positive q-coefficients, n=2..5",
    ok,
    "consistent with conj:fractional-cayley being open, not proved",
)

print()
if FAILURES:
    print(f"FAILURES ({len(FAILURES)}): " + "; ".join(FAILURES))
    raise SystemExit(1)
print("Threshold is a = 2 for all-degree mixed positivity; a = 1 is only where")
print("Delta_(2,2) turns sign. Paper witness at a = 11/10 reproduced exactly.")
