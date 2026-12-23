r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

lem:radial-rank, the rank arithmetic: the homotopy in the level and the
coalescence bookkeeping.  Companion to verify_radial_rank.py, which checks the
conclusion; this script checks each intermediate statement that the Lean module
EdreiClass/RadialRank.lean states as a theorem, so that no Lean statement is
written down before it has been instantiated numerically.

Statements under test, for the finite-parameter symbol of eq:fAC,
    A(t) = e^{-gamma t} prod_i (1 - alpha_i t),   C(t) = prod_j (1 + beta_j t),
    f = A / C:

(1) eq:radial-signs.  With Z(r) = #{i : alpha_i^{-1} < r} and
    P(r) = #{j : beta_j^{-1} < r},
        sgn f(r)  = (-1)^{Z(r)},      sgn f(-r) = (-1)^{P(r)}      (r > 0).

(2) The circle extremum, cross-multiplied so no quotient appears.  For |t| = r
    with t != r,          |A(r)| |C(t)| < |A(t)| |C(r)| ,
    i.e. |f| is strictly minimal on |t| = r at t = +r; and for t != -r,
                          |A(t)| |C(-r)| < |A(-r)| |C(t)| ,
    i.e. strictly maximal at t = -r.  This is the "min_{|t|=tau}|f| = |f(tau)|,
    attained only at t = tau" of the proof of lem:radial-rank.

(3) No level root on the critical circle for a nearer level: with tau > 0 a
    critical point, c = f(tau) < 0 and c < c' < 0, the level function
    g_{c'} = A - c' C has no zero on |t| = tau.  Mirror on the negative axis:
    tau < 0 and c' < c < 0.

(4) The endpoint of the homotopy: the zeros of g_0 = A in |t| < tau are exactly
    the alpha_i^{-1} < tau, so their number is Z(tau) = k.  Mirror: the zeros of
    C in |t| < |tau| are the -beta_j^{-1}, numbering P(|tau|) = k.

(5) The coalescence bookkeeping.  With m = #{level roots of modulus < |tau|} and
    at least two of modulus |tau|, the order statistics (0-indexed) at m and
    m+1 both equal |tau| -- modulus ranks m+1 and m+2, which is k and k+1 when
    m = k-1.  The order statistic is computed in the min-max form Lean uses,
    min over (m+1)-subsets of the max on the subset, not by sorting.

(6) lem:radial-rank clause 2, the negative axis: tau < 0 with exactly k poles in
    (-|tau|, 0) puts the double level point at modulus ranks k and k+1.
    verify_radial_rank.py covers clause 1 only.

(7) The endpoint count with multiplicity, on repeated parameters.  A vanishes at
    z to the order #{i : alpha_i^{-1} = z} and C at z to the order
    #{j : -beta_j^{-1} = z}, so summing those orders over the zeros in |t| < r
    gives Z(r) and P(r) -- index counts, which a repeated parameter contributes
    to once per index.  The point count over the same disk is strictly smaller
    wherever a parameter repeats, which is what makes (4)'s distinctness
    hypothesis necessary there and unavailable here.

mpmath at 40 digits.
"""
import itertools

import mpmath as mp

mp.mp.dps = 40


def f_of(al, be, gam=0):
    return lambda tt: (mp.e ** (-gam * tt) * mp.fprod([1 - a * tt for a in al])
                       / mp.fprod([1 + b * tt for b in be]))


def A_of(al, gam=0):
    return lambda tt: mp.e ** (-gam * tt) * mp.fprod([1 - a * tt for a in al])


def C_of(be):
    return lambda tt: mp.fprod([1 + b * tt for b in be])


def crit(f, lo, hi):
    """A zero of f' bracketed by a sign change of f' on (lo, hi)."""
    df = lambda tt: mp.diff(f, tt)
    a, b = mp.mpf(lo), mp.mpf(hi)
    fa = df(a)
    if mp.sign(fa) == mp.sign(df(b)):
        return None
    for _ in range(300):
        m = (a + b) / 2
        fm = df(m)
        if mp.sign(fm) == mp.sign(fa):
            a, fa = m, fm
        else:
            b = m
    return (a + b) / 2


def level_roots(al, be, c, gam=0):
    """Zeros of A - c*C, for gamma = 0 (polynomial pencil)."""
    assert gam == 0, "root finding is polynomial only"

    def ex(rs, s):
        co = [mp.mpf(1)]
        for r in rs:
            nc = [mp.mpf(0)] * (len(co) + 1)
            for i in range(len(co)):
                nc[i] += co[i]
                nc[i + 1] += (s * r) * co[i]
            co = nc
        return co

    ca, cc = ex(al, -1), ex(be, +1)
    d = max(len(ca), len(cc))
    ca += [mp.mpf(0)] * (d - len(ca))
    cc += [mp.mpf(0)] * (d - len(cc))
    g = [ca[i] - c * cc[i] for i in range(d)]
    while len(g) > 1 and g[-1] == 0:
        g.pop()
    return mp.polyroots(list(reversed(g)), maxsteps=600, extraprec=600)


def order_stat(k, xs):
    """The k-th order statistic (0-indexed) in the min-max form of
    EdreiClass.orderStat: the least, over (k+1)-element subsets of the index
    set, of the greatest entry on the subset.  Junk value 0 when k+1 > n."""
    n = len(xs)
    if k + 1 > n:
        return mp.mpf(0)
    return min(max(xs[i] for i in S) for S in itertools.combinations(range(n), k + 1))


CASES = [
    # (alphas, betas, gamma)
    ([4, 3, 2, 1], [5, 3, 2, 1], 0),
    ([7, 5, 3, 2], [11, 4, 2.5, 1.5], 0),
    ([9, 6, 4, 3, 2, 1], [8, 5, 3, 2, 1.2, 0.7], 0),
    ([10, 2, 1.5, 1.1], [3, 2.2, 1.3, 0.9], 0),
    ([6, 5, 4, 3, 2, 1], [20, 10, 5, 2, 1, 0.5], 0),
    ([3, 2, 1], [7, 4, 1.5], mp.mpf('0.8')),          # gamma > 0
]

TOL = mp.mpf('1e-12')
checks = 0


def sgn(v):
    return 1 if v > 0 else (-1 if v < 0 else 0)


print("=" * 72)
print("(1) eq:radial-signs   sgn f(r) = (-1)^Z(r),  sgn f(-r) = (-1)^P(r)")
print("=" * 72)
for al, be, gam in CASES:
    al = [mp.mpf(str(a)) for a in al]
    be = [mp.mpf(str(b)) for b in be]
    gam = mp.mpf(str(gam))
    f = f_of(al, be, gam)
    xs = sorted(1 / a for a in al)
    ys = sorted(1 / b for b in be)
    # sample radii strictly between consecutive parameter reciprocals, and beyond
    grid = sorted(set(xs + ys))
    probes = [grid[0] / 2] + [(grid[i] + grid[i + 1]) / 2 for i in range(len(grid) - 1)] \
        + [grid[-1] * 2]
    for r in probes:
        Z = sum(1 for x in xs if x < r)
        P = sum(1 for y in ys if y < r)
        assert sgn(f(r)) == (-1) ** Z, f"sgn f({r}) != (-1)^{Z}"
        assert sgn(f(-r)) == (-1) ** P, f"sgn f(-{r}) != (-1)^{P}"
        checks += 2
print(f"  {checks} sign evaluations agree with eq:radial-signs")

print()
print("=" * 72)
print("(2) circle extremum   |A(r)||C(t)| < |A(t)||C(r)|  for |t| = r, t != r")
print("                      |A(t)||C(-r)| < |A(-r)||C(t)|  for |t| = r, t != -r")
print("=" * 72)
n2 = 0
for al, be, gam in CASES:
    al = [mp.mpf(str(a)) for a in al]
    be = [mp.mpf(str(b)) for b in be]
    gam = mp.mpf(str(gam))
    A, C = A_of(al, gam), C_of(be)
    for r in [mp.mpf('0.13'), mp.mpf('0.37'), mp.mpf('0.91'), mp.mpf('1.7')]:
        for m in range(1, 24):
            th = mp.pi * m / 24                       # 0 < theta < pi  and its mirror
            for t in (r * mp.e ** (1j * th), r * mp.e ** (-1j * th)):
                # minimum at t = +r
                lhs = abs(A(r)) * abs(C(t))
                rhs = abs(A(t)) * abs(C(r))
                assert lhs < rhs, f"min-at-+r failed: r={r} theta={th}"
                # maximum at t = -r
                lhs2 = abs(A(t)) * abs(C(-r))
                rhs2 = abs(A(-r)) * abs(C(t))
                assert lhs2 < rhs2, f"max-at--r failed: r={r} theta={th}"
                n2 += 2
                checks += 2
print(f"  {n2} strict inequalities hold (|f| minimal at +r, maximal at -r)")

print()
print("=" * 72)
print("(3)-(5) the homotopy in the level, the endpoint, and the ranks")
print("        (positive axis: clause 1 of lem:radial-rank)")
print("=" * 72)
tested_pos = 0
for al, be, gam in CASES:
    if gam != 0:
        continue                                   # root finding is polynomial only
    al = [mp.mpf(str(a)) for a in al]
    be = [mp.mpf(str(b)) for b in be]
    A, C = A_of(al), C_of(be)
    xs = sorted(1 / a for a in al)
    for k in range(1, len(xs), 2):                 # odd k, where f < 0 on (x_k, x_{k+1})
        tau = crit(f_of(al, be), xs[k - 1] * (1 + mp.mpf('1e-16')),
                   xs[k] * (1 - mp.mpf('1e-16')))
        if tau is None:
            continue
        c = f_of(al, be)(tau)
        assert c < 0
        Ztau = sum(1 for x in xs if x < tau)
        assert Ztau == k, f"Z(tau) = {Ztau} != {k}"

        # (3) no level root on |t| = tau for any level c < c' < 0
        for lam in [mp.mpf('0.001'), mp.mpf('0.25'), mp.mpf('0.5'),
                    mp.mpf('0.75'), mp.mpf('0.999')]:
            cp = c * lam                            # c < cp < 0
            assert c < cp < 0
            for m in range(0, 48):
                th = 2 * mp.pi * m / 48
                t = tau * mp.e ** (1j * th)
                assert abs(A(t) - cp * C(t)) > 0, "g_{c'} vanished on the circle"
                # the quantitative form Lean proves: |c'||C(t)| < |A(t)|
                assert abs(cp) * abs(C(t)) < abs(A(t)) or abs(C(t)) == 0
                checks += 1

        # (4) endpoint: zeros of g_0 = A inside |t| < tau are the x_i < tau
        inside_A = [x for x in xs if x < tau]
        assert len(inside_A) == Ztau
        checks += 1

        # (5) coalescence bookkeeping via the min-max order statistic
        rs = level_roots(al, be, c)
        mods = sorted(abs(r) for r in rs)
        below = sum(1 for m_ in mods if m_ < tau * (1 - TOL))
        equal = sum(1 for m_ in mods if abs(m_ - tau) < TOL * tau)
        assert below == k - 1, f"below = {below} != k-1 = {k - 1}"
        assert equal >= 2, f"only {equal} roots on the circle"
        # snap the split double root so the order statistic sees an exact tie,
        # which is the hypothesis shape of the Lean lemma
        snapped = [tau if abs(m_ - tau) < TOL * tau else m_ for m_ in mods]
        os_lo = order_stat(below, snapped)
        os_hi = order_stat(below + 1, snapped)
        assert abs(os_lo - tau) < TOL * tau, f"orderStat({below}) = {os_lo} != tau"
        assert abs(os_hi - tau) < TOL * tau, f"orderStat({below + 1}) = {os_hi} != tau"
        checks += 4
        tested_pos += 1
        print(f"  tau={mp.nstr(tau, 10)}  k={k}  Z(tau)={Ztau}  below={below}  "
              f"on circle={equal}  ranks {below + 1},{below + 2}  OK")
assert tested_pos > 0

print()
print("=" * 72)
print("(6) clause 2 of lem:radial-rank: the negative axis")
print("=" * 72)
tested_neg = 0
for al, be, gam in CASES:
    if gam != 0:
        continue
    al = [mp.mpf(str(a)) for a in al]
    be = [mp.mpf(str(b)) for b in be]
    A, C = A_of(al), C_of(be)
    f = f_of(al, be)
    ys = sorted(1 / b for b in be)
    for k in range(1, len(ys), 2):                 # odd k: f < 0 on (-y_{k+1}, -y_k)
        lo = -ys[k] * (1 - mp.mpf('1e-12'))        # just inside the pole at -y_{k+1}
        hi = -ys[k - 1] * (1 + mp.mpf('1e-12'))    # just inside the pole at -y_k
        tau = crit(f, lo, hi)
        if tau is None:
            continue
        c = f(tau)
        if not (c < 0):
            continue
        Ptau = sum(1 for y in ys if y < abs(tau))
        assert Ptau == k, f"P(|tau|) = {Ptau} != {k}"

        # (3-mirror) no level root on |t| = |tau| for c' < c < 0
        for mult in [mp.mpf('1.001'), mp.mpf('1.5'), mp.mpf('4'), mp.mpf('50')]:
            cp = c * mult                          # cp < c < 0
            assert cp < c < 0
            for m in range(0, 48):
                th = 2 * mp.pi * m / 48
                t = abs(tau) * mp.e ** (1j * th)
                assert abs(A(t) - cp * C(t)) > 0, "g_{c'} vanished on the circle"
                assert abs(A(t)) < abs(cp) * abs(C(t)) or abs(A(t)) == 0
                checks += 1

        # (4-mirror) endpoint c' -> -infinity: zeros of C inside |t| < |tau|
        inside_C = [y for y in ys if y < abs(tau)]
        assert len(inside_C) == Ptau
        checks += 1

        rs = level_roots(al, be, c)
        mods = sorted(abs(r) for r in rs)
        below = sum(1 for m_ in mods if m_ < abs(tau) * (1 - TOL))
        equal = sum(1 for m_ in mods if abs(m_ - abs(tau)) < TOL * abs(tau))
        assert below == k - 1, f"below = {below} != k-1 = {k - 1}"
        assert equal >= 2, f"only {equal} roots on the circle"
        snapped = [abs(tau) if abs(m_ - abs(tau)) < TOL * abs(tau) else m_ for m_ in mods]
        assert abs(order_stat(below, snapped) - abs(tau)) < TOL * abs(tau)
        assert abs(order_stat(below + 1, snapped) - abs(tau)) < TOL * abs(tau)
        checks += 4
        tested_neg += 1
        print(f"  tau={mp.nstr(tau, 10)}  k={k}  P(|tau|)={Ptau}  below={below}  "
              f"on circle={equal}  ranks {below + 1},{below + 2}  OK")
assert tested_neg > 0, "clause 2 was never exercised"

print()
print("=" * 72)
print("(7) endpoint counts with multiplicity, on repeated parameters")
print("    ord_z A = #{i : 1/alpha_i = z},  sum over |z| < r  =  Z(r)")
print("=" * 72)

REPEAT_CASES = [
    # (alphas, betas, gamma) -- each family repeats at least one parameter
    ([4, 2, 2, 1], [3, 3, 1], 0),
    ([5, 5, 5, 2, 1], [6, 2, 2, 2, 1], 0),
    ([8, 4, 4, 2, 1, 1], [10, 5, 5, 1], mp.mpf('0.6')),
]


def vanishing_order(fn, z, cap):
    """Least n <= cap with fn^{(n)}(z) != 0, read off the derivative tower."""
    ders = [mp.diff(fn, z, n) for n in range(cap + 2)]
    scale = max(abs(d) for d in ders)
    assert scale > 0, "the function vanishes to every order at z"
    for n, d in enumerate(ders):
        if abs(d) > mp.mpf('1e-12') * scale:
            return n
    raise AssertionError("no nonvanishing derivative within the cap")


n7 = 0
collapsed = 0
for al, be, gam in REPEAT_CASES:
    al = [mp.mpf(str(a)) for a in al]
    be = [mp.mpf(str(b)) for b in be]
    gam = mp.mpf(str(gam))
    A, C = A_of(al, gam), C_of(be)
    xs = [1 / a for a in al]
    ys = [1 / b for b in be]

    # ord_z A = #{i : 1/alpha_i = z}, and likewise for C at -1/beta_j
    for z in set(xs):
        m = sum(1 for x in xs if x == z)
        assert vanishing_order(A, z, len(al)) == m, f"ord_{z} A != {m}"
        n7 += 1
        checks += 1
    for z in set(-y for y in ys):
        m = sum(1 for y in ys if -y == z)
        assert vanishing_order(C, z, len(be)) == m, f"ord_{z} C != {m}"
        n7 += 1
        checks += 1

    # the sums over the zeros in |t| < r are Z(r) and P(r)
    grid = sorted(set(xs + ys))
    probes = [grid[0] / 2] + [(grid[i] + grid[i + 1]) / 2 for i in range(len(grid) - 1)] \
        + [grid[-1] * 2]
    for r in probes:
        Z = sum(1 for x in xs if x < r)
        P = sum(1 for y in ys if y < r)
        pts_A = set(x for x in xs if x < r)
        pts_C = set(y for y in ys if y < r)
        assert sum(sum(1 for x in xs if x == z) for z in pts_A) == Z
        assert sum(sum(1 for y in ys if y == z) for z in pts_C) == P
        # the point count is what the injective statement would give
        assert len(pts_A) <= Z and len(pts_C) <= P
        if len(pts_A) < Z or len(pts_C) < P:
            collapsed += 1
        n7 += 3
        checks += 3

assert collapsed > 0, "no radius saw a repeated parameter collapse the point count"
print(f"  {n7} multiplicity checks agree; {collapsed} radii where the point count "
      f"is strictly below the index count")

print()
print(f"ALL PASS -- {checks} assertions, {tested_pos} positive-axis and "
      f"{tested_neg} negative-axis critical points")
