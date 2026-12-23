r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

lem:radial-rank, the argument-principle read-out.  Companion to
verify_radial_rank_arithmetic.py, which checks the homotopy and the coalescence
bookkeeping; this script checks each statement the Lean module
EdreiClass/ArgPrinciple.lean states as a theorem, so that no Lean statement is
written down before it has been instantiated numerically.

For the finite-parameter symbol of eq:fAC,
    A(t) = e^{-gamma t} prod_i (1 - alpha_i t),   C(t) = prod_j (1 + beta_j t),
    f = A / C,   g_{c'} = A - c' C,
with Z(r) = #{i : alpha_i^{-1} < r} and P(r) = #{j : beta_j^{-1} < r}:

(1) A and C in factored form on |t| <= r.  Splitting the parameter index set at
    r and using 1 - alpha_i t = -alpha_i (t - alpha_i^{-1}) on the inside half,
        A(t) = prod_{alpha_i^{-1} < r} (t - alpha_i^{-1}) . qA(t),
        qA(t) = e^{-gamma t} . prod_{inside}(-alpha_i) . prod_{outside}(1 - alpha_i t),
    and the mirror for C with 1 + beta_j t = beta_j (t + beta_j^{-1}).  Checked
    as an identity, and qA, qC checked to be zero-free on |t| <= r.

(2) The read-out at the endpoints of the homotopy,
        oint_{|t|=r} A'/A = 2 pi i . Z(r),   oint_{|t|=r} C'/C = 2 pi i . P(r).

(3) The read-out along the homotopy: for every level c' with
    |c'| |C(r)| < |A(r)| (positive ray) resp. |A(-r)| < |c'| |C(-r)| (negative
    ray), the counting integral of g_{c'} itself over |t| = r is 2 pi i . Z(r)
    resp. 2 pi i . P(r).

(4) The argument principle for g_{c'}, which has no factored presentation: the
    counting integral equals 2 pi i times the number of zeros of g_{c'} in
    |t| < r counted with multiplicity.  Checked against the polynomial root
    count for gamma = 0, and against the integral for gamma > 0.

(5) The two claims the module's docstring makes about what remains.  On the gap
    (x_k, x_{k+1}) carrying the critical point tau the critical level is the
    extreme value of f, so |f(rho)| < |c| on both sides of tau and no Rouche
    comparison with A is strict at any radius other than tau.  And, for c' close
    enough to c: g_{c'} is zero-free on {rho <= |t| <= tau} minus the disk
    |t - tau| < eps where g_c is zero-free, while the two real level roots of
    exists_levelRoot_lt_and_gt both lie in |t - tau| < eps.

Contour integrals are trapezoid sums on the circle; the integrand is analytic
and periodic there, so the rule converges geometrically.  mpmath at 40 digits.
"""
import mpmath as mp

mp.mp.dps = 40

TOL = mp.mpf('1e-20')


def A_of(al, gam):
    return lambda t: mp.e ** (-gam * t) * mp.fprod([1 - a * t for a in al])


def C_of(be):
    return lambda t: mp.fprod([1 + b * t for b in be])


def f_of(al, be, gam):
    A, C = A_of(al, gam), C_of(be)
    return lambda t: A(t) / C(t)


def dlogA(al, gam):
    """A'(t)/A(t), in closed form."""
    return lambda t: -gam + mp.fsum([-a / (1 - a * t) for a in al])


def dlogC(be):
    """C'(t)/C(t), in closed form."""
    return lambda t: mp.fsum([b / (1 + b * t) for b in be])


def dlog_level(al, be, gam, cp):
    """g'(t)/g(t) for g = A - c' C, from the two closed forms."""
    A, C = A_of(al, gam), C_of(be)
    dA, dC = dlogA(al, gam), dlogC(be)
    return lambda t: (A(t) * dA(t) - cp * C(t) * dC(t)) / (A(t) - cp * C(t))


def contour(dlog, r, panels=17):
    """oint_{|t|=r} (f'/f) dt, adaptive quadrature on 16 panels of the circle.

    A trapezoid rule converges geometrically here but at a rate set by the
    distance from the circle to the nearest zero, and the test radii sit close
    to some parameter reciprocals on purpose; adaptive quadrature is immune."""
    def integrand(th):
        z = r * mp.e ** (1j * th)
        return dlog(z) * 1j * z
    return mp.quad(integrand, mp.linspace(0, 2 * mp.pi, panels))


def level_roots(al, be, c):
    """Zeros of A - c*C, for gamma = 0 (polynomial pencil)."""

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
    return mp.polyroots(list(reversed(g)), maxsteps=800, extraprec=800)


def crit(f, lo, hi):
    """A zero of f' bracketed by a sign change of f' on (lo, hi)."""
    df = lambda t: mp.diff(f, t)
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


CASES = [
    # (alphas, betas, gamma)
    ([4, 3, 2, 1], [5, 3, 2, 1], 0),
    ([7, 5, 3, 2], [11, 4, 2.5, 1.5], 0),
    ([9, 6, 4, 3, 2, 1], [8, 5, 3, 2, 1.2, 0.7], 0),
    ([10, 2, 1.5, 1.1], [3, 2.2, 1.3, 0.9], 0),
    ([6, 5, 4, 3, 2, 1], [20, 10, 5, 2, 1, 0.5], 0),
    ([3, 2, 1], [7, 4, 1.5], '0.8'),                   # gamma > 0
    ([5, 2, 1], [6, 3, 1], '1.7'),                     # gamma > 0
]

RADII = ['0.15', '0.3', '0.45', '0.62', '0.8', '1.1', '1.7', '3.0']

TWOPI_I = 2 * mp.pi * 1j
checks = 0


def prepare(case):
    al, be, gam = case
    return ([mp.mpf(str(a)) for a in al], [mp.mpf(str(b)) for b in be],
            mp.mpf(str(gam)))


print("=" * 74)
print("(1) A and C in factored form on |t| <= r, with zero-free cofactors")
print("=" * 74)
for case in CASES:
    al, be, gam = prepare(case)
    A, C = A_of(al, gam), C_of(be)
    for rs in RADII:
        r = mp.mpf(rs)
        xin = [1 / a for a in al if 1 / a < r]
        if any(abs(1 / a - r) < mp.mpf('1e-25') for a in al):
            continue
        yin = [-1 / b for b in be if 1 / b < r]
        if any(abs(1 / b - r) < mp.mpf('1e-25') for b in be):
            continue

        def qA(t, al=al, gam=gam, r=r):
            return (mp.e ** (-gam * t)
                    * mp.fprod([-a for a in al if 1 / a < r])
                    * mp.fprod([1 - a * t for a in al if not (1 / a < r)]))

        def qC(t, be=be, r=r):
            return (mp.fprod([b for b in be if 1 / b < r])
                    * mp.fprod([1 + b * t for b in be if not (1 / b < r)]))

        for m in range(24):
            th = 2 * mp.pi * m / 24
            for frac in ['0.0', '0.37', '1.0']:
                t = mp.mpf(frac) * r * mp.e ** (1j * th)
                lhs, rhs = A(t), mp.fprod([t - x for x in xin]) * qA(t)
                assert abs(lhs - rhs) <= TOL * max(1, abs(lhs)), "A factorization"
                lhs, rhs = C(t), mp.fprod([t - y for y in yin]) * qC(t)
                assert abs(lhs - rhs) <= TOL * max(1, abs(lhs)), "C factorization"
                assert abs(qA(t)) > 0, "qA vanished on |t| <= r"
                assert abs(qC(t)) > 0, "qC vanished on |t| <= r"
                checks += 4
    print(f"  alphas={[mp.nstr(a, 6) for a in al]} gamma={mp.nstr(gam, 4)}  OK")

print()
print("=" * 74)
print("(2) endpoint read-out   oint A'/A = 2 pi i Z(r),  oint C'/C = 2 pi i P(r)")
print("=" * 74)
for case in CASES:
    al, be, gam = prepare(case)
    dA, dC = dlogA(al, gam), dlogC(be)
    for rs in RADII:
        r = mp.mpf(rs)
        if any(abs(1 / a - r) < mp.mpf('1e-6') for a in al):
            continue
        if any(abs(1 / b - r) < mp.mpf('1e-6') for b in be):
            continue
        Z = sum(1 for a in al if 1 / a < r)
        P = sum(1 for b in be if 1 / b < r)
        IA, IC = contour(dA, r), contour(dC, r)
        assert abs(IA - Z * TWOPI_I) < mp.mpf('1e-18'), f"A: {IA} vs {Z}"
        assert abs(IC - P * TWOPI_I) < mp.mpf('1e-18'), f"C: {IC} vs {P}"
        checks += 2
    print(f"  alphas={[mp.nstr(a, 6) for a in al]} gamma={mp.nstr(gam, 4)}  OK")

print()
print("=" * 74)
print("(3)+(4) the level function: oint g'/g = 2 pi i Z(r) = 2 pi i #zeros inside")
print("=" * 74)
tested_pos = tested_neg = 0
for case in CASES:
    al, be, gam = prepare(case)
    A, C = A_of(al, gam), C_of(be)
    for rs in RADII:
        r = mp.mpf(rs)
        if any(abs(1 / a - r) < mp.mpf('1e-6') for a in al):
            continue
        if any(abs(1 / b - r) < mp.mpf('1e-6') for b in be):
            continue
        Z = sum(1 for a in al if 1 / a < r)
        P = sum(1 for b in be if 1 / b < r)
        # positive ray: |c'| |C(r)| < |A(r)|
        bound = abs(A(r)) / abs(C(r))
        for frac in ['0', '0.1', '0.5', '0.9', '0.99']:
            cp = -mp.mpf(frac) * bound
            assert abs(cp) * abs(C(r)) < abs(A(r)) or cp == 0
            I = contour(dlog_level(al, be, gam, cp), r)
            assert abs(I - Z * TWOPI_I) < mp.mpf('1e-18'), f"g_{cp}: {I} vs {Z}"
            checks += 1
            if gam == 0:
                rts = level_roots(al, be, cp)
                inside = sum(1 for z in rts if abs(z) < r)
                assert inside == Z, f"root count {inside} != Z(r) = {Z}"
                checks += 1
            tested_pos += 1
        # negative ray: |A(-r)| < |c'| |C(-r)|
        bound_neg = abs(A(-r)) / abs(C(-r))
        for mult in ['1.01', '2', '10', '1000']:
            cp = -mp.mpf(mult) * bound_neg
            assert abs(A(-r)) < abs(cp) * abs(C(-r))
            I = contour(dlog_level(al, be, gam, cp), r)
            assert abs(I - P * TWOPI_I) < mp.mpf('1e-18'), f"g_{cp}: {I} vs {P}"
            checks += 1
            if gam == 0:
                rts = level_roots(al, be, cp)
                inside = sum(1 for z in rts if abs(z) < r)
                assert inside == P, f"root count {inside} != P(r) = {P}"
                checks += 1
            tested_neg += 1
    print(f"  alphas={[mp.nstr(a, 6) for a in al]} gamma={mp.nstr(gam, 4)}  OK")
assert tested_pos > 0 and tested_neg > 0

print()
print("=" * 74)
print("(5) what the docstring says remains: the critical level is extreme on the")
print("    gap, and the coalescing pair enters a small disk about tau")
print("=" * 74)
tested_gap = 0
for case in CASES:
    al, be, gam = prepare(case)
    if gam != 0:
        continue                      # root finding is polynomial only
    A, C = A_of(al, gam), C_of(be)
    f = f_of(al, be, gam)
    xs = sorted(1 / a for a in al)
    for k in range(len(xs) - 1):
        lo, hi = xs[k], xs[k + 1]
        tau = crit(f, lo + (hi - lo) / 100, hi - (hi - lo) / 100)
        if tau is None:
            continue
        c = f(tau)
        if not (c < 0):
            continue

        # (5a) |f(rho)| < |c| strictly, on both sides of tau inside the gap:
        # no Rouche comparison against A is strict at any radius but tau
        for frac in ['0.05', '0.2', '0.5', '0.8', '0.95']:
            for rho in [lo + mp.mpf(frac) * (tau - lo),
                        tau + mp.mpf(frac) * (hi - tau)]:
                if abs(rho - tau) < mp.mpf('1e-15'):
                    continue
                assert abs(f(rho)) < abs(c), "critical level not extreme on the gap"
                assert not (abs(c) * abs(C(rho)) < abs(A(rho))), \
                    "domination unexpectedly strict away from tau"
                checks += 2

        # (5b) rho above every interior level root of g_c, eps below the gap ends
        rts = level_roots(al, be, c)
        mods = sorted(abs(z) for z in rts)
        inner = [m_ for m_ in mods if m_ < tau * (1 - mp.mpf('1e-15'))]
        rho = (max(inner) + tau) / 2 if inner else tau / 2
        eps = min(tau - rho, hi - tau) / 2

        for mult in ['1e-3', '1e-4', '1e-6', '1e-9']:
            cp = c * (1 - mp.mpf(mult))        # c < cp < 0, closing on c
            assert c < cp < 0
            rts_p = level_roots(al, be, cp)
            # zero-free on {rho <= |t| <= tau} minus the disk |t - tau| < eps
            for z in rts_p:
                if rho <= abs(z) <= tau and abs(z - tau) >= eps:
                    raise AssertionError("intruding level root in the annulus")
            checks += 1
            # the coalescing pair: one root inside |t| < tau, one outside, both
            # within eps of tau
            near = [z for z in rts_p if abs(z - tau) < eps]
            assert len(near) == 2, f"{len(near)} roots near tau, expected 2"
            assert sum(1 for z in near if abs(z) < tau) == 1, \
                "the pair is not split by the circle"
            checks += 2
        tested_gap += 1
        print(f"  tau={mp.nstr(tau, 12)}  c={mp.nstr(c, 10)}  rho={mp.nstr(rho, 10)}  "
              f"eps={mp.nstr(eps, 8)}  OK")
assert tested_gap > 0, "the gap analysis was never exercised"

print()
print(f"ALL PASS -- {checks} assertions, {tested_pos} positive-ray and "
      f"{tested_neg} negative-ray levels, {tested_gap} gaps")
