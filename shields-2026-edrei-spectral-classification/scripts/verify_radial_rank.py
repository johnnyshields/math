r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

lem:radial-rank: the double level point at tau_{k,+} occupies modulus ranks
k and k+1.

Statement under test: tau > 0 a critical point with f(tau) < 0 and exactly k
numerator zeros in (0,tau)  ==>  the double root at tau sits at modulus ranks
k, k+1, i.e. EXACTLY k-1 level roots have modulus < |tau|.

The count that matters is k-1, not the numerator count k: the k numerator zeros
in (0,tau) are zeros of f, while the roots being ranked are the level roots of
1 - f = 1/p.  Checked over rational symbols with distinct simple factors.

mpmath at 40 digits; the modulus grouping uses a relative tolerance well above
the observed root separation.
"""
import mpmath as mp
mp.mp.dps = 40


def f_of(al, be):
    return lambda tt: (mp.fprod([1 - a * tt for a in al])
                       / mp.fprod([1 + b * tt for b in be]))


def crit(f, lo, hi):
    df = lambda tt: mp.diff(f, tt)
    a, b = mp.mpf(lo), mp.mpf(hi)
    fa = df(a)
    if mp.sign(fa) == mp.sign(df(b)):
        return None
    for _ in range(200):
        m = (a + b) / 2
        fm = df(m)
        if mp.sign(fm) == mp.sign(fa):
            a, fa = m, fm
        else:
            b = m
    return (a + b) / 2


def level_roots(al, be, c):
    """zeros of A - c*C"""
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
    return mp.polyroots(list(reversed(g)), maxsteps=400, extraprec=400)


CASES = [
    ([4, 3, 2, 1], [5, 3, 2, 1]),
    ([7, 5, 3, 2], [11, 4, 2.5, 1.5]),
    ([9, 6, 4, 3, 2, 1], [8, 5, 3, 2, 1.2, 0.7]),
    ([10, 2, 1.5, 1.1], [3, 2.2, 1.3, 0.9]),
    ([6, 5, 4, 3, 2, 1], [20, 10, 5, 2, 1, 0.5]),
]

bad = 0
tested = 0
for al, be in CASES:
    al = [mp.mpf(str(a)) for a in al]
    be = [mp.mpf(str(b)) for b in be]
    f = f_of(al, be)
    xs = sorted(1 / a for a in al)
    print(f"\nalphas={[mp.nstr(a,4) for a in al]}  x={[mp.nstr(x,5) for x in xs]}")
    for k in range(1, len(xs), 2):          # odd k
        tau = crit(f, xs[k - 1] * (1 + mp.mpf('1e-14')),
                   xs[k] * (1 - mp.mpf('1e-14')))
        if tau is None:
            print(f"  k={k}: no critical point in (x_k,x_k+1)")
            continue
        c = f(tau)
        assert c < 0, "critical value should be negative for odd k"
        nz_below = sum(1 for x in xs if x < tau)      # numerator zeros in (0,tau)
        rs = level_roots(al, be, c)
        mods = sorted(abs(r) for r in rs)
        # a double root is returned by polyroots as a pair split by ~sqrt(eps);
        # group moduli against |tau| with a tolerance well above that split
        tol = mp.mpf('1e-12')
        eq = [m for m in mods if abs(m - abs(tau)) < tol * abs(tau)]
        below = sum(1 for m in mods if m < abs(tau) * (1 - tol))
        rank = below + 1
        ok = (nz_below == k) and (below == k - 1) and (len(eq) == 2)
        print(f"    moduli: {[mp.nstr(m,10) for m in mods]}")
        print(f"  k={k}: tau={mp.nstr(tau,8)}  numerator zeros in (0,tau)={nz_below}"
              f"  level roots below |tau|={below}"
              f"  equimodular={len(eq)}  ranks={rank},{rank+1}"
              f"   {'OK' if ok else '<-- MISMATCH'}")
        tested += 1
        if not ok:
            bad += 1

print()
assert tested > 0, "no configuration was exercised"
assert bad == 0, (
    f"{bad} mismatches: lem:radial-rank's conclusion failed -- with exactly k "
    f"numerator zeros in (0,tau), exactly k-1 level roots must have modulus "
    f"< |tau| and the root at tau must be double")
print(f"Conclusion holds in all {tested} cases: level roots below |tau| = k-1,")
print("so the double point at tau occupies modulus ranks k, k+1.")
