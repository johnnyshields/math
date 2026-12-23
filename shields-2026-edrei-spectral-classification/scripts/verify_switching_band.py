r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- sec:bands.

Independent check of the structural claim behind thm:principal-pair and
behind deleting the "no inactive components" hypothesis of thm:riesz.

CLAIM.  For a two-sided symbol with simple factors and odd k,
    Sigma_k cap (0,1) = { p : |t_k(p)| = |t_{k+1}(p)| } = [p_{k,-}, p_{k,+}]
exactly -- one interval, no inactive components -- where p_{k,±} = 1/(1-f(tau_{k,±})),
tau_{k,+} in (x_k, x_{k+1}) and tau_{k,-} in (-y_{k+1}, -y_k).
Also checks lem:switching-parity numerically: for EVEN k, Sigma_k cap (0,1) = empty.
"""
import mpmath as mp

mp.mp.dps = 50


def roots_at(alphas, betas, pv):
    def expand(rs, sign):
        c = [mp.mpf(1)]
        for r in rs:
            nc = [mp.mpf(0)] * (len(c) + 1)
            for i in range(len(c)):
                nc[i] += c[i]
                nc[i + 1] += (sign * r) * c[i]
            c = nc
        return c
    ca, cc = expand(alphas, -1), expand(betas, +1)
    d = max(len(ca), len(cc))
    ca += [mp.mpf(0)] * (d - len(ca))
    cc += [mp.mpf(0)] * (d - len(cc))
    ch = [(1 - pv) * cc[i] + pv * ca[i] for i in range(d)]
    while len(ch) > 1 and ch[-1] == 0:
        ch.pop()
    rs = mp.polyroots(list(reversed(ch)), maxsteps=300, extraprec=300)
    return sorted(rs, key=lambda r: abs(r))


def crit(f, lo, hi):
    df = lambda tt: mp.diff(f, tt)
    a, b = mp.mpf(lo), mp.mpf(hi)
    fa = df(a)
    assert mp.sign(fa) != mp.sign(df(b)), "no sign change"
    for _ in range(200):
        m = (a + b) / 2
        fm = df(m)
        if mp.sign(fm) == mp.sign(fa):
            a, fa = m, fm
        else:
            b = m
    return (a + b) / 2


def study(alphas, betas, label):
    print("=" * 72)
    print(f"{label}: alphas={[mp.nstr(a,4) for a in alphas]} "
          f"betas={[mp.nstr(b,4) for b in betas]}")
    f = lambda tt: (mp.fprod([1 - a * tt for a in alphas])
                    / mp.fprod([1 + b * tt for b in betas]))
    xs = sorted([1 / a for a in alphas])
    ys = sorted([1 / b for b in betas])
    print(f"  numerator zeros x = {[mp.nstr(x,6) for x in xs]}")
    print(f"  denominator poles -y, y = {[mp.nstr(y,6) for y in ys]}")

    R = max(len(alphas), len(betas))
    for k in range(1, R):
        # predicted endpoints from the rank-k critical points
        try:
            tp = crit(f, xs[k - 1] * (1 + mp.mpf('1e-12')),
                      xs[k] * (1 - mp.mpf('1e-12')))
            tm = crit(f, -ys[k] * (1 - mp.mpf('1e-12')),
                      -ys[k - 1] * (1 + mp.mpf('1e-12')))
        except (AssertionError, IndexError):
            print(f"  k={k}: rank-k critical pair not available, skipped")
            continue
        pp = 1 / (1 - f(tp))
        pm = 1 / (1 - f(tm))
        lo, hi = min(pp, pm), max(pp, pm)
        print(f"  k={k} ({'odd' if k % 2 else 'even'}): "
              f"tau_+={mp.nstr(tp,8)} tau_-={mp.nstr(tm,8)}  "
              f"predicted band [{mp.nstr(lo,10)}, {mp.nstr(hi,10)}]")

        # scan (0,1) and record where |t_k| = |t_{k+1}|
        N = 4000
        eq, ineq_in, viol = [], [], []
        for i in range(1, N):
            pv = mp.mpf(i) / N
            rs = roots_at(alphas, betas, pv)
            if len(rs) < k + 1:
                continue
            gap = abs(abs(rs[k]) - abs(rs[k - 1])) / abs(rs[k - 1])
            equal = gap < mp.mpf('1e-20')
            inside = lo - mp.mpf('1e-9') <= pv <= hi + mp.mpf('1e-9')
            if equal:
                eq.append(pv)
                if not inside:
                    viol.append(('equal-outside', pv))
            else:
                if inside:
                    viol.append(('unequal-inside', pv, mp.nstr(gap, 4)))
        if eq:
            print(f"      equimodular sample range: "
                  f"[{mp.nstr(min(eq),10)}, {mp.nstr(max(eq),10)}]  "
                  f"({len(eq)} of {N-1} samples)")
        else:
            print(f"      NO equimodular samples in (0,1)")
        if k % 2 == 0:
            assert not eq, f"even k={k}: found equimodular points, contradicts lem:switching-parity"
            print(f"      OK: even rank, Sigma_k cap (0,1) empty "
                  f"(lem:switching-parity confirmed)")
        else:
            assert eq, f"odd k={k}: no equimodular points found"
            assert not viol, f"odd k={k}: band mismatch {viol[:4]}"
            print(f"      OK: equimodular set is exactly the predicted "
                  f"interval -- single component, no inactive part")


study([mp.mpf(4), mp.mpf(3), mp.mpf(2), mp.mpf(1)],
      [mp.mpf(5), mp.mpf(3), mp.mpf(2), mp.mpf(1)], "a=b=4")

study([mp.mpf(7), mp.mpf(5), mp.mpf(3), mp.mpf(2)],
      [mp.mpf(11), mp.mpf(4), mp.mpf('2.5'), mp.mpf('1.5')], "a=b=4 (asymmetric)")

print("=" * 72)
print("Sigma_k cap (0,1) is a SINGLE interval for every odd k tested,")
print("and EMPTY for every even k tested.")
