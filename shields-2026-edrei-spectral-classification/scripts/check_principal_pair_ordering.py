r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- sec:bands.

Checks on the ordering of the principal pair and the two-cluster expansion.

Three questions, all about the meromorphic symbol f = A/C with gamma = 0,
A(t) = prod(1 - alpha_i t), C(t) = prod(1 + beta_j t):

(1) thm:principal-pair.  Is the asserted ordering
    0 < p_{k,-} < p_{k,+} < 1  actually forced, where
    p_{k,pm} = 1/(1 - f(tau_{k,pm}))  (eq:pkpm)?
    Search simple-factor symbols for a violation.

(2) prop:two-cluster.  Can a *lower* odd band
    Sigma_j cap (0,1), j < k, overlap the rank-k band, so that at one
    parameter p there are two simultaneous modulus coincidences among the
    first k+2 level roots?  If yes, the sentence "the only modulus
    coincidence among the first k+2 level roots is |t_k| = |t_{k+1}|" is
    false as written.  Also record whether the extra coincidence is a
    *collision* (double root, f' = 0) or a conjugate pair (distinct roots,
    f' != 0), i.e. whether any amplitude A_S actually degenerates.

(3) The monic-packet discriminant identity supporting app:uniform-asymptotics:
    Delta(zeta)^2 = (-1)^{k(k-1)/2} prod_a W'(zeta_a),  W(t) = prod (t - zeta_a).

Every displayed quantity is asserted, not merely printed.
"""

import itertools
import mpmath as mp

mp.mp.dps = 40


# ---------------------------------------------------------------- symbol data

class Symbol:
    """f = A/C with A = prod(1 - alpha_i t), C = prod(1 + beta_j t)."""

    def __init__(self, xs, ys):
        # xs = numerator zeros 0 < x_1 < x_2 < ...   (alpha_i = 1/x_i)
        # ys = |denominator poles| 0 < y_1 < y_2 < ... (beta_j = 1/y_j)
        self.xs = [mp.mpf(x) for x in xs]
        self.ys = [mp.mpf(y) for y in ys]
        self.alphas = [1 / x for x in self.xs]
        self.betas = [1 / y for y in self.ys]

    def f(self, t):
        num = mp.mpf(1)
        for a in self.alphas:
            num *= 1 - a * t
        den = mp.mpf(1)
        for b in self.betas:
            den *= 1 + b * t
        return num / den

    def logder(self, t):
        """f'/f, whose zeros off the zero set of f are the critical points."""
        s = mp.mpf(0)
        for a in self.alphas:
            s += -a / (1 - a * t)
        for b in self.betas:
            s += -b / (1 + b * t)
        return s

    def fprime(self, t):
        return self.f(t) * self.logder(t)

    def level_poly_roots(self, p):
        """Roots of A(t) + q C(t), q = 1/p - 1: the level roots t_nu(p)."""
        q = 1 / mp.mpf(p) - 1
        # build coefficient lists (highest degree first) for A and C
        A = [mp.mpf(1)]
        for a in self.alphas:
            A = poly_mul(A, [-a, mp.mpf(1)])
        C = [mp.mpf(1)]
        for b in self.betas:
            C = poly_mul(C, [b, mp.mpf(1)])
        H = poly_add(A, poly_scale(C, q))
        return mp.polyroots(list(reversed(H)), maxsteps=200, extraprec=200)


def poly_mul(u, v):
    """Polynomials as ascending coefficient lists."""
    w = [mp.mpf(0)] * (len(u) + len(v) - 1)
    for i, ui in enumerate(u):
        for j, vj in enumerate(v):
            w[i + j] += ui * vj
    return w


def poly_add(u, v):
    n = max(len(u), len(v))
    u = u + [mp.mpf(0)] * (n - len(u))
    v = v + [mp.mpf(0)] * (n - len(v))
    return [a + b for a, b in zip(u, v)]


def poly_scale(u, c):
    return [c * a for a in u]


# ------------------------------------------- critical points and band endpoints

def bisect_zero(g, lo, hi, shrink=mp.mpf('1e-12')):
    """Sign-change bisection on the open interval (lo, hi)."""
    lo = lo + shrink * (hi - lo)
    hi = hi - shrink * (hi - lo)
    glo, ghi = g(lo), g(hi)
    if mp.sign(glo) == mp.sign(ghi):
        return None
    for _ in range(400):
        mid = (lo + hi) / 2
        gm = g(mid)
        if gm == 0:
            return mid
        if mp.sign(gm) == mp.sign(glo):
            lo, glo = mid, gm
        else:
            hi, ghi = mid, gm
    return (lo + hi) / 2


def band_endpoints(sym, k):
    """tau_{k,pm} and p_{k,pm} for odd k, per lem:rank-critical-points."""
    if k + 1 > len(sym.xs) or k + 1 > len(sym.ys):
        return None
    tp = bisect_zero(sym.logder, sym.xs[k - 1], sym.xs[k])
    tm = bisect_zero(sym.logder, -sym.ys[k], -sym.ys[k - 1])
    if tp is None or tm is None:
        return None
    fp, fm = sym.f(tp), sym.f(tm)
    assert fp < 0, f"f(tau_{{{k},+}}) = {fp} should be negative"
    assert fm < 0, f"f(tau_{{{k},-}}) = {fm} should be negative"
    pp = 1 / (1 - fp)
    pm = 1 / (1 - fm)
    return dict(tau_p=tp, tau_m=tm, f_p=fp, f_m=fm, p_p=pp, p_m=pm)


# --------------------------------------------------------------- the questions

def q1_ordering():
    """0 < p_{k,-} < p_{k,+} < 1, which thm:principal-pair proves.

    The theorem concludes "Thus p_{k,-} != p_{k,+} ... Hence p_{k,-} < p_{k,+}",
    so this is a confirmation of a proved statement, not a search: any failure
    here is a defect and must fail the run.
    """
    print("=" * 72)
    print("(1) ordering of the band endpoints  p_{k,-} < p_{k,+}")
    print("=" * 72)
    grids = [
        ([1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6]),
        ([1, 2, 3, 4, 5, 6], [10, 20, 30, 40, 50, 60]),
        ([10, 20, 30, 40, 50, 60], [1, 2, 3, 4, 5, 6]),
        ([1, 1.1, 3, 3.1, 9, 9.1], [2, 8, 20, 50, 100, 200]),
        ([2, 8, 20, 50, 100, 200], [1, 1.1, 3, 3.1, 9, 9.1]),
        ([1, 2, 4, 8, 16, 32], [1.5, 3, 6, 12, 24, 48]),
        ([0.5, 0.6, 0.7, 5, 6, 7], [3, 4, 5, 6, 7, 8]),
        ([3, 4, 5, 6, 7, 8], [0.5, 0.6, 0.7, 5, 6, 7]),
    ]
    violations = []
    tested = 0
    for xs, ys in grids:
        sym = Symbol(xs, ys)
        row = []
        for k in (1, 3):
            d = band_endpoints(sym, k)
            if d is None:
                continue
            assert 0 < d['p_m'] < 1, f"p_{{{k},-}} = {d['p_m']} outside (0,1)"
            assert 0 < d['p_p'] < 1, f"p_{{{k},+}} = {d['p_p']} outside (0,1)"
            # thm:principal-pair PROVES this; assert it rather than tally it.
            ok = d['p_m'] < d['p_p']
            if not ok:
                violations.append((xs, ys, k, d))
            assert ok, (
                f"thm:principal-pair requires p_{{{k},-}} < p_{{{k},+}}, got "
                f"p-={mp.nstr(d['p_m'], 10)} >= p+={mp.nstr(d['p_p'], 10)} "
                f"at x={xs}, y={ys}")
            tested += 1
            row.append(f"k={k}: p-={mp.nstr(d['p_m'], 8)} p+={mp.nstr(d['p_p'], 8)}"
                       f" OK")
        print(f"  x={xs}\n  y={ys}\n    " + "\n    ".join(row))
    print()
    assert tested > 0, "no (symbol, k) pair was exercised"
    assert not violations
    print(f"  VERDICT: p_{{k,-}} < p_{{k,+}} holds at all {tested} "
          f"(symbol, k) pairs, as thm:principal-pair proves.")
    return violations


def q2_overlapping_bands():
    """Do lower odd bands overlap the rank-k band inside (0,1)?"""
    print()
    print("=" * 72)
    print("(2) simultaneous modulus coincidences among the first k+2 roots")
    print("=" * 72)
    found = []
    grids = [
        ([1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6]),
        ([1, 2, 4, 8, 16, 32], [1.5, 3, 6, 12, 24, 48]),
        ([1, 1.1, 3, 3.1, 9, 9.1], [2, 8, 20, 50, 100, 200]),
        ([0.5, 0.6, 0.7, 5, 6, 7], [3, 4, 5, 6, 7, 8]),
    ]
    for xs, ys in grids:
        sym = Symbol(xs, ys)
        d1 = band_endpoints(sym, 1)
        d3 = band_endpoints(sym, 3)
        if d1 is None or d3 is None:
            continue
        b1 = (min(d1['p_m'], d1['p_p']), max(d1['p_m'], d1['p_p']))
        b3 = (min(d3['p_m'], d3['p_p']), max(d3['p_m'], d3['p_p']))
        lo, hi = max(b1[0], b3[0]), min(b1[1], b3[1])
        print(f"  x={xs}\n  y={ys}")
        print(f"    band k=1: [{mp.nstr(b1[0], 8)}, {mp.nstr(b1[1], 8)}]")
        print(f"    band k=3: [{mp.nstr(b3[0], 8)}, {mp.nstr(b3[1], 8)}]")
        if lo >= hi:
            print("    -> disjoint")
            continue
        p = (lo + hi) / 2
        roots = sym.level_poly_roots(p)
        roots = sorted(roots, key=lambda t: abs(t))
        mods = [abs(t) for t in roots]
        print(f"    -> OVERLAP on [{mp.nstr(lo, 8)}, {mp.nstr(hi, 8)}]; "
              f"at p={mp.nstr(p, 8)} the ordered moduli are")
        for i, (t, m) in enumerate(zip(roots, mods), start=1):
            print(f"       |t_{i}| = {mp.nstr(m, 12)}   t_{i} = {mp.nstr(t, 10)}")
        r12 = mods[1] / mods[0]
        r34 = mods[3] / mods[2]
        assert abs(r12 - 1) < mp.mpf('1e-20'), f"|t_2|/|t_1| = {r12}"
        assert abs(r34 - 1) < mp.mpf('1e-20'), f"|t_4|/|t_3| = {r34}"
        # both coincidences are conjugate pairs of DISTINCT roots, not collisions
        for (a, b) in ((0, 1), (2, 3)):
            sep = abs(roots[a] - roots[b])
            conj = abs(roots[a] - mp.conj(roots[b]))
            assert sep > mp.mpf('1e-6'), f"roots {a+1},{b+1} nearly equal: {sep}"
            assert conj < mp.mpf('1e-20'), f"roots {a+1},{b+1} not conjugate: {conj}"
        # every amplitude denominator p f'(zeta_nu) of eq:Asubset stays finite
        for i, t in enumerate(roots, start=1):
            fp = sym.fprime(t)
            assert abs(fp) > mp.mpf('1e-6'), f"f'(t_{i}) = {fp} vanishes"
        print("       both ties are conjugate pairs of distinct roots "
              "(separation > 1e-6, conjugate to 1e-20)")
        print("       min_nu |f'(t_nu)| = "
              f"{mp.nstr(min(abs(sym.fprime(t)) for t in roots), 8)} > 0, "
              "so no amplitude A_S degenerates")
        found.append((xs, ys, lo, hi, p))
    print()
    if found:
        print(f"  VERDICT: {len(found)} symbol(s) carry TWO simultaneous modulus "
              "coincidences (|t_1|=|t_2| and |t_3|=|t_4|) at one p in (0,1).")
        print("  So for k=3 the claim 'the only modulus coincidence among the "
              "first k+2 level roots is |t_k|=|t_{k+1}|' is false on any V "
              "meeting a lower odd band.")
        print("  But every such coincidence is a conjugate pair of DISTINCT "
              "roots with f' != 0: no amplitude degenerates, so the two-cluster "
              "amplitudes A_pm remain finite and the proof's conclusion stands.")
    else:
        print("  VERDICT: no overlap found in the tested grid (inconclusive).")
    return found


def q3_discriminant_identity():
    """Delta^2 = (-1)^{k(k-1)/2} prod_a W'(zeta_a) for monic W."""
    print()
    print("=" * 72)
    print("(3) monic-packet discriminant identity")
    print("=" * 72)
    mp.mp.dps = 50
    packets = {
        1: [mp.mpf('0.7')],
        2: [mp.mpc('0.5', '0.3'), mp.mpc('0.5', '-0.3')],
        3: [mp.mpf('1'), mp.mpc('0.5', '0.3'), mp.mpc('0.5', '-0.3')],
        4: [mp.mpf('1'), mp.mpf('2.5'), mp.mpc('0.5', '0.3'), mp.mpc('0.5', '-0.3')],
        5: [mp.mpf('1'), mp.mpf('2.5'), mp.mpf('-3'), mp.mpc('0.5', '0.3'),
            mp.mpc('0.5', '-0.3')],
        6: [mp.mpf('1'), mp.mpf('2.5'), mp.mpf('-3'), mp.mpf('-0.25'),
            mp.mpc('0.5', '0.3'), mp.mpc('0.5', '-0.3')],
    }
    for k, z in packets.items():
        vand = mp.mpc(1)
        for a, b in itertools.combinations(range(k), 2):
            vand *= z[b] - z[a]
        lhs = vand ** 2
        prod = mp.mpc(1)
        for a in range(k):
            d = mp.mpc(1)
            for b in range(k):
                if b != a:
                    d *= z[a] - z[b]
            prod *= d
        sign = (-1) ** (k * (k - 1) // 2)
        rhs = sign * prod
        err = abs(lhs - rhs) / max(abs(lhs), mp.mpf(1))
        print(f"  k={k}: Delta^2={mp.nstr(lhs, 12)}  "
              f"sign*prod W'={mp.nstr(rhs, 12)}  rel.err={mp.nstr(err, 3)}")
        assert err < mp.mpf('1e-35'), f"k={k}: identity fails, err={err}"
    print("  VERDICT: identity holds for k = 1..6 to 1e-35.  So the "
          "holomorphy of A_k across a confluence follows from the Weierstrass "
          "packet polynomial alone; no resultant argument is needed.")


if __name__ == '__main__':
    v = q1_ordering()
    f = q2_overlapping_bands()
    q3_discriminant_identity()
    print()
    print("=" * 72)
    print(f"summary: ordering violations = {len(v)}, "
          f"overlapping-band witnesses = {len(f)}")
    print("=" * 72)
