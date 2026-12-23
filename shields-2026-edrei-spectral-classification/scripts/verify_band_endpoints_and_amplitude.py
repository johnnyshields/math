#!/usr/bin/env python3
r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- thm:principal-pair,
eq:pkpm; with subsidiary checks on eq:Asubset-closed, eq:q-tail-closed, prop:app-L1-rational
and thm:transfer.

(A)  thm:principal-pair / eq:pkpm.  Is  p_{k,-} < p_{k,+}  forced, and is the
     repair route sound?  With  q_{k,pm} = |f(tau_{k,pm})|  and
     p_{k,pm} = 1/(1+q_{k,pm}),  the ordering  p_{k,-} < p_{k,+}  is exactly
     q_{k,-} > q_{k,+}, i.e.

         min_{(-y_{k+1},-y_k)} |f|  >  max_{(x_k,x_{k+1})} |f|.

     A1  adversarial randomized search for a violation (2000 symbols).
     A2  the modulus-separation fact: two DISTINCT level roots of one level
         never share a modulus unless they are a conjugate pair
         (lem:circular-rigidity).  This is what forbids a rank exchange.
     A3  the rank identities driving the repair: just inside p_{k,+} the two
         real roots in (x_k,x_{k+1}) occupy modulus ranks k,k+1; just outside
         p_{k,-} the two real roots in (-y_{k+1},-y_k) do.  If the order were
         reversed both would hold simultaneously on a nonempty q-interval,
         forcing two distinct moduli to carry rank k.
     A4  local Morse orientation: which side of each critical parameter is the
         conjugate-pair side, i.e. nonemptiness of Sigma_k just inside and
         emptiness just outside.

(B)  eq:Asubset closed form, for lem:app-higher-confluence-amplitude's final
     paragraph ("A_k is a polynomial in [the packet symmetric functions] and in
     the coefficients of H_z divided by a power of the packet product", asserted
     but not derived).  With W the monic packet polynomial and Psi = H_p/W,

         A_S = (-1)^k  R_S^{-k}  prod_{nu in S} C(zeta_nu)/Psi(zeta_nu),

     which has NO residue denominator, so holomorphy through a confluence of
     any order is manifest.  Checked against eq:Asubset, including near a
     confluence where eq:Asubset is 0/0.

(C)  thm:q-rank-order / eq:q-rate.  The proof displays u_k but never the step
     that carries the leading term.  Verify the u = 0 value of eq:q-tail-closed,
         L_k(0) - L_inf(0) = 2 q^{k+1/2}/(1-q) + O(q^{3k+3/2}),
         L_k(u_k) - L_k(0) = O(q^{2k+1}),
     and eq:q-rate itself against directly computed p_{q,k}.

(D)  prop:app-L1-rational.  Is the degree-drop parameter real?
     l(z) = [t^R] H_z = (1-z) C_R + z A_R with A_R, C_R real, so yes -- it lies
     OFF C\R, where prop:app-L1 does its work.  Stronger than "Lebesgue-null".

(E)  thm:transfer ("For k<R the entries on the first sub- and
     super-diagonals are positive", no formula).  Identify the complementary
     Toeplitz minors and check whether they are RECTANGULAR, i.e. whether
     thm:hook applies to them directly.

Every displayed quantity is asserted.
"""

import itertools
import random

import mpmath as mp
import sympy as sp

mp.mp.dps = 40


# ===================================================================== symbol

class Symbol:
    """f(t) = e^{-gamma t} prod (1 - t/x_i) / prod (1 + t/y_j)."""

    def __init__(self, xs, ys, gamma=0):
        self.xs = [mp.mpf(v) for v in xs]
        self.ys = [mp.mpf(v) for v in ys]
        self.gamma = mp.mpf(gamma)

    def f(self, t):
        v = mp.exp(-self.gamma * t)
        for x in self.xs:
            v *= 1 - t / x
        for y in self.ys:
            v /= 1 + t / y
        return v

    def logder(self, t):
        """f'/f = -gamma - sum 1/(x_i - t) - sum 1/(y_j + t)."""
        s = -self.gamma
        for x in self.xs:
            s -= 1 / (x - t)
        for y in self.ys:
            s -= 1 / (y + t)
        return s

    def A_coeffs(self):
        """ascending coefficients of A = prod(1 - t/x_i); gamma must be 0."""
        assert self.gamma == 0
        c = [mp.mpf(1)]
        for x in self.xs:
            c = _pmul(c, [mp.mpf(1), -1 / x])
        return c

    def C_coeffs(self):
        c = [mp.mpf(1)]
        for y in self.ys:
            c = _pmul(c, [mp.mpf(1), 1 / y])
        return c

    def level_roots(self, q):
        """roots of A + q C (the level-(-q) points), gamma = 0."""
        A, C = self.A_coeffs(), self.C_coeffs()
        n = max(len(A), len(C))
        A = A + [mp.mpf(0)] * (n - len(A))
        C = C + [mp.mpf(0)] * (n - len(C))
        H = [a + q * c for a, c in zip(A, C)]
        while len(H) > 1 and H[-1] == 0:
            H.pop()
        return mp.polyroots(list(reversed(H)), maxsteps=300, extraprec=300)


def _pmul(u, v):
    w = [mp.mpf(0)] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            w[i + j] += a * b
    return w


def bisect(g, lo, hi, pad=mp.mpf('1e-14')):
    lo, hi = lo + pad * (hi - lo), hi - pad * (hi - lo)
    glo = g(lo)
    if mp.sign(glo) == mp.sign(g(hi)):
        return None
    for _ in range(500):
        mid = (lo + hi) / 2
        gm = g(mid)
        if gm == 0:
            return mid
        if mp.sign(gm) == mp.sign(glo):
            lo, glo = mid, gm
        else:
            hi = mid
    return (lo + hi) / 2


def endpoints(sym, k):
    """tau_{k,pm}, q_{k,pm} = |f(tau_{k,pm})|, p_{k,pm}."""
    if k + 1 > len(sym.xs) or k + 1 > len(sym.ys):
        return None
    tp = bisect(sym.logder, sym.xs[k - 1], sym.xs[k])
    tm = bisect(sym.logder, -sym.ys[k], -sym.ys[k - 1])
    if tp is None or tm is None:
        return None
    fp, fm = sym.f(tp), sym.f(tm)
    assert fp < 0 and fm < 0, "critical values must be negative"
    qp, qm = -fp, -fm
    return dict(tau_p=tp, tau_m=tm, q_p=qp, q_m=qm,
                p_p=1 / (1 + qp), p_m=1 / (1 + qm))


# ============================================================= (A) the ordering

def A1_adversarial_search(trials=2000, seed=20260728):
    print("=" * 74)
    print("(A1) randomized adversarial search for  q_{k,-} <= q_{k,+}")
    print("     (equivalently for a violation of  p_{k,-} < p_{k,+})")
    print("=" * 74)
    rng = random.Random(seed)
    worst = None
    tested = 0
    for _ in range(trials):
        N = rng.randint(4, 7)
        # deliberately wild scales: independent log-uniform spreads for x and y,
        # plus occasional near-coincident parameters and gamma > 0
        sx = rng.uniform(-3, 3)
        sy = rng.uniform(-3, 3)
        spread_x = rng.uniform(0.05, 2.5)
        spread_y = rng.uniform(0.05, 2.5)
        xs = sorted(10 ** (sx + spread_x * rng.random()) for _ in range(N))
        ys = sorted(10 ** (sy + spread_y * rng.random()) for _ in range(N))
        if min(min(b / a for a, b in zip(xs, xs[1:])),
               min(b / a for a, b in zip(ys, ys[1:]))) < 1 + 1e-9:
            continue
        gamma = 0 if rng.random() < 0.7 else 10 ** rng.uniform(-4, 1)
        sym = Symbol(xs, ys, gamma)
        for k in (1, 3, 5):
            d = endpoints(sym, k)
            if d is None:
                continue
            tested += 1
            ratio = d['q_p'] / d['q_m']          # < 1 is the claim
            # p_{k,pm} = 1/(1+q_{k,pm}) lies in (0,1) whenever q > 0; test the
            # scale-free quantity q, since p rounds to 0 or 1 for extreme q.
            assert d['q_p'] > 0 and d['q_m'] > 0
            assert ratio < 1, (
                f"ORDERING VIOLATED: k={k} gamma={gamma} xs={xs} ys={ys} "
                f"q_+={d['q_p']} q_-={d['q_m']}")
            if worst is None or ratio > worst[0]:
                worst = (ratio, k, gamma, xs, ys)
    print(f"  {tested} (symbol, k) pairs tested; no violation.")
    print(f"  worst case  q_+/q_-  = {mp.nstr(worst[0], 10)} < 1")
    print(f"    at k={worst[1]}, gamma={worst[2]}")
    print(f"    x={[float(v) for v in worst[3]]}")
    print(f"    y={[float(v) for v in worst[4]]}")
    print("  Random configurations stay far from equality; A1b supplies the")
    print("  family that approaches it.")
    return worst


def A1b_tightness():
    """Self-dual geometric family: q_- = 1/q_+ exactly, and q_+ -> 1."""
    print()
    print("=" * 74)
    print("(A1b) the inequality is TIGHT: a family with q_+/q_-  ->  1")
    print("=" * 74)
    prev = None
    for R in (4, 40, 1000, 10 ** 4, 10 ** 6, 10 ** 8):
        xs = [mp.mpf(R) ** i for i in range(7)]
        mp.mp.dps = max(40, 20 + 2 * len(str(R)) * 7)
        sym = Symbol(xs, xs)                      # x = y: f(-t) = 1/f(t)
        d = endpoints(sym, 1)
        # self-duality: tau_{1,-} = -tau_{1,+} and f(tau_{1,-}) = 1/f(tau_{1,+})
        assert abs(d['tau_m'] + d['tau_p']) < mp.mpf('1e-20') * d['tau_p'], \
            "self-dual symbol must have tau_- = -tau_+"
        assert abs(d['q_m'] - 1 / d['q_p']) < mp.mpf('1e-20') / d['q_p'], \
            "self-dual symbol must have q_- = 1/q_+"
        ratio = d['q_p'] / d['q_m']
        assert ratio < 1, f"R={R}: ordering violated, ratio={ratio}"
        print(f"  R={R:6d}: tau_+={mp.nstr(d['tau_p'], 8):>14s}  "
              f"q_+={mp.nstr(d['q_p'], 10)}  q_+/q_-={mp.nstr(ratio, 10)}")
        if prev is not None:
            assert ratio > prev, "ratio must increase toward 1"
        prev = ratio
    assert prev > mp.mpf('0.99'), f"family did not approach equality: {prev}"
    print("  On x = y the ordering is EXACTLY  q_+ < 1, and q_+ -> 1 as the")
    print("  parameter ratio grows.  So p_{k,-} < p_{k,+} has no slack to")
    print("  spend: it must be proved, and 'both collisions simple' (the")
    print("  stratum hypothesis) does not supply it -- lem:pick-rigidity")
    print("  already makes every nonzero critical point nondegenerate.")


def A2_modulus_separation():
    print()
    print("=" * 74)
    print("(A2) two distinct level roots share a modulus only as a conjugate")
    print("     pair  (lem:circular-rigidity) -- the rank-exchange obstruction")
    print("=" * 74)
    cases = [([1, 2, 4, 8, 16, 32], [1.5, 3, 6, 12, 24, 48]),
             ([1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6]),
             ([0.5, 0.6, 0.7, 5, 6, 7], [3, 4, 5, 6, 7, 8])]
    checked = 0
    for xs, ys in cases:
        sym = Symbol(xs, ys)
        for q in [mp.mpf(v) for v in
                  ('0.001', '0.01', '0.1', '0.37', '1', '2.5', '10', '100')]:
            roots = sym.level_roots(q)
            for a, b in itertools.combinations(range(len(roots)), 2):
                za, zb = roots[a], roots[b]
                if abs(abs(za) - abs(zb)) > mp.mpf('1e-25') * abs(za):
                    continue
                # equal modulus: must be a genuine conjugate pair or the same root
                same = abs(za - zb) < mp.mpf('1e-20') * max(abs(za), 1)
                conj = abs(za - mp.conj(zb)) < mp.mpf('1e-20') * max(abs(za), 1)
                assert same or conj, (
                    f"equal moduli, not conjugate: {za} {zb} at q={q}")
                checked += 1
    print(f"  {checked} equal-modulus pairs found; every one is a conjugate pair.")
    print("  No pair of distinct real roots ever shares a modulus, and no")
    print("  nonreal root ever crosses the modulus of a real one.")


def A3_rank_identities():
    print()
    print("=" * 74)
    print("(A3) rank identities at the two ends of the band")
    print("=" * 74)
    cases = [([1, 2, 4, 8, 16, 32], [1.5, 3, 6, 12, 24, 48], 1),
             ([1, 2, 4, 8, 16, 32], [1.5, 3, 6, 12, 24, 48], 3),
             ([1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6], 1),
             ([0.5, 0.6, 0.7, 5, 6, 7], [3, 4, 5, 6, 7, 8], 1)]
    for xs, ys, k in cases:
        sym = Symbol(xs, ys)
        d = endpoints(sym, k)
        eps = mp.mpf('1e-8')

        # (i) q just BELOW q_{k,+}: two real roots in (x_k, x_{k+1}) at ranks k,k+1
        q = d['q_p'] * (1 - eps)
        roots = sorted(sym.level_roots(q), key=lambda z: abs(z))
        real_in_gap = sorted(
            [mp.re(z) for z in roots
             if abs(mp.im(z)) < mp.mpf('1e-20')
             and sym.xs[k - 1] < mp.re(z) < sym.xs[k]])
        assert len(real_in_gap) == 2, f"expected 2 real roots, got {real_in_gap}"
        s1, s2 = real_in_gap
        rank_s1 = sum(1 for z in roots if abs(z) < s1 * (1 - mp.mpf('1e-20'))) + 1
        rank_s2 = sum(1 for z in roots if abs(z) < s2 * (1 - mp.mpf('1e-20'))) + 1
        assert (rank_s1, rank_s2) == (k, k + 1), \
            f"positive-gap ranks {(rank_s1, rank_s2)} != {(k, k+1)}"

        # (ii) q just ABOVE q_{k,-}: two real roots in (-y_{k+1},-y_k) at ranks k,k+1
        q = d['q_m'] * (1 + eps)
        roots = sorted(sym.level_roots(q), key=lambda z: abs(z))
        neg_in_gap = sorted(
            [-mp.re(z) for z in roots
             if abs(mp.im(z)) < mp.mpf('1e-20')
             and -sym.ys[k] < mp.re(z) < -sym.ys[k - 1]])
        assert len(neg_in_gap) == 2, f"expected 2 real roots, got {neg_in_gap}"
        u1, u2 = neg_in_gap
        rank_u1 = sum(1 for z in roots if abs(z) < u1 * (1 - mp.mpf('1e-20'))) + 1
        rank_u2 = sum(1 for z in roots if abs(z) < u2 * (1 - mp.mpf('1e-20'))) + 1
        assert (rank_u1, rank_u2) == (k, k + 1), \
            f"negative-gap ranks {(rank_u1, rank_u2)} != {(k, k+1)}"

        print(f"  x={xs}\n  y={ys}  k={k}")
        print(f"    q_+={mp.nstr(d['q_p'], 8)}  q_-={mp.nstr(d['q_m'], 8)}  "
              f"(q_- > q_+ : {d['q_m'] > d['q_p']})")
        print(f"    just inside p_{{{k},+}}: real roots {mp.nstr(s1, 8)}, "
              f"{mp.nstr(s2, 8)} at ranks {rank_s1},{rank_s2}")
        print(f"    just outside p_{{{k},-}}: real roots -{mp.nstr(u1, 8)}, "
              f"-{mp.nstr(u2, 8)} at ranks {rank_u1},{rank_u2}")
    print("  Both rank identities hold.  Were q_{k,-} < q_{k,+}, both would hold")
    print("  simultaneously for every q in (q_{k,-}, q_{k,+}); by (A2) each real")
    print("  root's modulus rank is constant there, so rank k would be carried")
    print("  by two distinct moduli.  Contradiction, so q_{k,-} > q_{k,+}.")


def A4_morse_orientation():
    print()
    print("=" * 74)
    print("(A4) local orientation: conjugate pair inside, two real roots outside")
    print("=" * 74)
    cases = [([1, 2, 4, 8, 16, 32], [1.5, 3, 6, 12, 24, 48], 1),
             ([1, 2, 4, 8, 16, 32], [1.5, 3, 6, 12, 24, 48], 3)]
    for xs, ys, k in cases:
        sym = Symbol(xs, ys)
        d = endpoints(sym, k)
        for tag, q_in, q_out in (
                (f"p_{{{k},+}}", d['q_p'] * (1 + mp.mpf('1e-6')),
                 d['q_p'] * (1 - mp.mpf('1e-6'))),
                (f"p_{{{k},-}}", d['q_m'] * (1 - mp.mpf('1e-6')),
                 d['q_m'] * (1 + mp.mpf('1e-6')))):
            for lab, q in (("inside", q_in), ("outside", q_out)):
                roots = sorted(sym.level_roots(q), key=lambda z: abs(z))
                tk, tk1 = roots[k - 1], roots[k]
                tie = abs(abs(tk) - abs(tk1)) < mp.mpf('1e-25') * abs(tk)
                if lab == "inside":
                    assert tie and abs(mp.im(tk)) > 0, \
                        f"{tag} inside: ranks k,k+1 not an equimodular pair"
                else:
                    assert not tie, f"{tag} outside: ranks k,k+1 still equimodular"
                print(f"  k={k} {tag} {lab:7s}: |t_{k}|={mp.nstr(abs(tk), 10)} "
                      f"|t_{k+1}|={mp.nstr(abs(tk1), 10)} "
                      f"equimodular={tie}")
    print("  Sigma_k is nonempty just inside each endpoint and empty just")
    print("  outside, so both p_{k,pm} are genuine relative boundary points.")


# =========================================== (B) the amplitude closed form

def B_amplitude_closed_form():
    print()
    print("=" * 74)
    print("(B) eq:Asubset without residue denominators")
    print("    A_S = (-1)^k R_S^{-k} prod_{nu in S} C(zeta_nu)/Psi(zeta_nu)")
    print("=" * 74)
    mp.mp.dps = 60

    def run(xs, ys, p, k, label, subset=None):
        sym = Symbol(xs, ys)
        q = (1 - p) / p
        zet = sym.level_roots(q)                 # zeros of H_p up to the factor p
        zet = sorted(zet, key=lambda z: abs(z))
        S = list(range(k)) if subset is None else subset
        zs = [zet[i] for i in S]

        def C(t):
            v = mp.mpc(1)
            for y in sym.ys:
                v *= 1 + t / y
            return v

        def fprime(t):
            return sym.f(t) * sym.logder(t)

        # ---- eq:Asubset as printed
        vand = mp.mpc(1)
        for a, b in itertools.combinations(range(k), 2):
            vand *= zs[b] - zs[a]
        lhs = (-1) ** (k * (k + 1) // 2) * vand ** 2
        for z in zs:
            lhs *= z ** (-k) / (p * fprime(z))

        # ---- closed form.  H_p = p*(A + qC) as a polynomial; W = packet monic;
        #      Psi = H_p / W.
        A, Cc = sym.A_coeffs(), sym.C_coeffs()
        nn = max(len(A), len(Cc))
        A = A + [mp.mpf(0)] * (nn - len(A))
        Cc = Cc + [mp.mpf(0)] * (nn - len(Cc))
        Hc = [p * (a + q * c) for a, c in zip(A, Cc)]     # ascending
        while len(Hc) > 1 and Hc[-1] == 0:
            Hc.pop()

        def polyval(coeffs, t):
            v = mp.mpc(0)
            for c in reversed(coeffs):
                v = v * t + c
            return v

        def Wval(t):
            v = mp.mpc(1)
            for z in zs:
                v *= t - z
            return v

        Rs = mp.mpc(1)
        for z in zs:
            Rs *= z
        rhs = (-1) ** k * Rs ** (-k)
        for z in zs:
            # Psi(z) = H_p(z)/W(z) evaluated by the limit-free route:
            # H_p = W * Psi with Psi entire, so Psi(z) = H_p'(z)/W'(z) at a
            # simple packet root -- but that reintroduces a 0/0 at a confluence.
            # Instead divide the polynomials once and evaluate.
            Psi = _poly_div(Hc, zs)
            rhs *= C(z) / polyval(Psi, z)
        err = abs(lhs - rhs) / max(abs(lhs), mp.mpf(1))
        print(f"  {label}: A_S(eq:Asubset) = {mp.nstr(lhs, 12)}")
        print(f"  {' ' * len(label)}  A_S(closed form) = {mp.nstr(rhs, 12)}"
              f"   rel.err = {mp.nstr(err, 3)}")
        assert err < mp.mpf('1e-40'), f"{label}: closed form fails, err={err}"
        return lhs, rhs

    run([1, 2, 4, 8, 16], [1.5, 3, 6, 12, 24], mp.mpf('0.4'), 1, "k=1")
    run([1, 2, 4, 8, 16], [1.5, 3, 6, 12, 24], mp.mpf('0.4'), 3, "k=3")
    run([1, 2, 4, 8, 16], [1.5, 3, 6, 12, 24], mp.mpf('0.62'), 3, "k=3, p=.62")

    # a genuine near-confluence internal to the packet: p at the rank-1 upper
    # edge makes t_1, t_2 collide, so a k=3 packet contains a colliding pair.
    sym = Symbol([1, 2, 4, 8, 16], [1.5, 3, 6, 12, 24])
    d = endpoints(sym, 1)
    p_star = d['p_p']
    for delta in ('1e-6', '1e-9', '1e-12'):
        p = p_star * (1 + mp.mpf(delta))          # band side: conjugate pair
        lhs, rhs = run([1, 2, 4, 8, 16], [1.5, 3, 6, 12, 24], p, 3,
                       f"near-confluence 1+{delta}")
        assert abs(rhs) > mp.mpf('1e-30'), "closed form degenerates"
    print("  The closed form stays finite and nonzero through the collision,")
    print("  with no canceling 0/0: holomorphy is manifest for every")
    print("  confluence order, which is what lem:app-higher-confluence-amplitude")
    print("  asserts without deriving.")
    mp.mp.dps = 40


def _poly_div(H, roots):
    """H (ascending coefficients) divided by prod (t - root); exact synthetic."""
    cur = list(H)
    for r in roots:
        # descending synthetic division
        desc = list(reversed(cur))
        out = [desc[0]]
        for c in desc[1:]:
            out.append(c + out[-1] * r)
        rem = out.pop()
        assert abs(rem) < mp.mpf('1e-25') * max(
            1, max(abs(c) for c in desc)), f"nonzero remainder {rem}"
        cur = list(reversed(out))
    return cur


# ================================================= (C) the q-model rate

def C_qmodel_rate():
    print()
    print("=" * 74)
    print("(C) thm:q-rank-order eq:q-rate -- the undisplayed derivation")
    print("=" * 74)
    mp.mp.dps = 60
    M = 4000                                    # tail truncation for the sums

    def ell(x):
        return mp.log(mp.tanh(x / 2))

    for q in [mp.mpf('0.3'), mp.mpf('0.5'), mp.mpf('0.7')]:
        a = -mp.log(q)

        def Am(m):
            return (m + mp.mpf(1) / 2) * a

        def Lk(u, k):
            return (mp.fsum(ell(Am(m) + u) for m in range(k))
                    + mp.fsum(ell(Am(m) - u) for m in range(M)))

        def Linf(u):
            return mp.fsum(ell(Am(m) + u) + ell(Am(m) - u) for m in range(M))

        Aq = -mp.diff(Linf, mp.mpf(0), 2)
        assert Aq > 0, f"A_q = {Aq} must be positive"
        Mq = mp.exp(Linf(0))
        pq = 1 / (1 + Mq)
        print(f"\n  q={q}:  A_q={mp.nstr(Aq, 10)}  M_q={mp.nstr(Mq, 10)}  "
              f"p_q={mp.nstr(pq, 12)}")

        for k in (3, 5, 7, 9):
            # step 1: the value shift at u = 0
            shift = Lk(mp.mpf(0), k) - Linf(0)
            pred_shift = 2 * q ** (k + mp.mpf(1) / 2) / (1 - q)
            r1 = abs(shift - pred_shift) / q ** (3 * k + mp.mpf(1.5))
            # step 2: maximizer displacement and its effect on the maximum
            uk = mp.re(mp.findroot(
                lambda u: mp.diff(lambda v: Lk(v, k), u), mp.mpf(0)))
            pred_uk = -2 * q ** (k + mp.mpf(1) / 2) / ((1 - q) * Aq)
            r2 = abs(uk - pred_uk) / q ** (2 * k + 1)
            bump = mp.re(Lk(uk, k) - Lk(mp.mpf(0), k))
            r3 = bump / q ** (2 * k + 1)
            # step 3: eq:q-rate
            Mqk = mp.re(mp.exp(Lk(uk, k)))
            pqk = 1 / (1 + Mqk)
            pred_rate = (2 * Mq / ((1 - q) * (1 + Mq) ** 2)
                         * q ** (k + mp.mpf(1) / 2))
            r4 = abs((pq - pqk) - pred_rate) / q ** (2 * k + 1)
            print(f"    k={k}: L_k(0)-L_inf(0)={mp.nstr(shift, 10)} vs "
                  f"2q^(k+1/2)/(1-q)={mp.nstr(pred_shift, 10)}  "
                  f"diff/q^(3k+3/2)={mp.nstr(r1, 4)}")
            print(f"          u_k={mp.nstr(uk, 10)} vs pred={mp.nstr(pred_uk, 10)}"
                  f"   diff/q^(2k+1)={mp.nstr(r2, 4)}")
            print(f"          L_k(u_k)-L_k(0)={mp.nstr(bump, 6)}  "
                  f"/q^(2k+1)={mp.nstr(r3, 4)}")
            print(f"          p_q-p_qk={mp.nstr(pq - pqk, 12)} vs eq:q-rate="
                  f"{mp.nstr(pred_rate, 12)}  diff/q^(2k+1)={mp.nstr(r4, 4)}")
            assert r1 < 20, f"step-1 residual not O(q^(3k+3/2)): {r1}"
            assert r2 < 20, f"u_k residual not O(q^(2k+1)): {r2}"
            assert 0 < r3 < 20, f"maximum bump not O(q^(2k+1)): {r3}"
            assert r4 < 20, f"eq:q-rate residual not O(q^(2k+1)): {r4}"
            assert pq - pqk > 0, "bands must approach p_q from below"
    print("\n  eq:q-rate confirmed.  The step that carries the leading term is")
    print("  L_k(0)-L_inf(0) = -sum_{m>=k} ell(A_m) = 2q^(k+1/2)/(1-q)+O(q^(3k+3/2)),")
    print("  which the proof never displays; the u_k expansion it does display")
    print("  only certifies that the maximizer shift is O(q^(2k+1)).")
    mp.mp.dps = 40


# ============================== (D) reality of the degree-drop parameter

def D_degree_drop_real():
    print()
    print("=" * 74)
    print("(D) prop:app-L1-rational: the degree-drop parameter is REAL")
    print("=" * 74)
    z, t = sp.symbols('z t')
    cases = [([sp.Rational(1, 2)], [sp.Rational(1, 3)], "a=b=1"),
             ([sp.Rational(1, 2), sp.Rational(1, 5)],
              [sp.Rational(1, 3), sp.Rational(1, 7)], "a=b=2"),
             ([sp.Rational(1, 2)],
              [sp.Rational(1, 3), sp.Rational(1, 7)], "a=1,b=2"),
             ([sp.Rational(1, 2), sp.Rational(1, 5), sp.Rational(1, 11)],
              [sp.Rational(1, 3)], "a=3,b=1")]
    for xs, ys, label in cases:
        A = sp.expand(sp.prod([1 - t * x for x in xs]))
        C = sp.expand(sp.prod([1 + t * y for y in ys]))
        R = max(len(xs), len(ys))
        H = sp.expand((1 - z) * C + z * A)
        lead = sp.expand(sp.Poly(H, t).coeff_monomial(t ** R))
        AR = sp.Poly(A, t).coeff_monomial(t ** R) if sp.degree(A, t) >= R else 0
        CR = sp.Poly(C, t).coeff_monomial(t ** R) if sp.degree(C, t) >= R else 0
        assert sp.simplify(lead - ((1 - z) * CR + z * AR)) == 0, \
            f"{label}: [t^R]H_z != (1-z)C_R + z A_R"
        assert sp.im(sp.nsimplify(AR)) == 0 and sp.im(sp.nsimplify(CR)) == 0, \
            f"{label}: A_R or C_R not real"
        sols = sp.solve(sp.Eq(lead, 0), z)
        for s in sols:
            assert sp.im(sp.nsimplify(s)) == 0, f"{label}: complex drop at {s}"
        print(f"  {label}: R={R}  A_R={AR}  C_R={CR}  "
              f"[t^R]H_z={sp.simplify(lead)}  drop at z={sols}  (all real)")
    print("  A_R and C_R are real (products of the positive parameters up to a")
    print("  sign), so [t^R]H_z is a real affine function of z and its zero is")
    print("  real.  It therefore lies OUTSIDE C\\R, where prop:app-L1's")
    print("  Stieltjes identification is carried out -- a stronger and cleaner")
    print("  statement than 'Lebesgue-null'.")


# ============================ (E) the transfer block's off-diagonal minors

def E_transfer_offdiagonals():
    print()
    print("=" * 74)
    print("(E) thm:transfer: which minors are the off-diagonal entries?")
    print("=" * 74)
    x = sp.symbols('x')

    def dcoeffs(gamma, alphas, betas, order):
        s = sp.Integer(1)
        if gamma:
            s = sum((gamma * x) ** n / sp.factorial(n) for n in range(order + 1))
        for al in alphas:
            s = sp.expand(s * (1 + al * x))
        for be in betas:
            s = sp.expand(s * sum((be * x) ** n for n in range(order + 1)))
        s = sp.series(s, x, 0, order + 1).removeO()
        P = sp.Poly(s, x)
        return [P.coeff_monomial(x ** n) for n in range(order + 1)]

    ds = dcoeffs(sp.Integer(1), [sp.Rational(1, 2)], [sp.Rational(1, 3)], 18)

    def T(n, k):
        def d(i):
            return ds[i] if 0 <= i < len(ds) else sp.Integer(0)
        return sp.Matrix(n, n, lambda i, j: d(k + j - i))

    for (n, k) in [(5, 1), (6, 1), (7, 3), (8, 3)]:
        m = n - k
        Tn = T(n, k)
        Delta = Tn.det()
        assert Delta > 0
        E = sp.diag(*[(-1) ** i for i in range(n)])
        K = (E * Tn.inv() * E).extract(list(range(m)), list(range(k, n)))
        bad = []
        for u in range(m):
            for v in range(m):
                rows = [i for i in range(n) if i != k + v]
                cols = [j for j in range(n) if j != u]
                minor = Tn.extract(rows, cols).det()
                assert sp.simplify(K[u, v] - minor / Delta) == 0, \
                    f"n={n},k={k}: entry ({u},{v}) is not the stated minor"
                if abs(u - v) <= 1:
                    is_interval = (rows == list(range(rows[0], rows[-1] + 1))
                                   and cols == list(range(cols[0], cols[-1] + 1)))
                    assert minor > 0, f"n={n},k={k}: off-diagonal minor {minor} <= 0"
                    if not is_interval:
                        bad.append((u, v, k + v, u))
        print(f"  n={n},k={k}: every entry K[u,v] = det T_{{n,k}}"
              f"[rows != {{k+v}}, cols != {{u}}] / Delta_{{n,k}};  all "
              f"|u-v|<=1 entries > 0")
        print(f"    of the {(3*m-2)}-ish tridiagonal entries, "
              f"{len(bad)} have a non-interval index set "
              f"(so they are NOT rectangular minors)")
    print("  The entries are complementary minors of size n-1 whose row and")
    print("  column sets are intervals with ONE hole.  Except when the hole is")
    print("  at an end, they are not rectangular, so thm:hook (which is stated")
    print("  for rectangular minors only) does not apply to them directly:")
    print("  positivity needs the skew Jacobi-Trudi shape, not eq:hook-criterion.")


if __name__ == '__main__':
    A1_adversarial_search()
    A1b_tightness()
    A2_modulus_separation()
    A3_rank_identities()
    A4_morse_orientation()
    B_amplitude_closed_form()
    C_qmodel_rate()
    D_degree_drop_real()
    E_transfer_offdiagonals()
    print()
    print("=" * 74)
    print("ALL R3 CHECKS PASSED")
    print("=" * 74)
