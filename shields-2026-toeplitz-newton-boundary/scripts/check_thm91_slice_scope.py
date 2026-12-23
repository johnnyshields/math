r"""Paper section 4 (Möbius collapse and the point-to-band opening) --
lem:mobius-quadratic-packet, its closing sentence "The active rank-one switching
set is exactly [p_-,p_+]".

The lemma quantifies over the symbols on the slice eq:normalized-slice with E > 0,
alpha_1 >= delta and beta_1 >= delta.  That family contains RATIONAL symbols, as
thm:square-root-opening's proof states when it invokes prop:app-L1-rational, and
a rational symbol has a and b finite, so it lies outside the generic bi-infinite
simple-factor stratum of subsec:prelim-symbols.  The parts below decide, by
computation on explicit rational members of the slice, whether the closing sentence
survives there.  Exact sympy for the endpoints and the critical points, mpmath at
50 digits for the root sweeps.  Every claim is asserted, not printed.

  A. Two rational witnesses at small E, one with a = b = 3 and one with a = 3,
     b = 2.  For each: the radial-rank-one critical points of f are computed
     exactly, p_pm from eq:pkpm, and the whole parameter interval is swept.  The
     assertions are that the modulus-minimal zero of H_p is nonreal exactly on
     (p_-,p_+), a real double zero exactly at p_pm, and real of strictly smaller
     modulus than every other zero elsewhere -- so Sigma_1 cap (0,1) is exactly
     the closed interval [p_-,p_+] and the sentence holds on a rational member of
     the slice.  The endpoints are obtained twice over, from eq:pkpm applied to the
     critical points and from the real roots in (0,1) of the discriminant of H_p in
     t, and the two are required to agree to 25 digits; the sweep runs at spacing
     1/120 against a band of width about 0.3.  Falsified by an equimodular parameter outside [p_-,p_+], which
     would make the sentence itself wrong rather than merely misattributed.
     The a = b = 3 witness also carries the degree drop of H_p at p = 1/2, where
     one zero escapes to infinity, so the sweep passes through the one parameter
     of (0,1) at which the leading coefficient vanishes.

  B. The inputs the argument consumes, checked on the same witnesses: at every
     equimodular parameter the two zeros on the minimal circle are exactly a
     simple conjugate pair with every other zero strictly outside, which is what
     lem:circular-rigidity and lem:pick-rigidity give and is what makes the set of
     such parameters open; and the ends of (0,1) are not equimodular.  Nothing
     here uses nonrationality.

  C. Activity, on the same witnesses.  At an interior band parameter the two
     branches exchange dominance: log|t_+| - log|t_-| is nonzero and of opposite
     signs on the two sides of the real axis.  Falsified by the two branches
     keeping one ordering across the axis.

  D. The flat quantifier "E > 0".  Two rational members of the slice with
     E >= delta break the existence half of eq:mobius-edge-expansion, so the
     closing sentence needs an upper bound on E in terms of delta:
       D(z) = (1+3z/10)^2/(1-2z/5): f has exactly ONE critical point, at
       t = 25/3 > 0, and Sigma_1 cap (0,1) = (0, 21/25].  There is no p_-, and the
       switching set reaches the endpoint 0.
       D(z) = (1+3z/10)^2 divided the other way, (1+2z/5)/((1-3z/10)^2): the
       positive critical point has f(tau) = 0, so lem:pick-rigidity's own
       restriction excludes it and lem:radial-rank does not apply; p_+ = 1.
     Both need E >= delta, and E < delta forces alpha_1 > E >= alpha_2 and
     beta_1 > E >= beta_2, hence strict separation of the first two zeros and of
     the first two poles.  Asserted.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 50

t, p = sp.symbols("t p")


# ---------------- the slice
class Symbol:
    """A rational Schoenberg--Edrei symbol given by its parameter lists, checked
    against eq:normalized-slice and the hypotheses of lem:mobius-quadratic-packet."""

    def __init__(self, alphas, betas, delta):
        self.alphas = sorted(alphas, reverse=True)
        self.betas = sorted(betas, reverse=True)
        self.delta = delta
        self.gamma = sp.Integer(0)
        # eq:normalized-slice: gamma + sum alpha + sum beta = 1, i.e. d_1 = 1.
        assert self.gamma + sum(self.alphas) + sum(self.betas) == 1
        self.a1, self.b1 = self.alphas[0], self.betas[0]
        self.E = 1 - self.a1 - self.b1
        self.EA = self.gamma + sum(self.alphas[1:])
        self.EC = sum(self.betas[1:])
        assert self.E == self.EA + self.EC
        assert self.E > 0
        assert self.a1 >= delta and self.b1 >= delta
        # rational, so a and b are finite: outside the generic bi-infinite stratum.
        self.a, self.b = len(self.alphas), len(self.betas)
        assert self.a >= 1 and self.b >= 1  # two-sided
        self.R = max(self.a, self.b)
        assert self.R > 1  # thm:square-root-opening's factor count for E > 0
        self.A = sp.expand(sp.prod([1 - al * t for al in self.alphas]))
        self.C = sp.expand(sp.prod([1 + be * t for be in self.betas]))
        self.f = self.A / self.C
        self.H = sp.expand((1 - p) * self.C + p * self.A)
        self.p0 = self.b1 + self.EC
        self.r2 = self.a1 * self.b1 * self.E + (1 - self.E) * self.EA * self.EC
        self._affine = self.affine_coeffs()

    def h_coeffs(self, pv):
        """The coefficients of H_{pv} in t, highest first, with vanishing leading
        coefficients stripped so that a degree drop is handled rather than hit."""
        poly = sp.Poly(sp.expand(self.H.subs(p, sp.Rational(pv))), t)
        cs = list(poly.all_coeffs())
        while cs and cs[0] == 0:
            cs.pop(0)
        return cs

    def affine_coeffs(self):
        """The coefficients of H_p in t as exact affine functions of p, highest
        first: H_p = (1-p)C + pA of eq:Hp is affine in p coefficientwise."""
        poly = sp.Poly(sp.expand(self.H), t)
        out = []
        for cc in poly.all_coeffs():
            c0 = sp.nsimplify(cc.subs(p, 0))
            c1 = sp.nsimplify(sp.diff(cc, p))
            assert sp.diff(cc, p, 2) == 0
            out.append((to_mp(c0), to_mp(c1)))
        return out

    def roots(self, pv):
        """The zeros of H_{pv} ordered by modulus, at mpmath precision."""
        return self.roots_complex(to_mp(sp.Rational(pv)))

    def roots_complex(self, zv):
        """The zeros of H_z at a complex parameter, ordered by modulus."""
        cs = [c0 + c1 * zv for c0, c1 in self._affine]
        while cs and abs(cs[0]) < mp.mpf("1e-40"):
            cs.pop(0)
        if len(cs) == 2:
            return [-cs[1] / cs[0]]
        return sorted(mp.polyroots(cs, maxsteps=400, extraprec=400), key=abs)

    def critical_points(self):
        """The real critical points of f: the real zeros of A'C - AC' that are not
        poles of f.  The numerator carries a factor of every repeated denominator
        factor, and a pole is not a critical point."""
        num = sp.expand(sp.diff(self.A, t) * self.C - self.A * sp.diff(self.C, t))
        poles = set(sp.Poly(self.C, t).all_roots())
        return sorted(
            rt for rt in set(sp.Poly(num, t).all_roots())
            if rt.is_real and rt not in poles
        )

    def rank_one_critical(self):
        """The real critical points tau of f with f(tau) < 0 whose double level
        point has radial rank one: by lem:radial-rank, exactly one numerator zero
        in (0,tau) for tau > 0, or exactly one denominator pole in (-|tau|,0) for
        tau < 0.  Counted with multiplicity, as the lemma counts them."""
        xs = sorted(1 / al for al in self.alphas)
        ys = sorted(1 / be for be in self.betas)
        out = {}
        crit = self.critical_points()
        for tau in crit:
            val = self.f.subs(t, tau)
            if not val.is_real or val >= 0:
                continue
            if tau > 0 and len([x for x in xs if x < tau]) == 1:
                out["+"] = tau
            if tau < 0 and len([y for y in ys if y < -tau]) == 1:
                out["-"] = tau
        return out, crit

    def band(self):
        """p_pm by two independent exact routes: eq:pkpm applied to the
        radial-rank-one critical points of f, and the real roots in (0,1) of the
        discriminant of H_p in t, which are the parameters carrying a multiple
        zero.  Returns the two endpoints and the critical points, the endpoints at
        40 digits."""
        crit, _ = self.rank_one_critical()
        assert set(crit) == {"+", "-"}, crit
        via_crit = sorted(
            mp.mpf(str(sp.N(1 / (1 - self.f.subs(t, crit[key])), 40)))
            for key in ("-", "+")
        )
        disc = sp.Poly(sp.discriminant(sp.Poly(sp.expand(self.H), t)), p)
        in_unit = [rt for rt in disc.real_roots() if 0 < rt < 1]
        via_disc = sorted(mp.mpf(str(sp.N(rt, 40))) for rt in in_unit)
        assert len(via_disc) == 2, in_unit
        for u, v in zip(via_crit, via_disc):
            assert abs(u - v) < mp.mpf("1e-25"), (u, v)
        return via_disc[0], via_disc[1], crit


def to_mp(expr):
    e = sp.N(expr, 60)
    return mp.mpc(str(sp.re(e)), str(sp.im(e)))


WITNESS_1 = dict(
    alphas=[sp.Rational(21, 50), sp.Rational(1, 20), sp.Rational(3, 100)],
    betas=[sp.Rational(21, 50), sp.Rational(1, 20), sp.Rational(3, 100)],
    delta=sp.Rational(2, 5),
)
WITNESS_2 = dict(
    alphas=[sp.Rational(21, 50), sp.Rational(1, 20), sp.Rational(3, 100)],
    betas=[sp.Rational(9, 20), sp.Rational(1, 20)],
    delta=sp.Rational(2, 5),
)


# ---------------- A
def sweep(sym, npts=120):
    """The parameters of (0,1) at which the modulus-minimal zero of H_p is
    nonreal, and those at which it is a real double zero."""
    nonreal, double, real_sep = [], [], []
    for i in range(1, npts):
        pv = mp.mpf(i) / npts
        if pv in (mp.mpf(0), mp.mpf(1)):
            continue
        rr = sym.roots(sp.Rational(i, npts))
        r0 = rr[0]
        if abs(mp.im(r0)) > mp.mpf("1e-20"):
            nonreal.append(pv)
            assert len(rr) >= 2
            assert abs(abs(rr[0]) - abs(rr[1])) < mp.mpf("1e-25"), pv
        elif len(rr) >= 2 and abs(abs(rr[0]) - abs(rr[1])) < mp.mpf("1e-20"):
            double.append(pv)
        else:
            real_sep.append(pv)
    return nonreal, double, real_sep


def part_A():
    """Sigma_1 cap (0,1) on two rational members of the slice."""
    for name, spec in (("a=b=3", WITNESS_1), ("a=3,b=2", WITNESS_2)):
        sym = Symbol(**spec)
        lo, hi, crit = sym.band()
        assert lo < hi, (name, lo, hi)
        assert 0 < lo and hi < 1, (name, lo, hi)

        # The sweep: nonreal exactly inside, real and separated exactly outside.
        nonreal, double, real_sep = sweep(sym)
        for pv in nonreal:
            assert lo < pv < hi, (name, "nonreal outside the band", pv, lo, hi)
        for pv in real_sep:
            assert pv <= lo or pv >= hi, (name, "separated inside the band", pv)
        assert nonreal, name
        # No equimodular parameter of the sweep outside [p_-,p_+].
        for pv in double:
            assert lo - mp.mpf("1e-8") <= pv <= hi + mp.mpf("1e-8"), (name, pv)

        # A real double zero of ranks one and two at each endpoint, sitting at the
        # critical point that produced it.
        for key, pe in (("-", lo), ("+", hi)):
            rr = sym.roots(sp.Rational(str(mp.nstr(pe, 30))))
            assert abs(abs(rr[0]) - abs(rr[1])) < mp.mpf("1e-12"), (name, key)
            assert abs(mp.im(rr[0])) < mp.mpf("1e-12"), (name, key)
            tau = mp.mpf(str(sp.N(crit[key], 40)))
            assert abs(rr[0] - tau) < mp.mpf("1e-12"), (name, key, rr[0], tau)

        # Just outside the endpoints the two smallest moduli separate, so the band
        # is exactly the closed interval and not a larger closed set.
        for pe, sign in ((lo, -1), (hi, +1)):
            pv = sp.Rational(str(mp.nstr(pe, 20))) + sign * sp.Rational(1, 1000)
            if 0 < pv < 1:
                rr = sym.roots(pv)
                assert abs(mp.im(rr[0])) < mp.mpf("1e-20"), (name, pv)
                assert abs(rr[0]) < abs(rr[1]) - mp.mpf("1e-9"), (name, pv)

        # eq:mobius-edge-expansion's leading behavior, as a consistency check on a
        # rational member: p_pm = p_0 pm 2r + O(E).
        r = mp.sqrt(to_mp(sym.r2).real)
        p0 = to_mp(sym.p0).real
        Ev = to_mp(sym.E).real
        assert abs(hi - (p0 + 2 * r)) < 6 * Ev, (name, hi, p0 + 2 * r, Ev)
        assert abs(lo - (p0 - 2 * r)) < 6 * Ev, (name, lo, p0 - 2 * r, Ev)


# ---------------- A': the degree drop of witness 1
def part_A_drop():
    """The a = b = 3 witness has A_3 = -C_3, so the leading coefficient of H_p
    vanishes at p = 1/2, inside the band.  One zero escapes to infinity there and
    the modulus-minimal pair is untouched, which is the only input the argument
    needs from prop:app-L1-rational."""
    sym = Symbol(**WITNESS_1)
    lead = sp.Poly(sp.expand(sym.H), t).all_coeffs()[0]
    drop = sp.solve(sp.Eq(lead, 0), p)
    assert drop == [sp.Rational(1, 2)], drop
    assert len(sym.h_coeffs(sp.Rational(1, 2))) == 3  # degree falls from 3 to 2
    # The pair survives the drop: nonreal conjugates of bounded modulus.
    rr = sym.roots(sp.Rational(1, 2))
    assert len(rr) == 2
    assert abs(mp.im(rr[0])) > mp.mpf("1e-6")
    assert abs(rr[0] - mp.conj(rr[1])) < mp.mpf("1e-25")
    # Approaching the drop parameter, the escaping zero is the one of largest
    # modulus and the two smallest stay in a fixed compact subset of the plane.
    prev = None
    for d in ("1e-2", "1e-3", "1e-4"):
        pv = sp.Rational(1, 2) + sp.Rational(d)
        rr = sym.roots(pv)
        assert len(rr) == 3
        assert abs(rr[0]) < 10 and abs(rr[1]) < 10
        if prev is not None:
            assert abs(rr[2]) > prev
        prev = abs(rr[2])


# ---------------- B
def part_B():
    """The inputs: a simple conjugate pair alone on the minimal circle, and the
    ends of (0,1) not equimodular."""
    for name, spec in (("a=b=3", WITNESS_1), ("a=3,b=2", WITNESS_2)):
        sym = Symbol(**spec)
        lo, hi, _ = sym.band()
        for frac in ("0.15", "0.3", "0.5", "0.7", "0.85"):
            pv = lo + mp.mpf(frac) * (hi - lo)
            rr = sym.roots(sp.Rational(str(mp.nstr(pv, 20))))
            # exactly two zeros on the minimal circle, conjugate and simple
            assert abs(abs(rr[0]) - abs(rr[1])) < mp.mpf("1e-20"), (name, frac)
            assert abs(rr[0] - mp.conj(rr[1])) < mp.mpf("1e-20"), (name, frac)
            assert abs(rr[0] - rr[1]) > mp.mpf("1e-6"), (name, frac)
            if len(rr) > 2:
                assert abs(rr[2]) > abs(rr[0]) * (1 + mp.mpf("1e-6")), (name, frac)

        # The ends of (0,1): the zeros of H_p tend to those of C and of A, and on
        # both witnesses the first two are real of distinct modulus.
        for pv in ("1e-3", "1e-4", "0.999", "0.9999"):
            rr = sym.roots(sp.Rational(pv))
            assert all(abs(mp.im(x)) < mp.mpf("1e-20") for x in rr), (name, pv)
            assert abs(rr[0]) < abs(rr[1]) - mp.mpf("1e-9"), (name, pv)

        # The separation the small-E regime buys: alpha_1 > E >= alpha_2 and
        # beta_1 > E >= beta_2, hence x_1 < x_2 and y_1 < y_2.
        if sym.E < sym.delta:
            assert sym.alphas[0] > sym.E >= sym.alphas[1]
            assert sym.betas[0] > sym.E >= sym.betas[1]


# ---------------- C
def part_C():
    """Activity: the two branches exchange dominance across the band."""
    for name, spec in (("a=b=3", WITNESS_1), ("a=3,b=2", WITNESS_2)):
        sym = Symbol(**spec)
        lo, hi, _ = sym.band()
        p_mid = (lo + hi) / 2
        base = sym.roots_complex(mp.mpc(p_mid, 0))
        u = base[0] if mp.im(base[0]) > 0 else base[1]
        v = mp.conj(u)
        for eta in ("1e-3", "1e-4", "1e-5"):
            e = mp.mpf(eta)
            above = sym.roots_complex(mp.mpc(p_mid, e))
            below = sym.roots_complex(mp.mpc(p_mid, -e))
            ua = min(above, key=lambda w: abs(w - u))
            va = min(above, key=lambda w: abs(w - v))
            ub = min(below, key=lambda w: abs(w - u))
            vb = min(below, key=lambda w: abs(w - v))
            d_above = mp.log(abs(ua)) - mp.log(abs(va))
            d_below = mp.log(abs(ub)) - mp.log(abs(vb))
            assert abs(d_above) > mp.mpf("1e-12"), (name, eta, d_above)
            assert abs(d_below) > mp.mpf("1e-12"), (name, eta, d_below)
            assert d_above * d_below < 0, (name, eta, d_above, d_below)


# ---------------- D
def part_D():
    """The flat "E > 0": two rational members of the slice with E >= delta on
    which the existence half of eq:mobius-edge-expansion fails."""
    delta = sp.Rational(3, 10)

    # D(z) = (1 + 3z/10)^2 / (1 - 2z/5): a double dominant pole, no numerator
    # parameter beyond the first, and only ONE critical point of f.
    sym = Symbol(alphas=[sp.Rational(2, 5)],
                 betas=[sp.Rational(3, 10), sp.Rational(3, 10)],
                 delta=delta)
    assert sym.E == sp.Rational(3, 10) >= delta
    crit, all_crit = sym.rank_one_critical()
    assert all_crit == [sp.Rational(25, 3)], all_crit
    assert sorted(set(sp.Poly(sym.C, t).all_roots())) == [sp.Rational(-10, 3)]
    assert "-" not in crit, crit  # no radial-rank-one critical point below 0
    assert "+" in crit and crit["+"] == sp.Rational(25, 3)
    pp = sp.simplify(1 / (1 - sym.f.subs(t, crit["+"])))
    assert pp == sp.Rational(21, 25), pp
    # The switching set reaches the endpoint 0: the modulus-minimal zero of H_p is
    # nonreal for every p in (0, 21/25).
    for pv in ("1e-6", "1e-4", "1e-2", "0.2", "0.5", "0.8", "0.83"):
        rr = sym.roots(sp.Rational(pv))
        assert abs(mp.im(rr[0])) > mp.mpf("1e-20"), pv
    for pv in ("0.85", "0.9", "0.99"):
        rr = sym.roots(sp.Rational(pv))
        assert all(abs(mp.im(x)) < mp.mpf("1e-20") for x in rr), pv
    # So Sigma_1 cap (0,1) = (0, 21/25], not a closed interval [p_-,p_+], and p_-
    # does not exist.
    disc = sp.factor(sp.discriminant(sp.Poly(sp.expand(sym.H), t)))
    assert sorted(sp.solve(sp.Eq(disc, 0), p)) == [0, sp.Rational(21, 25)]

    # The mirror witness: a double dominant zero.  Here the positive critical point
    # has f(tau) = 0, so lem:pick-rigidity's own restriction excludes it, and p_+
    # comes out at the endpoint 1.
    sym2 = Symbol(alphas=[sp.Rational(3, 10), sp.Rational(3, 10)],
                  betas=[sp.Rational(2, 5)],
                  delta=delta)
    assert sym2.E == sp.Rational(3, 10) >= delta
    crit2, all_crit2 = sym2.rank_one_critical()
    assert all_crit2 == [sp.Rational(-25, 3), sp.Rational(10, 3)], all_crit2
    assert sym2.f.subs(t, sp.Rational(10, 3)) == 0  # excluded by 0 < |f| < infinity
    assert "+" not in crit2, crit2
    assert "-" in crit2 and crit2["-"] == sp.Rational(-25, 3)
    pm2 = sp.simplify(1 / (1 - sym2.f.subs(t, crit2["-"])))
    assert pm2 == sp.Rational(4, 25), pm2
    disc2 = sp.factor(sp.discriminant(sp.Poly(sp.expand(sym2.H), t)))
    assert sorted(sp.solve(sp.Eq(disc2, 0), p)) == [sp.Rational(4, 25), 1], disc2
    for pv in ("0.2", "0.5", "0.9", "0.999"):
        rr = sym2.roots(sp.Rational(pv))
        assert abs(mp.im(rr[0])) > mp.mpf("1e-20"), pv

    # Both need E >= delta: a double dominant parameter forces alpha_2 = alpha_1 or
    # beta_2 = beta_1, and on the slice the residual parameters are at most E.
    assert sym.betas[1] == sym.betas[0] and sym.betas[1] <= sym.E
    assert sym2.alphas[1] == sym2.alphas[0] and sym2.alphas[1] <= sym.E
    assert sym.E >= sym.delta and sym2.E >= sym2.delta


if __name__ == "__main__":
    part_A()
    part_A_drop()
    part_B()
    part_C()
    part_D()
    print("check_thm91_slice_scope: ALL PASS")
