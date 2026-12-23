r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- thm:principal-pair,
and paper section 8 -- def:Uk, eq:Uk.

Two demands, checked against the objects the paper defines.

Selected-product single-valuedness.  The paragraph after def:Uk
justifies well-definedness of U_{f,k} by permutation-invariance of the selected
product inside the packet.  Q1 asks whether the COMPLEX product is single-valued
on Sigma_k: at a band parameter the two competing k-subsets are
I u {t_+} and I u {t_-} with t_- = conj(t_+), so their products are DISTINCT
conjugate numbers of EQUAL modulus.  Hence the complex product is two-valued on
Sigma_k while the modulus -- the only thing entering eq:Uk -- is not.
Also checked: p |-> prod_{nu<=k} |t_nu(p)| is continuous across the band.

The one-band topological step.  The last paragraph of the proof of
thm:principal-pair concludes from
    E = Sigma_k n (0,1) closed in (0,1),  rel. boundary of E c {p_-, p_+},
    E contains neither end
that E = [p_-, p_+].
Q2 exhibits E = {p_-, p_+} satisfying every stated hypothesis with E != [p_-,p_+],
so the inference is a non-sequitur as written.
Q3 verifies the repair available from lemmas the paper already has:
    (a) p_{k,±} in Sigma_k n (0,1)                    [lem:radial-rank]
    (b) exactly k-1 roots of H_{p_{k,±}} lie strictly inside |tau_{k,±}|,
        so BOTH double points sit at modulus rank k                  [lem:radial-rank]
    (c) f''(tau_{k,+}) > 0 and f''(tau_{k,-}) < 0, so the band side of
        p_{k,+} is p < p_{k,+} and the band side of p_{k,-} is p > p_{k,-}
        [the splitting sentence in the proof of lem:radial-rank]
    (d) consequently neither p_{k,±} is an isolated point of E, so no component
        of E is degenerate, so E has exactly one component and p_- < p_+
    (e) f(tau_{k,+}) != f(tau_{k,-}), equivalently p_{k,-} != p_{k,+}: were they
        equal, (b) would put both double points at modulus rank k, forcing
        |tau_{k,+}| = |tau_{k,-}| at one level value, which lem:circular-rigidity
        forbids for tau_{k,+} > 0 > tau_{k,-}.
Q4 scans p across (0,1) on a fine grid and asserts that the equimodular set is
exactly [p_-, p_+] -- one interval, no gap, no outlying component.

Symbols are two-sided with simple factors and finitely many of each, which is
what the mechanism of the repair uses; the bi-infinite hypothesis of the stratum
enters the paper only through the existence of x_{k+1} and y_{k+1}.

mpmath at 50 digits.  Every displayed quantity is asserted.
"""

import mpmath as mp

mp.mp.dps = 50

FAIL = []


def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# ------------------------------------------------------------------ the symbol


class Symbol:
    """f = A/C, A = prod_i (1 - alpha_i t), C = prod_j (1 + beta_j t)."""

    def __init__(self, xs, ys):
        # xs: numerator zeros 0 < x_1 < x_2 < ...;  alpha_i = 1/x_i
        # ys: pole moduli 0 < y_1 < y_2 < ...;      beta_j  = 1/y_j
        self.xs = [mp.mpf(v) for v in xs]
        self.ys = [mp.mpf(v) for v in ys]
        self.al = [1 / v for v in self.xs]
        self.be = [1 / v for v in self.ys]

    def f(self, t):
        num = mp.mpf(1)
        for a in self.al:
            num *= 1 - a * t
        den = mp.mpf(1)
        for b in self.be:
            den *= 1 + b * t
        return num / den

    def dlogf(self, t):
        s = mp.mpf(0)
        for a in self.al:
            s -= a / (1 - a * t)
        for b in self.be:
            s -= b / (1 + b * t)
        return s

    def fpp(self, t):
        return mp.diff(self.f, t, 2)

    # H_p = (1-p) C + p A as a coefficient list, low order first
    def Hcoeffs(self, p):
        def expand(rs, sign):
            c = [mp.mpf(1)]
            for r in rs:
                nc = [mp.mpf(0)] * (len(c) + 1)
                for i, ci in enumerate(c):
                    nc[i] += ci
                    nc[i + 1] += (sign * r) * ci
                c = nc
            return c

        ca, cc = expand(self.al, -1), expand(self.be, +1)
        d = max(len(ca), len(cc))
        ca += [mp.mpf(0)] * (d - len(ca))
        cc += [mp.mpf(0)] * (d - len(cc))
        return [(1 - p) * cc[i] + p * ca[i] for i in range(d)]

    def roots(self, p):
        ch = self.Hcoeffs(p)
        while len(ch) > 1 and abs(ch[-1]) < mp.mpf(10) ** (-40):
            ch.pop()
        rs = mp.polyroots(list(reversed(ch)), maxsteps=400, extraprec=400)
        return sorted(rs, key=lambda r: abs(r))

    def crit(self, lo, hi):
        """The unique zero of (log f)' in (lo, hi), by bisection on sign."""
        a, b = mp.mpf(lo), mp.mpf(hi)
        a += (b - a) * mp.mpf("1e-12")
        b -= (b - a) * mp.mpf("1e-12")
        ga, gb = self.dlogf(a), self.dlogf(b)
        assert ga * gb < 0, (ga, gb)
        for _ in range(400):
            m = (a + b) / 2
            if self.dlogf(m) * ga > 0:
                a = m
            else:
                b = m
        return (a + b) / 2

    def tau_plus(self, k):
        return self.crit(self.xs[k - 1], self.xs[k])

    def tau_minus(self, k):
        return self.crit(-self.ys[k], -self.ys[k - 1])


def pk(sym, tau):
    return 1 / (1 - sym.f(tau))


def gap(sym, k, p):
    """|t_{k+1}| - |t_k| at parameter p."""
    r = sym.roots(p)
    return abs(r[k]) - abs(r[k - 1])


SYMBOLS = [
    ("A", [1, 2, 3, 5, 8, 13], [1.5, 2.5, 4, 7, 11, 17]),
    ("B", [0.5, 0.9, 1.7, 3.3, 6.1, 12.5], [0.7, 1.3, 2.9, 5.5, 9.9, 20.1]),
    ("C", [1, 1.1, 3, 3.1, 9, 9.1], [2, 8, 20, 50, 100, 200]),
    ("D", [2, 4, 6, 8, 10, 12], [0.3, 0.6, 1.2, 2.4, 4.8, 9.6]),
]


# =================================================== Q1  single-valuedness
print("=" * 74)
print("Q1  def:Uk -- the complex selected product on Sigma_k")
print("=" * 74)

for name, xs, ys in SYMBOLS:
    for k in (1, 3):
        sym = Symbol(xs, ys)
        tp, tm = sym.tau_plus(k), sym.tau_minus(k)
        pp, pm_ = pk(sym, tp), pk(sym, tm)
        lo, hi = min(pp, pm_), max(pp, pm_)
        p = (lo + hi) / 2
        r = sym.roots(p)
        inner, tplus, tminus = r[: k - 1], r[k - 1], r[k]
        Rin = mp.mpf(1)
        for v in inner:
            Rin *= v
        Rp, Rm = Rin * tplus, Rin * tminus
        eqmod = abs(abs(tplus) - abs(tminus)) < mp.mpf(10) ** (-30) * abs(tplus)
        distinct = abs(Rp - Rm) > mp.mpf(10) ** (-20)
        conj = abs(Rp - mp.conj(Rm)) < mp.mpf(10) ** (-30) * abs(Rp)
        modeq = abs(abs(Rp) - abs(Rm)) < mp.mpf(10) ** (-30) * abs(Rp)
        check(
            f"{name} k={k}: two competing k-subsets equimodular, products distinct+conjugate",
            eqmod and distinct and conj and modeq,
            f"p={mp.nstr(p,8)}  R_+={mp.nstr(Rp,8)}  R_-={mp.nstr(Rm,8)}",
        )
        # No jump in the product of the k smallest moduli along the band: the
        # increment is Lipschitz in the parameter, so halving the step halves it.
        def prodmod(q):
            rr = sym.roots(q)
            v = mp.mpf(1)
            for u in rr[:k]:
                v *= abs(u)
            return v

        eps = (hi - lo) * mp.mpf("1e-8")
        d1 = abs(prodmod(p + eps) - prodmod(p - eps))
        d2 = abs(prodmod(p + eps / 8) - prodmod(p - eps / 8))
        check(
            f"{name} k={k}: prod of k smallest moduli has no jump along the band",
            d2 < d1 / 4 or d1 < mp.mpf("1e-40"),
            f"increment {mp.nstr(d1,6)} -> {mp.nstr(d2,6)} on an 8x smaller step",
        )

# =================================================== Q2  the topological gap
print()
print("=" * 74)
print("Q2  thm:principal-pair -- the stated topological hypotheses do not")
print("    determine the conclusion")
print("=" * 74)

# A finite model of the hypotheses.  Work inside (0,1) with rational endpoints.
pminus, pplus = mp.mpf("0.3"), mp.mpf("0.7")
E = [pminus, pplus]  # a closed two-point subset of (0,1)


def rel_boundary_two_point():
    """A two-point set has empty interior, so its relative boundary is itself."""
    return set(E)


bd = rel_boundary_two_point()
h1 = bd <= {pminus, pplus}                       # boundary inside {p_-, p_+}
h2 = all(mp.mpf(0) < e < mp.mpf(1) for e in E)   # closed in (0,1), neither end
h3 = pminus in E and pplus in E                  # both extremal parameters present
concl = False                                    # E == [p_-, p_+]?  no: E is two points
check(
    "E = {p_-, p_+} meets every hypothesis stated in the proof",
    h1 and h2 and h3 and not concl,
    "closed, rel. boundary = {p_-,p_+}, contains neither end, yet E != [p_-,p_+]",
)
print("    => connectedness is an extra input; the quoted sentence at the end of")
print("       the proof of thm:principal-pair does not supply it.")

# ============================================================ Q3  the repair
print()
print("=" * 74)
print("Q3  the repair, from lemmas already in the paper")
print("=" * 74)

for name, xs, ys in SYMBOLS:
    for k in (1, 3):
        sym = Symbol(xs, ys)
        tp, tm = sym.tau_plus(k), sym.tau_minus(k)
        pp, pm_ = pk(sym, tp), pk(sym, tm)

        # (c) curvature signs
        check(
            f"{name} k={k}: f''(tau_+) > 0 > f''(tau_-)",
            sym.fpp(tp) > 0 and sym.fpp(tm) < 0,
            f"f''(tau_+)={mp.nstr(sym.fpp(tp),8)}  f''(tau_-)={mp.nstr(sym.fpp(tm),8)}",
        )

        # (e) distinct critical values, hence distinct endpoints, and the ordering
        check(
            f"{name} k={k}: f(tau_-) < f(tau_+) < 0, hence 0 < p_- < p_+ < 1",
            sym.f(tm) < sym.f(tp) < 0 and 0 < pm_ < pp < 1,
            f"p_-={mp.nstr(pm_,10)}  p_+={mp.nstr(pp,10)}",
        )
        check(
            f"{name} k={k}: |tau_+| != |tau_-| (circular rigidity would forbid equality"
            " at a common level)",
            abs(abs(tp) - abs(tm)) > mp.mpf("1e-20"),
            f"|tau_+|={mp.nstr(abs(tp),10)}  |tau_-|={mp.nstr(abs(tm),10)}",
        )

        # (a)+(b) both endpoints are in Sigma_k, at modulus rank k
        # A double root is resolved by polyroots only to about half the working
        # precision, so the tolerances here are 1e-12, not 1e-40.
        for label, tau, pstar in (("+", tp, pp), ("-", tm, pm_)):
            r = sym.roots(pstar)
            below = sum(1 for u in r if abs(u) < abs(tau) * (1 - mp.mpf("1e-8")))
            tie = abs(abs(r[k]) - abs(r[k - 1])) < mp.mpf("1e-12") * abs(r[k - 1])
            atdouble = min(abs(u - tau) for u in r) < mp.mpf("1e-12") * abs(tau)
            check(
                f"{name} k={k}: p_{label} in Sigma_k, double root at tau_{label},"
                " exactly k-1 roots inside",
                tie and atdouble and below == k - 1,
                f"#inside={below}  (k-1={k-1})",
            )

        # (d) one-sided neighborhoods: band side of p_+ is p < p_+, of p_- is p > p_-
        w = (pp - pm_) * mp.mpf("1e-4")
        inside_plus = abs(gap(sym, k, pp - w)) < mp.mpf("1e-25")
        outside_plus = gap(sym, k, pp + w) > mp.mpf("1e-12")
        inside_minus = abs(gap(sym, k, pm_ + w)) < mp.mpf("1e-25")
        outside_minus = gap(sym, k, pm_ - w) > mp.mpf("1e-12")
        check(
            f"{name} k={k}: p_+ has a one-sided band neighborhood on its left only",
            inside_plus and outside_plus,
            "so p_+ is not isolated in Sigma_k n (0,1)",
        )
        check(
            f"{name} k={k}: p_- has a one-sided band neighborhood on its right only",
            inside_minus and outside_minus,
            "so p_- is not isolated in Sigma_k n (0,1)",
        )

# ============================================================ Q4  the band is one interval
print()
print("=" * 74)
print("Q4  Sigma_k n (0,1) = [p_-, p_+] on a fine grid (no gap, no outlier)")
print("=" * 74)

for name, xs, ys in SYMBOLS:
    for k in (1, 3):
        sym = Symbol(xs, ys)
        tp, tm = sym.tau_plus(k), sym.tau_minus(k)
        pp, pm_ = pk(sym, tp), pk(sym, tm)
        N = 120
        bad_in, bad_out = [], []
        for i in range(1, N):
            u = mp.mpf(i) / N
            g = gap(sym, k, u)
            tied = abs(g) < mp.mpf("1e-25") * max(mp.mpf(1), abs(g))
            if pm_ < u < pp and not tied:
                bad_in.append(u)
            if (u < pm_ or u > pp) and tied:
                bad_out.append(u)
        check(
            f"{name} k={k}: every grid point of (p_-,p_+) is equimodular, none outside",
            not bad_in and not bad_out,
            f"band=[{mp.nstr(pm_,8)},{mp.nstr(pp,8)}]  violations in/out = "
            f"{len(bad_in)}/{len(bad_out)}",
        )

print()
if FAIL:
    print(f"FAILURES: {FAIL}")
    raise SystemExit(1)
print("ALL ASSERTIONS PASSED.")
