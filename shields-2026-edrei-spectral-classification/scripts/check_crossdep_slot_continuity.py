r"""Paper section 11.1 (subsec:operators-increments) -- the crossing half of the cited
band non-nesting, certified at the critical value itself.

subsec:operators-increments states that all three relations between the rank-one and
rank-three bands occur across the class, citing the growing-rank preprint for the
witnesses.  Two of the three are inclusions and are decided there by a band lemma from
the sign of one difference, with no root isolation.  The third is a crossing, and it is
the one this paper's sentence needs that the other two do not supply.  Its four band
endpoints are certified values, but the modulus-SLOT assignment that says which endpoint
belongs to rank one and which to rank three is read at a rational p inside the enclosure
of the critical value, not at the critical value itself.  This probe closes that step, so
the sentence rests on nothing uncertified.

The step is a root COUNT, and a count is locally constant rather than merely continuous,
which is what makes it closable exactly.  Write

    A(t) = prod_i (1 - alpha_i t),   C(t) = prod_j (1 + beta_j t),   f = A/C,
    H_p  = (1 - p) C + p A,

so that H_p(t) = 0 iff f(t) = (p-1)/p, and H_p(0) = 1 for every p.  A real critical point
tau of f with p_c = 1/(1 - f(tau)) makes tau a root of H_{p_c} of multiplicity at least
two, since H_p = C * ((1-p) + p f) and both factors of H_p' vanish there.  The rank of
that band endpoint is 1 + #{roots of H_{p_c} of modulus below |tau|}.

For rational radii R_in < |tau| < R_out put N_R(p) = #{roots of H_p with |t| < R},
counted with multiplicity.  By the argument principle

    N_R(p) = (1/2*pi*i) * contour_{|t|=R} H_p'(t)/H_p(t) dt,

whose integrand is jointly continuous in (t, p) wherever H_p has no root on |t| = R.  So
N_R is a continuous integer-valued function of p on any interval of p free of such roots,
hence constant there.  Two exact tests give the whole closure:

  S3  H_p has no root of modulus R for any p in the rational interval P enclosing p_c.
      If |t_0| = R and H_p is real then conj(t_0) = R^2/t_0 is also a root, so t_0 is a
      common root of H_p(t) and G_p(t) = t^6 H_p(R^2/t).  The leading coefficient of G_p
      is H_p(0) = 1, never zero, so Res_t(H_p, G_p) = 0 forces a common affine root.
      Hence a Sturm count of zero real roots of Res_t(H_p, G_p) in P -- an exact integer
      count of an exact polynomial in p over Q -- rules out any root on |t| = R
      throughout P.  No floating point and no root continuity estimate enters.

  S2  N_{R_in} = m and N_{R_out} = m + 2 at the rational p_dagger in P, by strict
      comparison of certified rational enclosures of the six |t|^2 against R_in^2 and
      R_out^2, every enclosure required to fall strictly on one side.  Both counts are
      then recomputed at each endpoint of P, which is a second angle on the constancy
      S3 proves rather than a substitute for it.

Then both counts hold at p_c.  The annulus R_in < |t| < R_out carries exactly two roots
of H_{p_c} with multiplicity, tau lies in it and has multiplicity at least two, so tau is
alone there and its multiplicity is exactly two.  Therefore no root of H_{p_c} shares the
modulus |tau|, the count below |tau| is m, and the double root occupies modulus slots
m + 1 and m + 2.  The slot assignment is proved at the critical value.

S4 then runs every real critical point of f, not only the four the cited endpoints come
from.  Six of the ten have p_c in (0,1), all six receive a certified slot, and they fall
two to rank one, two to rank three and two to rank five, none to an even rank.  So each
band here is a single interval and taking a minimum and a maximum over the edges of a
rank loses nothing -- which is what the crossing comparison needs and what a count of at
least two edges per rank does not give.

S5 is a second, independent route to the same enclosures of p_c: the critical values are
also the real roots of disc_t(H_p), a polynomial in p over Q that never mentions tau.
"""

import time

import sympy as sp

t, p = sp.symbols("t p")

TOL = sp.Rational(1, 10 ** 20)      # certified half-width of every root enclosure
PLACES = 9                          # decimals the cited endpoints are printed to
FAILURES = []

# the non-self-dual crossing witness and the four endpoints cited for it
ALPHA = [sp.Integer(4), sp.Rational(1, 4), sp.Rational(1, 6),
         sp.Rational(1, 8), sp.Rational(1, 12), sp.Rational(1, 24)]
BETA = [sp.Integer(5), sp.Rational(24, 5), sp.Rational(1, 3),
        sp.Rational(1, 8), sp.Rational(1, 12), sp.Rational(1, 32)]
PRINTED = {1: ("0.000177945", "0.956729147"),
           3: ("0.224965187", "0.999991536")}


def check(name, cond, detail=""):
    status = "ok  " if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"   {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


# --------------------------------------------------------- rational intervals

def imul(u, v):
    pr = [u[0] * v[0], u[0] * v[1], u[1] * v[0], u[1] * v[1]]
    return (min(pr), max(pr))


def idiv(u, v):
    assert v[0] > 0 or v[1] < 0, ("interval division through zero", v)
    return imul(u, (1 / v[1], 1 / v[0]))


def f_interval(lo, hi):
    """Exact enclosure of f = prod(1-alpha t)/prod(1+beta t) on [lo, hi], or None."""
    num = (sp.Integer(1), sp.Integer(1))
    for a in ALPHA:
        num = imul(num, (1 - a * hi, 1 - a * lo))       # 1 - a t decreasing in t
    den = (sp.Integer(1), sp.Integer(1))
    for b in BETA:
        iv = (1 + b * lo, 1 + b * hi)                   # 1 + b t increasing in t
        if iv[0] <= 0 <= iv[1]:
            return None
        den = imul(den, iv)
    return idiv(num, den)


def enclose_real(root, tol=TOL):
    q = sp.Rational(root.eval_rational(tol))
    return (q - tol, q + tol)


def enclose_abs2(root, tol=TOL):
    """Exact enclosure of |root|^2 for a real or complex CRootOf."""
    if root.is_real:
        lo, hi = enclose_real(root, tol)
        return (sp.Integer(0) if lo * hi <= 0 else min(lo ** 2, hi ** 2),
                max(lo ** 2, hi ** 2))
    v = root.eval_rational(tol, tol)
    x, y = sp.Rational(sp.re(v)), sp.Rational(sp.im(v))
    lox = sp.Integer(0) if (x - tol) * (x + tol) <= 0 else min(abs(x - tol), abs(x + tol))
    loy = sp.Integer(0) if (y - tol) * (y + tol) <= 0 else min(abs(y - tol), abs(y + tol))
    hix, hiy = max(abs(x - tol), abs(x + tol)), max(abs(y - tol), abs(y + tol))
    return (lox ** 2 + loy ** 2, hix ** 2 + hiy ** 2)


def simple_rational_in(lo, hi):
    """A rational in the open interval (lo, hi) with the smallest denominator found.

    Keeping the radius simple keeps the resultant of S3 small; the radius is a free
    parameter of the argument, so any value in the certified gap will do.
    """
    d = sp.Integer(1)
    for _ in range(200):
        q = (sp.floor(lo * d) + 1) / d
        if lo < q < hi:
            return sp.Rational(q)
        d *= 2
    raise AssertionError(("no simple rational in", lo, hi))


A = sp.expand(sp.prod([1 - a * t for a in ALPHA]))
C = sp.expand(sp.prod([1 + b * t for b in BETA]))
DEG = 6
H = sp.Poly(sp.expand((1 - p) * C + p * A), t)
assert H.degree() == DEG, H.degree()
Hc = [sp.expand(H.coeff_monomial(t ** j)) for j in range(DEG + 1)]
assert sp.simplify(Hc[0] - 1) == 0, Hc[0]        # H_p(0) = 1 for every p


def no_root_on_circle(R2, plo, phi):
    """True when H_p has no root of modulus sqrt(R2) for any p in [plo, phi].

    G_p(t) = t^DEG H_p(R2/t) has leading coefficient H_p(0) = 1, so a vanishing
    resultant forces a common affine root of H_p and G_p, i.e. a root t_0 of H_p with
    R2/t_0 also a root -- which is what |t_0|^2 = R2 gives for a real H_p.  A Sturm
    count of zero roots of the resultant on [plo, phi] therefore certifies the claim.
    """
    G = sp.Poly(sum(Hc[j] * R2 ** j * t ** (DEG - j) for j in range(DEG + 1)), t)
    res = sp.Poly(sp.expand(sp.resultant(H.as_expr(), G.as_expr(), t)), p)
    if res.is_zero:
        return False, "resultant vanishes identically"
    n = res.count_roots(plo, phi)
    return n == 0, f"deg {res.degree()} resultant, {n} real roots in P"


# ------------------------------------------------------------------------- S1

print("S1  the witness, its real critical points, and the enclosed critical values")
dnum = sp.Poly(sp.expand(sp.numer(sp.together(sp.diff(A / C, t)))), t)
crit = dnum.real_roots()
check(f"critical polynomial of degree {dnum.degree()} has all its roots real",
      len(crit) == dnum.degree(), f"{len(crit)} real roots")

cands = []
for c in crit:
    lo, hi = enclose_real(c)
    fi = f_interval(lo, hi)
    if fi is None:
        continue                                  # a pole of f inside the enclosure
    om = (1 - fi[1], 1 - fi[0])
    if om[0] <= 0 <= om[1]:
        continue
    pi_ = idiv((sp.Integer(1), sp.Integer(1)), om)
    if not (0 < pi_[0] and pi_[1] < 1):
        continue                                  # p_c outside (0,1): no band endpoint
    cands.append((c, (lo, hi), pi_))
check("every critical value in (0,1) is enclosed with p_c strictly inside",
      all(0 < e[0] and e[1] < 1 for _, _, e in cands),
      f"{len(cands)} of {len(crit)} critical points have p_c in (0,1)")

# ------------------------------------------------------------ S2 and S3 per edge

print()
print("S2  the two counts at a rational p in P,  S3  no root on either circle over all P")
edges, gaps, t_start = {}, [], time.time()
for idx, (c, (tlo, thi), P) in enumerate(cands):
    tag = f"edge {idx + 1}"
    pdag = (P[0] + P[1]) / 2
    Hd = sp.Poly(sp.expand((1 - pdag) * C + pdag * A), t)
    roots = Hd.all_roots()
    check(f"{tag}: H at the rational p has all {DEG} roots", len(roots) == DEG,
          f"{len(roots)} roots")
    mods = [enclose_abs2(r) for r in roots]
    tau2 = enclose_abs2(c)

    # the two roots of H_{pdag} closest in modulus to tau: the split double root
    order = sorted(range(len(mods)),
                   key=lambda i: abs((mods[i][0] + mods[i][1]) - (tau2[0] + tau2[1])))
    pair, rest = order[:2], order[2:]
    plo = min(mods[i][0] for i in pair)
    phi = max(mods[i][1] for i in pair)
    below = [i for i in rest if mods[i][1] < plo]
    above = [i for i in rest if mods[i][0] > phi]
    check(f"{tag}: every other root is strictly below or strictly above the pair",
          len(below) + len(above) == len(rest),
          f"{len(below)} below, {len(above)} above, {len(rest)} others")
    if len(below) + len(above) != len(rest):
        continue
    gap = min([plo - mods[i][1] for i in below] + [mods[i][0] - phi for i in above])
    gaps.append(gap)

    # rational radii bracketing the pair, and hence tau, inside the certified gaps
    R2in = simple_rational_in(max([mods[i][1] for i in below] + [sp.Integer(0)]), plo)
    R2out = simple_rational_in(phi, min([mods[i][0] for i in above] + [phi + 1]))
    check(f"{tag}: R_in < |tau| < R_out from the enclosure of tau",
          R2in < tau2[0] and tau2[1] < R2out,
          f"R_in^2 = {R2in}, |tau|^2 in [{sp.N(tau2[0], 12)}, {sp.N(tau2[1], 12)}], "
          f"R_out^2 = {R2out}")
    nin = sum(1 for m in mods if m[1] < R2in)
    nout = sum(1 for m in mods if m[1] < R2out)
    check(f"{tag}: no |t|^2 enclosure straddles either radius",
          all(m[1] < R2in or m[0] > R2in for m in mods)
          and all(m[1] < R2out or m[0] > R2out for m in mods))
    check(f"{tag}: the two counts at the rational p differ by exactly 2",
          nin == len(below) and nout == nin + 2, f"N_in = {nin}, N_out = {nout}")

    ok_in, det_in = no_root_on_circle(R2in, P[0], P[1])
    check(f"{tag}: no root of H_p on |t| = R_in for any p in P", ok_in, det_in)
    ok_out, det_out = no_root_on_circle(R2out, P[0], P[1])
    check(f"{tag}: no root of H_p on |t| = R_out for any p in P", ok_out, det_out)
    if not (ok_in and ok_out):
        continue

    # second angle on the constancy S3 proves: recount at both ends of P
    ends = []
    for pval in P:
        m2 = [enclose_abs2(r) for r in
              sp.Poly(sp.expand((1 - pval) * C + pval * A), t).all_roots()]
        straddles = any(not (m[1] < R2 or m[0] > R2) for m in m2 for R2 in (R2in, R2out))
        ends.append((sum(1 for m in m2 if m[1] < R2in),
                     sum(1 for m in m2 if m[1] < R2out), straddles))
    check(f"{tag}: both counts recomputed at each end of P agree with the interior p",
          all(e == (nin, nout, False) for e in ends), str(ends))

    # counts constant on P, so they hold at p_c: slots nin+1, nin+2 for the double root
    rank = nin + 1
    edges.setdefault(rank, []).append(P)
    print(f"    {tag}: rank {rank} edge, p_c in "
          f"[{sp.N(P[0], 12)}, {sp.N(P[1], 12)}], gap {sp.N(gap, 8)}")
print(f"    {len(cands)} candidate edges closed in {time.time() - t_start:.0f}s")

# ------------------------------------------------------------------------- S4

print()
print("S4  the bands the certified slots assemble, against the endpoints cited")


def contains(iv, printed, places=PLACES):
    q = sp.Rational(printed)
    half = sp.Rational(1, 2 * 10 ** places)
    return q - half <= iv[0] and iv[1] <= q + half


check("every candidate edge received a certified slot, so the enumeration is complete",
      sum(len(v) for v in edges.values()) == len(cands),
      f"{sum(len(v) for v in edges.values())} of {len(cands)}")
for k in (1, 3):
    check(f"rank {k} receives exactly two certified edges, so I_{k} is one interval",
          len(edges.get(k, [])) == 2, f"{len(edges.get(k, []))} edges")
check("no certified edge lands on an even rank, which carries no band",
      all(k % 2 == 1 for k in edges), f"ranks {sorted(edges)}")
check("every rank that receives an edge receives exactly two",
      all(len(v) == 2 for v in edges.values()),
      ", ".join(f"rank {k}: {len(v)}" for k, v in sorted(edges.items())))
if FAILURES:
    raise SystemExit("FAILURES: " + ", ".join(FAILURES))

I = {k: (min(edges[k], key=lambda e: e[0]), max(edges[k], key=lambda e: e[1]))
     for k in (1, 3)}
for k in (1, 3):
    for j, side in ((0, "lower"), (1, "upper")):
        check(f"I_{k} {side} endpoint encloses the cited {PRINTED[k][j]}",
              contains(I[k][j], PRINTED[k][j]),
              f"[{sp.N(I[k][j][0], 12)}, {sp.N(I[k][j][1], 12)}]")
check("I_1 and I_3 cross: neither contains the other, from the enclosures",
      I[1][0][1] < I[3][0][0] and I[1][1][1] < I[3][1][0],
      f"{sp.N(I[1][0][1], 10)} < {sp.N(I[3][0][0], 10)} and "
      f"{sp.N(I[1][1][1], 10)} < {sp.N(I[3][1][0], 10)}")
check("every radius sits in a wide gap: min certified |t|^2 separation, of order one",
      min(gaps) > sp.Rational(1, 10 ** 3), f"{sp.N(min(gaps), 8)}")

# ------------------------------------------------------------------------- S5

print()
print("S5  the same critical values as the real roots of disc_t(H_p), independently of tau")
disc = sp.Poly(sp.expand(sp.discriminant(H.as_expr(), t)), p)
droots = [r for r in disc.real_roots() if 0 < r < 1]
check(f"disc_t(H_p) has degree {disc.degree()} in p and real roots in (0,1)",
      len(droots) >= 4, f"{len(droots)} real roots in (0,1)")
matched = []
for k in (1, 3):
    for j in (0, 1):
        lo, hi = I[k][j]
        hits = [r for r in droots if lo <= r <= hi]
        check(f"I_{k} endpoint {j} encloses exactly one root of the discriminant",
              len(hits) == 1, f"{len(hits)} hits")
        matched += hits
check("the four band endpoints are four distinct discriminant roots",
      len(set(matched)) == 4, f"{len(set(matched))} distinct")

print()
if FAILURES:
    raise SystemExit("FAILURES: " + ", ".join(FAILURES))
print("ALL PASS")
