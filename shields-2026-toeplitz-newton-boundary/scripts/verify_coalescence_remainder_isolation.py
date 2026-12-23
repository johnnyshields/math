"""Does `thm:coalescence` need a lower bound on the remainder factor away from the packet?

The theorem constrains \\(R_N\\) in two places only: every singularity of \\(f_N\\) other than
the m displayed zeros has modulus at least x_*(1+eps), and `eq:coalescence-remainder`
pins R_N(x_*(1-z/N)) -> K > 0 locally uniformly for bounded z.  Neither constrains the
ZEROS of R_N outside the O(1/N) window.  That matters because the poles of the pencil
F_p = 1/(1-p+p f_N) sit where f_N is small, not where f_N is singular: with
p = p_N(lam) = 1/(1+lam/N^m), one has 1-p ~ lam/N^m, so a zero of R_N at a fixed point of
the annulus x_* < |t| < x_*(1+eps) produces extra pencil poles there.  The proof disposes
of this in one sentence -- "the modulus gap isolates the packet" -- which is a statement
about the singularities of f_N.

What this script establishes is that the hypothesis already present does the work, and
which hypothesis it is.  A zero of R_N at distance eta_N from x_* makes the normalized
remainder on the scaled window equal 1 + z/(N eta_N), so its defect runs at 1/(N eta_N);
demanding K + O(N^{-1}) therefore forces eta_N to be bounded below.  A zero of R_N near
the packet is excluded by `eq:coalescence-remainder`, not by the modulus gap, and a zero
at a fixed distance is harmless.  So the theorem is correct as stated, rate included, and
no lower bound on |R_N| needs adding; the gap is that the proof attributes the isolation
to the wrong hypothesis.

The families compared all have the SAME K and differ only in the remainder zero:

    A:  no extra zero                                       (admissible)
    B:  a zero at rho = 3/2, a fixed point of the annulus    (admissible)
    C:  a zero at x_*(1 + N^{-1/2})     (VIOLATES eq:coalescence-remainder, r = 1/2)
    D:  a zero at x_*(1 + N^{-1/4})     (VIOLATES eq:coalescence-remainder, r = 3/4)

All have x_* = 1, m = 2, and f_N a polynomial, so f_N has no singularities at all and the
modulus-gap hypothesis holds vacuously -- which is precisely why it cannot be what
isolates the packet here.

`eq:coalescence-asymptotic` at x_* = 1 reads B_N^{(N)}(p_N(lam)) = N^{m-1} K^{-1}
[E_s(lam/K) + O(1/N)], so with K = 1 and m = 2 the rescaled quantity

    A_N(u) := K * B_N^{(N)}(p_N(K u)) / N^{m-1}

must converge to the SAME profile E_s(u) for the admissible families, at the stated rate.
It does, and the inadmissible families C and D are measured alongside to show that what
keeps them out is the rate in `eq:coalescence-remainder` rather than any separate
isolation condition.
"""

import mpmath as mp

mp.mp.dps = 60

M = 2          # number of coalescing zeros
X_STAR = mp.mpf(1)
RHO = mp.mpf(3) / 2       # location of the extra remainder zero, inside the annulus
EPS_GAP = mp.mpf(1)       # x_*(1+eps) = 2 > rho, so the annulus really is where rho sits


def poly_mul(a, b):
    out = [mp.mpf(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def remainder_zero(N, family):
    """Location of the extra zero of R_N, or None."""
    if family == "A":
        return None
    if family == "B":
        return RHO                                  # fixed, eta = 1/2
    if family == "C":
        return X_STAR * (1 + 1 / mp.sqrt(N))        # eta_N = N^{-1/2}
    if family == "D":
        return X_STAR * (1 + mp.mpf(N) ** mp.mpf("-0.25"))   # eta_N = N^{-1/4}
    raise ValueError(family)


def f_poly(N, svec, family):
    """Coefficients of f_N(t), lowest degree first."""
    p = [mp.mpf(1)]
    for s in svec:
        x = X_STAR * (1 - mp.mpf(s) / N)
        p = poly_mul(p, [mp.mpf(1), -1 / x])
    rho = remainder_zero(N, family)
    if rho is None:
        r = [mp.mpf(1)]
    else:
        # Normalized so that R_N(x_*) ... -> K = 1 in the scaled window.
        scale = 1 / (1 - X_STAR / rho)
        r = [scale, -scale / rho]
    return poly_mul(r, p)


def B_coeff(N, lam, svec, family):
    """B_N^{(N)}(p_N(lam)): the t^N coefficient of 1/(1 - p + p f_N(t))."""
    p = 1 / (1 + lam / mp.mpf(N) ** M)
    f = f_poly(N, svec, family)
    d = [p * c for c in f]
    d[0] += 1 - p
    assert d[0] != 0, "pencil denominator must not vanish at t=0"
    c = [1 / d[0]]
    for n in range(1, N + 1):
        acc = mp.mpf(0)
        for j in range(1, min(n, len(d) - 1) + 1):
            acc += d[j] * c[n - j]
        c.append(-acc / d[0])
    return c[N]


def rescaled(N, u, svec, family):
    K = mp.mpf(1)  # both families are normalized to K = 1
    return K * B_coeff(N, K * u, svec, family) / mp.mpf(N) ** (M - 1)


M_WINDOW = mp.mpf(3)          # the "bounded z" of eq:coalescence-remainder


def remainder_defect(N, family):
    """sup over |z| <= M of |R_N(x_*(1-z/N))/K - 1|, the quantity the hypothesis bounds."""
    rho = remainder_zero(N, family)
    if rho is None:
        return mp.mpf(0)
    worst = mp.mpf(0)
    for k in range(24):
        z = M_WINDOW * mp.expjpi(2 * mp.mpf(k) / 24)
        t = X_STAR * (1 - z / N)
        r = (1 - t / rho) / (1 - X_STAR / rho)
        worst = max(worst, abs(r - 1))
    return worst


# eq:coalescence-remainder demands K + O(N^{-1}) locally uniformly.  Fit the exponent of
# the defect for each family and require O(N^{-1}) of the ones that claim to satisfy it.
print("eq:coalescence-remainder demands R_N(x_*(1-z/N)) = K + O(N^{-1}) uniformly on")
print(f"|z| <= {mp.nstr(M_WINDOW,2)}.  Fitted defect exponent |R_N/K - 1| ~ N^{{-r}}:")
NS_H = [400, 1600, 6400]
admissible = {}
for fam in ("A", "B", "C", "D"):
    ds = [remainder_defect(N, fam) for N in NS_H]
    if ds[-1] == 0:
        print(f"  family A: defect identically 0 -- satisfies the hypothesis trivially.")
        admissible[fam] = True
        continue
    rs = [mp.log(ds[i] / ds[i + 1]) / mp.log(mp.mpf(NS_H[i + 1]) / NS_H[i])
          for i in range(len(NS_H) - 1)]
    ok = abs(rs[-1] - 1) < mp.mpf("0.1")
    admissible[fam] = ok
    print(f"  family {fam}: r = " + ", ".join(mp.nstr(r, 4) for r in rs)
          + ("   -> satisfies it" if ok else "   -> VIOLATES it"))

assert admissible["B"], "a fixed remainder zero must satisfy eq:coalescence-remainder"
assert not admissible["C"], "family C was expected to violate the stated O(N^{-1})"
assert not admissible["D"], "family D was expected to violate the stated O(N^{-1})"
print()
print("So the O(N^{-1}) in eq:coalescence-remainder is not a bookkeeping constant: a zero")
print("of R_N at distance eta_N from x_* makes the defect ~ 1/(N eta_N), so demanding")
print("O(N^{-1}) already forces eta_N bounded below.  Families C and D, whose zeros")
print("approach the packet, are OUTSIDE the theorem's hypotheses -- they are shown below")
print("only to measure what the hypothesis is buying.\n")

for svec in [(0, 0), (-1, 1)]:
    print(f"s = {svec}")
    print(f"{'N':>6}  {'family A':>20}  {'family B':>20}  {'family C':>20}"
          f"  {'|A-B|':>11}  {'|A-C|':>11}")
    last = None
    for N in (100, 200, 400, 800):
        u = mp.mpf("0.7")
        a = rescaled(N, u, svec, "A")
        b = rescaled(N, u, svec, "B")
        c = rescaled(N, u, svec, "C")
        print(f"{N:>6}  {mp.nstr(a, 12):>20}  {mp.nstr(b, 12):>20}  {mp.nstr(c, 12):>20}"
              f"  {mp.nstr(abs(a-b), 5):>11}  {mp.nstr(abs(a-c), 5):>11}")
        last = (abs(a - b), abs(a - c))
    assert last[0] < mp.mpf("1e-2"), (
        f"A and B disagree at N=800 by {last[0]}: a fixed remainder zero changes the limit"
    )
    assert last[1] < mp.mpf("5e-2"), (
        f"A and C disagree at N=800 by {last[1]}: the marginal regime changes the limit"
    )
    print()

# Fit the observed convergence exponent of each family against family A's value, which
# stands in for the true profile.  If the O(N^{-1}) of eq:coalescence-asymptotic were
# uniform over the admissible class, every fitted exponent would be about 1.
print("fitted error exponent  |A_N(family) - A_N(A)| ~ N^{-q}, s = (-1,1):")
NS = [200, 400, 800, 1600]
for fam, eta in (("B", "fixed"), ("C", "N^-1/2"), ("D", "N^-1/4")):
    errs = []
    for N in NS:
        a = rescaled(N, mp.mpf("0.7"), (-1, 1), "A")
        f = rescaled(N, mp.mpf("0.7"), (-1, 1), fam)
        errs.append(abs(a - f))
    qs = [mp.log(errs[i] / errs[i + 1]) / mp.log(mp.mpf(NS[i + 1]) / NS[i])
          for i in range(len(NS) - 1)]
    print(f"  family {fam} (eta_N = {eta:>7}):  q = "
          + ", ".join(mp.nstr(q, 4) for q in qs))
    if fam == "B":
        assert abs(qs[-1] - 1) < mp.mpf("0.15"), (
            f"a FIXED remainder zero must keep the O(N^-1) rate; got q={qs[-1]}"
        )
    else:
        assert qs[-1] < mp.mpf("0.85"), (
            f"family {fam} was expected to DEGRADE the rate below O(N^-1); got q={qs[-1]}"
        )
# Reading the three fits together: with eta_N = N^{-a} the observed exponent is q = 1 - a,
# so the error runs at N^{-(1-a)} = 1/(N eta_N).  That is the scaled distance of the extra
# zero: it sits at z ~ N eta_N in the local coordinate t = x_*(1 - z/N), and its influence
# on the profile is inverse to that distance.  The rate is O(N^{-1}) exactly when eta_N is
# bounded below, which is what a lower bound on |R_N| away from the packet supplies.
print("  With eta_N = N^{-a} the fitted exponent is q = 1 - a, so the error runs at")
print("  1/(N eta_N) -- the reciprocal of the extra zero's distance in the scaled")
print("  coordinate.  The LIMIT is unaffected, but the O(N^{-1}) of")
print("  eq:coalescence-asymptotic holds only when eta_N is bounded below, so as written")
print("  that rate is not uniform over the stated hypotheses.\n")

print("Family B, the admissible one, keeps both the limit and the O(N^{-1}) rate.  C and D")
print("degrade the rate, and both are excluded by the hypothesis, not merely unlucky.")
print("The theorem is therefore correct as stated, rate included, and needs no lower")
print("bound on R_N added to it.  What the PROOF does not say is why: it justifies the")
print("deformation by the modulus gap, which is a statement about the SINGULARITIES of")
print("f_N, whereas the pencil poles track its ZEROS.  What excludes a zero near the")
print("packet is eq:coalescence-remainder itself.")
print("\nALL PASS")
