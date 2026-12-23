#!/usr/bin/env python3
r"""Paper appendix A (Finite Newton-face classification) -- app:Newton-proof.

Case (A) of lem:appNF-termination, and the coefficient-scale hypothesis it is
invoked under in prop:app-Newton-completeness.

lem:appNF-termination(A) supposes the leading parameter of eq:appNF-regular-path
lies in the locus Z cut out by the weighted-homogeneous face coefficients
c_j of eq:appNF-face-coefficient, and asserts that "restricting to a component
of Z again returns an exposed pair (eq:appNF-P), (eq:appNF-H)", with the
invariant strictly decreasing so that "at most (d+1)(r+1) such restrictions
occur".  prop:app-Newton-completeness uses that descent to conclude that "after
at most (d+1)(r+1) restrictions the selected pair is exposed on the stratum
carrying the path".

The pair returned on Z is (H_lambda|_Z, z^r).  By construction P_lambda =
z^r + sum_j c_j(lambda) z^j and every c_j vanishes on Z, so the restricted face
carries no parameter at all, the equality clause of eq:appNF-balance ("with
equality for at least one parameter-dependent monomial") does not survive the
restriction, and restricting again changes nothing -- the descent does not
iterate and the count (d+1)(r+1) is never reached.  Correspondingly the
principal-order limit along any such path is the UNDEFORMED profile
J_k(H_lambda, z^r): the face the secondary power of n selects sits strictly
below principal order at the coefficient scale.

This matters because the totally collapsed limit z^r satisfies, verbatim, the
definition given before lem:appNF-effective-rank of the packet remaining on the
coefficient scale -- "the normalized Weierstrass polynomial has a locally
uniform degree-r limit with leading coefficient one" -- while all r roots of the
limit sit at the origin and the packet has in fact left the scale
(n * |x_i| -> 0).  So the standing hypothesis of prop:app-Newton-completeness
does not exclude case (A), and its conclusion that "the limiting denominator and
numerator are precisely an exposed pair" holds only if the degenerate pair
(H, z^r) is admitted into the list.

CHECK 1 (exact, sympy).  For balanced families in the sense of
eq:appNF-balance, the normalized Weierstrass polynomial along an arbitrary
regular path eq:appNF-regular-path has the exact limit

    lim_n  n^r W(z/n, u_n)  =  z^r + sum_j c_j(lambda) z^j,

the secondary powers eps_{l,n} contributing nothing.  Hence the limit is z^r
for every path with lambda in Z, for every family, every weight vector and
every set of secondary exponents -- the degeneration in case (A) is generic,
not an artifact of one witness.

CHECK 2 (numeric, mpmath, two independent routes).  A concrete witness

    F(t,u) = 1 / ((1-t)^2 + u_1^2 - u_2^2),   tau = 1,  r = 2,  nu = 0,
    W(x,u) = x^2 + u_1^2 - u_2^2  at  x = 1 - t,   B = 1,
    mu = (1,1),   P_lambda(z) = z^2 + lambda_1^2 - lambda_2^2,   H = 1,
    Z = {lambda_1^2 = lambda_2^2},   delta_D = delta_N = +inf, delta = 1.

Off Z the rank-one limit c_n/n is the deformed profile and depends on lambda.
On Z, along the regular path u_1 = n^{-1}(lambda + n^{-1/2}), u_2 = n^{-1}lambda,
the limit is the undeformed 1 = J_1(1, z^2) for every lambda, the secondary
power appears exactly one order below at

    sqrt(n) * (c_n/n - 1) -> -lambda/3,

and the packet roots satisfy n*|x_i| -> 0 while n^2 W(z/n,u_n) -> z^2 monically,
so the coefficient-scale definition is met by a packet that has collapsed.

Coefficients are computed twice -- the partial-fraction closed form and the
three-term recurrence from Q * sum c_n t^n = 1 -- and the two routes are
compared before any conclusion is drawn.
"""

import itertools
import sys

import mpmath as mp
import sympy as sp

mp.mp.dps = 60

TOL = mp.mpf(10) ** (-30)
failures = []


def check(name, ok, detail=""):
    if ok:
        print(f"PASS  {name}")
    else:
        print(f"FAIL  {name}   {detail}")
        failures.append(name)


# ---------------------------------------------------------------------------
# CHECK 1.  The limit of the normalized Weierstrass polynomial, exactly.
# ---------------------------------------------------------------------------
#
# A family is given by r, a weight vector mu in (0,oo)^d and a support
# {(j, kappa)} with coefficients a_{j,kappa}, subject to eq:appNF-balance:
#   j + <mu,kappa> >= r for every monomial, with equality for at least one
#   parameter-dependent one.
# A regular path is u_{l,n} = n^{-mu_l} (lambda_l + eps_l n^{-theta_l}),
# theta_l > 0, which is eq:appNF-regular-path with a one-term expansion.

print("CHECK 1  exact limit of n^r W(z/n, u_n) on a balanced family")
print("         (eq:appNF-balance, eq:appNF-regular-path, eq:appNF-face-coefficient)\n")

FAMILIES = [
    # (r, mu, {(j, kappa): coefficient})
    (2, (1, 1), {(0, (2, 0)): 1, (0, (0, 2)): -1}),
    (2, (2, 2), {(0, (1, 0)): 1, (0, (0, 1)): 1, (0, (2, 0)): 5}),
    (3, (2, 3), {(1, (1, 0)): 1, (0, (0, 1)): -4, (0, (2, 0)): 7, (2, (1, 0)): 3}),
    (4, (1, 2), {(2, (2, 0)): 2, (0, (0, 2)): -1, (1, (3, 0)): 1, (0, (2, 1)): 6}),
    # a genuine Puiseux weight, so the check is not confined to integer mu
    (2, (sp.Rational(2, 3), 1), {(0, (3, 0)): 1, (0, (0, 2)): -2, (0, (2, 1)): 6}),
]

n = sp.Symbol("n", positive=True)
z = sp.Symbol("z")

for idx, (r, mu, coeffs) in enumerate(FAMILIES, start=1):
    d = len(mu)
    lam = sp.symbols(f"lam1:{d + 1}")
    eps = sp.symbols(f"eps1:{d + 1}")
    theta = [sp.Rational(1, 2), sp.Rational(3, 4)][:d]

    # eq:appNF-balance must hold, with equality at a parameter-dependent monomial
    weights = {(j, kap): sp.nsimplify(j + sum(sp.Integer(k) * m for k, m in zip(kap, mu)))
               for (j, kap) in coeffs}
    balanced = all(w >= r for w in weights.values())
    on_face = [(j, kap) for (j, kap), w in weights.items()
               if w == r and any(kap) and coeffs[(j, kap)] != 0]
    check(f"family {idx}: eq:appNF-balance holds with equality at a parameter monomial",
          balanced and len(on_face) > 0,
          f"weights={ {k: str(v) for k, v in weights.items()} }")

    # the face coefficients c_j of eq:appNF-face-coefficient
    c = {}
    for (j, kap) in on_face:
        term = coeffs[(j, kap)] * sp.prod([l ** k for l, k in zip(lam, kap)])
        c[j] = sp.expand(c.get(j, 0) + term)
    face = sp.expand(z ** r + sum(c[j] * z ** j for j in c))

    # n^r W(z/n, u_n) along the regular path
    u = [n ** (-sp.nsimplify(mu[l])) * (lam[l] + eps[l] * n ** (-theta[l])) for l in range(d)]
    W = (z / n) ** r + sum(
        coeffs[(j, kap)] * (z / n) ** j * sp.prod([u[l] ** kap[l] for l in range(d)])
        for (j, kap) in coeffs)
    normalized = sp.expand(n ** r * W)

    limit = sp.Integer(0)
    poly = sp.Poly(sp.expand(normalized), z)
    for (power,), cf in poly.terms():
        limit += sp.limit(sp.simplify(cf), n, sp.oo) * z ** power
    limit = sp.expand(limit)

    check(f"family {idx}: limit equals z^r + sum_j c_j(lambda) z^j "
          f"(secondary powers drop out)",
          sp.simplify(limit - face) == 0,
          f"limit={limit}  face={face}")

    # on Z every c_j vanishes, so the limit is the undeformed z^r
    subs_Z = sp.solve([sp.Eq(c[j], 0) for j in c], list(lam), dict=True)
    check(f"family {idx}: the locus Z of eq:appNF-face-coefficient is nonempty",
          len(subs_Z) > 0, f"c={c}")
    if subs_Z:
        onZ = sp.expand(limit.subs(subs_Z[0]))
        check(f"family {idx}: on Z the limit is the undeformed z^{r}, "
              f"carrying no parameter",
              sp.simplify(onZ - z ** r) == 0 and not (set(lam) & onZ.free_symbols),
              f"limit|_Z={onZ}")

        # the restricted face is constant in lambda: the equality clause of
        # eq:appNF-balance does not survive the restriction, so the descent of
        # lem:appNF-termination(A) has nothing left to expose and cannot iterate
        face_on_Z = sp.expand(face.subs(subs_Z[0]))
        check(f"family {idx}: P_lambda|_Z has no parameter-dependent monomial "
              f"(lem:appNF-termination(A) returns a degenerate pair)",
              sp.simplify(face_on_Z - z ** r) == 0,
              f"P|_Z={face_on_Z}")
    print()


# ---------------------------------------------------------------------------
# CHECK 2.  A concrete witness, numerically, by two independent routes.
# ---------------------------------------------------------------------------
#
#   F(t,u) = 1 / Q(t,u),  Q(t,u) = (1-t)^2 + sigma,  sigma = u_1^2 - u_2^2
#   Q(t) = (1+sigma) - 2t + t^2, so the Taylor coefficients obey
#       (1+sigma) c_0 = 1,  (1+sigma) c_1 = 2 c_0,
#       (1+sigma) c_n = 2 c_{n-1} - c_{n-2}   (n >= 2).
#   Roots of Q: t_pm = 1 +- i sqrt(sigma), giving the closed form below.

print("CHECK 2  witness  F(t,u) = 1/((1-t)^2 + u_1^2 - u_2^2),  r = 2, nu = 0, mu = (1,1)")
print("         P_lambda = z^2 + lambda_1^2 - lambda_2^2,  H = 1,  "
      "Z = {lambda_1^2 = lambda_2^2}\n")


def c_closed(N, sigma):
    """[t^N] 1/((1-t)^2 + sigma) by partial fractions."""
    s = mp.sqrt(mp.mpc(sigma))
    tp, tm = 1 + 1j * s, 1 - 1j * s
    return (tm ** (-N - 1) - tp ** (-N - 1)) / (tp - tm)


def c_recurrence(N, sigma):
    """[t^N] 1/((1-t)^2 + sigma) from Q * sum c_n t^n = 1."""
    q = 1 + mp.mpc(sigma)
    a, b = 1 / q, 2 / q ** 2          # c_0, c_1
    if N == 0:
        return a
    if N == 1:
        return b
    for _ in range(2, N + 1):
        a, b = b, (2 * b - a) / q
    return b


def J1(cst):
    """(1/2pi i) int e^z / (z^2 + cst) dz = sin(sqrt(cst))/sqrt(cst)."""
    if cst == 0:
        return mp.mpf(1)
    s = mp.sqrt(mp.mpc(cst))
    return mp.sin(s) / s


# route agreement first -- nothing below is trusted until this passes
for N, sig in [(50, mp.mpf("0.003")), (301, mp.mpf("1e-5")), (2000, mp.mpf("-4e-7"))]:
    x1, x2 = c_closed(N, sig), c_recurrence(N, sig)
    check(f"two routes agree at n={N}, sigma={mp.nstr(sig, 3)}",
          abs(x1 - x2) <= mp.mpf(10) ** (-25) * abs(x1),
          f"closed={mp.nstr(x1, 20)} rec={mp.nstr(x2, 20)}")
print()

# --- off Z: the deformed face is seen, and the limit depends on lambda -------
print("  off Z: u_l = lambda_l / n, sigma_n = (lambda_1^2 - lambda_2^2) n^{-2}")
for l1, l2 in [(mp.mpf(2), mp.mpf(1)), (mp.mpf(3), mp.mpf("0.5")), (mp.mpf(1), mp.mpf(3))]:
    cst = l1 ** 2 - l2 ** 2
    target = J1(cst)
    N = 4 * 10 ** 6
    sig = cst / mp.mpf(N) ** 2
    val = c_closed(N, sig) / N
    check(f"  c_n/n -> J_1 = sin(sqrt(c))/sqrt(c) at (l1,l2)=({l1},{l2}), c={cst}",
          abs(val - target) < mp.mpf("1e-5"),
          f"c_n/n={mp.nstr(val, 12)} J_1={mp.nstr(target, 12)}")
# the profile really does separate parameters off Z
vals = [J1(l1 ** 2 - l2 ** 2) for (l1, l2) in
        [(mp.mpf(2), mp.mpf(1)), (mp.mpf(3), mp.mpf("0.5")), (mp.mpf(1), mp.mpf(3))]]
check("  the off-Z limits are pairwise distinct (the face is genuinely deformed)",
      all(abs(vals[i] - vals[j]) > mp.mpf("1e-3")
          for i, j in itertools.combinations(range(3), 2)),
      f"{[mp.nstr(v, 8) for v in vals]}")
print()

# --- on Z: the limit is the undeformed profile, for every lambda ------------
print("  on Z: u_1 = n^{-1}(lambda + n^{-1/2}), u_2 = n^{-1} lambda, "
      "leading parameter (lambda,lambda) in Z")


def sigma_onZ(N, lam):
    u1 = (lam + mp.mpf(N) ** mp.mpf("-0.5")) / N
    u2 = lam / N
    return u1 ** 2 - u2 ** 2


for lam in [mp.mpf(1), mp.mpf(7), mp.mpf(40)]:
    N = 4 * 10 ** 6
    sig = sigma_onZ(N, lam)
    val = c_closed(N, sig) / N
    check(f"  c_n/n -> 1 = J_1(1, z^2) at lambda={lam} "
          f"(undeformed; NOT the face the path selects)",
          abs(val - 1) < mp.mpf("1e-2"),
          f"c_n/n={mp.nstr(val, 12)}")

    # the packet has collapsed: all r roots of the limit sit at the origin.
    # n*|x_i| ~ sqrt(2 lambda) n^{-1/4}, so test the rate, not one threshold.
    ladder = [10 ** 6, 10 ** 10, 10 ** 14]
    scaled = [M * abs(mp.sqrt(mp.mpc(sigma_onZ(M, lam)))) for M in ladder]
    slope = (mp.log(scaled[-1]) - mp.log(scaled[0])) / (mp.log(ladder[-1]) - mp.log(ladder[0]))
    check(f"  n*|x_i| -> 0 at lambda={lam} at rate n^(-1/4): the packet has left "
          f"the coefficient scale though the definition before "
          f"lem:appNF-effective-rank is met",
          scaled[0] > scaled[1] > scaled[2] and abs(slope + mp.mpf("0.25")) < mp.mpf("0.01"),
          f"n|x|={[mp.nstr(s, 6) for s in scaled]} slope={mp.nstr(slope, 6)}")

    # n^2 W(z/n, u_n) -> z^2 monically: the coefficient-scale definition holds
    check(f"  n^2 W(z/n,u_n) - z^2 = n^2 sigma_n -> 0 at lambda={lam} "
          f"(monic degree-r limit, so the definition is satisfied)",
          abs(mp.mpf(N) ** 2 * sig) < mp.mpf("0.05"),
          f"n^2 sigma_n={mp.nstr(mp.mpf(N) ** 2 * sig, 8)}")
print()

# --- the secondary power sits exactly one order below principal order -------
print("  the face the secondary power selects is one order below principal:")
print("  sqrt(n) (c_n/n - 1) -> -lambda/3")
for lam in [mp.mpf(1), mp.mpf(7), mp.mpf(40)]:
    seq = []
    for N in [10 ** 6, 10 ** 7, 10 ** 8]:
        sig = sigma_onZ(N, lam)
        seq.append(mp.sqrt(mp.mpf(N)) * (c_closed(N, sig) / N - 1))
    target = -lam / 3
    check(f"  sqrt(n)(c_n/n - 1) -> -lambda/3 = {mp.nstr(target, 8)} at lambda={lam}",
          abs(seq[-1] - target) < mp.mpf("0.02") * max(1, abs(target)),
          f"seq={[mp.nstr(s, 10) for s in seq]}")
    # and it is monotone toward the target, not an accident of one n
    errs = [abs(s - target) for s in seq]
    check(f"  the approach is monotone at lambda={lam}",
          errs[0] > errs[1] > errs[2], f"errs={[mp.nstr(e, 6) for e in errs]}")
print()

if failures:
    print(f"\n{len(failures)} FAILURE(S): {failures}")
    sys.exit(1)
print("ALL CHECKS PASS")
