r"""Paper appendix A (Finite Newton-face classification) -- lem:appNF-effective-rank.

The lemma is stated with r_eff = r - deg gcd(H_l, P_l), counted with
multiplicity, and with no hypothesis on the multiplicities.  The checks below
exercise it on strata where P_l is nowhere square-free, so that the
distinct-root count and the degree count disagree.  Exact sympy, cross-checked
against mpmath quadrature at 40 digits.

  (1) Andreief in reverse: eq:appNF-Jk equals the k x k Hankel determinant
      eq:appNF-Jk-Hankel, det[varpi_{s+t-2}], varpi_s = (1/2 pi i) \oint z^s
      e^z H/P dz.  Verified against eq:appNF-residue-sum (distinct roots) and
      against direct k-fold contour quadrature (any roots).

  (2) The finite-rank moment bound: with H/P in lowest terms of denominator
      degree d = r_eff, the moment functional factors through C[z]/(P/gcd), so
      the Hankel matrix has rank at most d and J_k == 0 for k > d.  This is the
      lemma's forward implication, and no distinctness enters it.

  (3) P=(z-lambda)^2, H=z-lambda, k=2: J_2 == 0 identically.  The discriminant
      of P vanishes identically on this stratum, so a proof conditioned on
      distinct roots would say nothing here, while r_eff = 1 < k = 2 gives the
      lemma's conclusion directly.

  (4) P=(z-lambda)^2, H=1, k=2: r_eff = 2 and J_2 = -e^{2 lambda} != 0, the
      value the paper records after the lemma.  A stratum on which P is nowhere
      square-free is therefore not automatically terminal for rank k, so the
      direction (r_eff >= k => J_k != 0) carries real content off the
      square-free locus.

  (5) Every named exposed face of the paper has nonvanishing discriminant, so
      the residue-sum form eq:appNF-residue-sum is available on each of them.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 40

z, lam, u = sp.symbols("z lambda u")


# ---------------------------------------------------------------- moments


def moments(H, P, count, var=z):
    """mu_s = (1/2 pi i) \\oint z^s e^z H/P dz, s = 0 .. count-1, exactly.

    Explicit Laurent formula rather than sympy's generic residue, which is
    far too slow on exp with repeated poles.
    """
    roots = sp.roots(sp.Poly(sp.expand(P), var))
    assert sum(roots.values()) == sp.Poly(sp.expand(P), var).degree()
    out = []
    for s in range(count):
        tot = 0
        for root, mult in roots.items():
            g = sp.cancel(var**s * H * (var - root) ** mult / P) * sp.exp(var)
            if mult == 1:
                tot += g.subs(var, root)
            else:
                tot += sp.diff(g, var, mult - 1).subs(var, root) / sp.factorial(
                    mult - 1
                )
        out.append(sp.simplify(sp.expand(tot)))
    return out


def hankel_det(H, P, k, var=z):
    mu = moments(H, P, 2 * k - 1, var)
    M = sp.Matrix(k, k, lambda i, j: mu[i + j])
    return sp.simplify(sp.expand(M.det()))


def residue_sum_Jk(H, P, k, var=z):
    """eq:appNF-residue-sum; valid only for distinct roots."""
    rts = sp.Poly(P, var).all_roots()
    assert len(set(rts)) == len(rts), "residue sum needs distinct roots"
    dP = sp.diff(P, var)
    total = 0
    for I in sp.utilities.iterables.subsets(range(len(rts)), k):
        zs = [rts[i] for i in I]
        delta = sp.prod(
            [zs[b] - zs[a] for a in range(k) for b in range(a + 1, k)]
        )
        term = sp.exp(sum(zs)) * delta**2
        for zi in zs:
            term *= H.subs(var, zi) / dP.subs(var, zi)
        total += term
    return sp.simplify(sp.expand(total))


def quad_Jk(Hf, Pf, k, radius, N=256):
    """eq:appNF-Jk by direct k-fold quadrature on |z| = radius.

    Trapezoidal rule on the circle, which converges geometrically for an
    analytic integrand.  Works for any root configuration, confluent
    included, so it is an independent route to the Hankel determinant.
    """
    nodes = [radius * mp.exp(2j * mp.pi * i / N) for i in range(N)]
    vals = [Hf(zz) / Pf(zz) * mp.exp(zz) * zz for zz in nodes]
    total = mp.mpc(0)
    if k == 1:
        total = sum(vals)
    elif k == 2:
        for i, zi in enumerate(nodes):
            vi = vals[i]
            total += vi * sum(
                vals[j] * (nodes[j] - zi) ** 2 for j in range(N)
            )
    else:
        raise NotImplementedError(k)
    return total / mp.factorial(k) / mp.mpf(N) ** k


# ------------------------------------------- (1) Andreief in reverse

print("(1) Hankel form of eq:appNF-Jk")
cases = [
    ((z - 3), (z - 1) * (z - 2) * (z - 4), 2),
    ((z - 3), (z - 1) * (z - 2) * (z - 4), 3),
    (sp.Integer(1), (z - 1) * (z + 2) * (z - 5), 2),
    ((z**2 + 1), (z - 1) * (z - 3) * (z + 1) * (z + 4), 2),
]
for H, P, k in cases:
    a = hankel_det(H, P, k)
    b = residue_sum_Jk(H, P, k)
    diff = sp.simplify(a - b)
    print(f"  H={H}, P={sp.factor(P)}, k={k}: Hankel-residue = {diff}")
    assert diff == 0, (H, P, k)

# and against quadrature, so the identity does not rest on sympy alone
for H, P, k in [c for c in cases if c[2] == 2]:
    Hf = sp.lambdify(z, H, "mpmath")
    Pf = sp.lambdify(z, P, "mpmath")
    num = quad_Jk(Hf, Pf, k, mp.mpf(8))
    exact = complex(sp.N(hankel_det(H, P, k), 30))
    err = abs(complex(num) - exact) / max(1.0, abs(exact))
    print(f"  quadrature vs Hankel, k={k}: rel err {mp.nstr(err, 5)}")
    assert err < mp.mpf("1e-12"), err


# --------------------------- (2) finite-rank moment bound, confluent

print("\n(2) rank <= r_eff kills J_k for k > r_eff (no distinctness used)")
rank_cases = [
    # (H, P, r_eff = deg of reduced denominator, k, expect_zero)
    ((z - 1) ** 2, (z - 1) ** 3, 1, 2, True),
    ((z - 1), (z - 1) ** 3, 2, 2, False),
    ((z - 1), (z - 1) ** 3, 2, 3, True),
    ((z - 1) * (z - 2), (z - 1) ** 2 * (z - 2) ** 2, 2, 3, True),
    ((z - 1) * (z - 2), (z - 1) ** 2 * (z - 2) ** 2, 2, 2, False),
]
for H, P, reff, k, expect_zero in rank_cases:
    d = hankel_det(H, P, k)
    got_zero = sp.simplify(d) == 0
    print(
        f"  H={sp.factor(H)}, P={sp.factor(P)}, r_eff={reff}, k={k}: "
        f"J_k = {d}  zero={got_zero}"
    )
    assert got_zero == expect_zero, (H, P, k)
    if k > reff:
        assert got_zero, "k > r_eff must force J_k = 0"


# --------------------------------------- (3) confluent pair with J_2 == 0

print("\n(3) P=(z-l)^2, H=z-l, k=2")
P21 = (z - lam) ** 2
H21 = z - lam
J2 = hankel_det(H21, P21, 2)
print(f"  J_2 = {J2}")
assert J2 == 0
disc = sp.simplify(sp.discriminant(sp.Poly(sp.expand(P21), z)))
print(f"  disc(P) = {disc}  (identically zero: the stratum is nowhere square-free)")
assert disc == 0
# r_eff = r - deg gcd = 2 - 1 = 1 < k = 2, which is what the lemma reads off
g = sp.gcd(sp.Poly(sp.expand(H21), z), sp.Poly(sp.expand(P21), z))
reff = 2 - sp.Poly(g, z).degree()
print(f"  r_eff = {reff} < k = 2, matching J_2 = 0")
assert reff == 1
# independent route: quadrature at a concrete lambda
Hf = sp.lambdify(z, H21.subs(lam, sp.Rational(3, 2)), "mpmath")
Pf = sp.lambdify(z, P21.subs(lam, sp.Rational(3, 2)), "mpmath")
q = quad_Jk(Hf, Pf, 2, mp.mpf(6))
print(f"  quadrature J_2 at lambda=3/2: {mp.nstr(q, 8)}")
assert abs(q) < mp.mpf("1e-20"), q


# -------------------- (4) confluent strata are not automatically terminal

print("\n(4) P=(z-l)^2, H=1, k=2: confluent but J_2 != 0")
P4 = (z - lam) ** 2
J2b = hankel_det(sp.Integer(1), P4, 2)
print(f"  J_2 = {sp.simplify(J2b)}")
assert sp.simplify(J2b + sp.exp(2 * lam)) == 0, J2b
Hf = sp.lambdify(z, sp.Integer(1), "mpmath")
Pf = sp.lambdify(z, P4.subs(lam, sp.Rational(1, 3)), "mpmath")
q = quad_Jk(Hf, Pf, 2, mp.mpf(6))
tgt = -mp.exp(2 * mp.mpf(1) / 3)
print(f"  quadrature {mp.nstr(q, 10)} vs -e^(2/3) = {mp.nstr(tgt, 10)}")
assert abs(q - tgt) < mp.mpf("1e-15"), (q, tgt)
print("  => nowhere-square-free does NOT imply terminal for rank k")


# ------------------ (5) the paper's named faces are generically square-free

print("\n(5) named exposed faces are generically square-free")
kap = sp.symbols("kappa", positive=True)
s1, s2, s3 = sp.symbols("s1 s2 s3")
faces = {
    "z^2 + kappa*lambda (sinc)": z**2 + kap * lam,
    "z^3 + kappa*lambda (ML m=3)": z**3 + kap * lam,
    "z^5 + kappa*lambda (ML m=5)": z**5 + kap * lam,
    "(z-s1)(z-s2) + u (coalescence m=2)": (z - s1) * (z - s2) + u,
    "(z-s1)(z-s2)(z-s3) + u (coalescence m=3)": (z - s1)
    * (z - s2)
    * (z - s3)
    + u,
}
for name, F in faces.items():
    d = sp.simplify(sp.discriminant(sp.Poly(sp.expand(F), z)))
    print(f"  {name}: disc = {sp.factor(d)}")
    assert d != 0, name
print("  => restricting the lemma to generically square-free packets")
print("     costs subsec:Newton-ML, thm:coalescence and cor:Newton-strata")
print("     nothing: each named face has nonvanishing discriminant.")

print("\nALL CHECKS PASSED")
