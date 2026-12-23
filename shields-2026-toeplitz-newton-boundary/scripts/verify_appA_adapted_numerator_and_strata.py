"""The numerator side of the adapted pair, the flat case, and the adapted strata.

`verify_appA_adapted_exposed_pair.py` checks the DENOMINATOR half of the repaired converse
of `prop:app-Newton-completeness`: the adapted face read off the path's own coefficient
valuations reproduces the packet limit.  Three pieces of that repair are checked here.

(1) THE NUMERATOR.  Write \\(B(x,\\mathbf u)=\\sum_j b_j(\\mathbf u)x^j\\) and let sigma_j be the
    valuation of b_j along the path.  Put nu# = min_j (j + sigma_j) -- no positivity is
    assumed, the minimum simply exists when some b_j has finite valuation -- and

        H#(z) = sum over the j attaining that minimum of beta_j z^j.

    The claim to check is n^{nu#} B(z/n, u_n) -> H#(z) coefficientwise.  Unlike the
    denominator there is no balance condition forcing an inequality: nu# is whatever the
    minimum is, and every j attaining it survives.

(2) THE PATH-FLAT CASE.  When every b_j vanishes along the path, no finite nu# exists,
    H# = 0, and the profile J_k(H#, P#) is identically zero, so the principal rank-k
    profile vanishes.  Checked directly rather than assumed.

(3) THE ADAPTED STRATA, AND A LIMIT OF THE REPAIR.  The refined coordinates are the
    Weierstrass coefficients themselves, which are analytic in u, so "analytic" is free.
    What is NOT free is the weighted homogeneity that `lem:appNF-effective-rank` and the
    vanishing criterion quantify over: those are stated generically on a stratum invariant
    under `eq:appNF-weighted-scaling`, and in the adapted setting the stratum is the IMAGE
    of the coefficient map, which is generally a proper subvariety.  Its defining relations
    are invariant only if they are weighted-homogeneous for the weights rho_j the path
    induces.  That holds in the counterexample families and FAILS in general; a witness is
    given.  The consequence is recorded rather than papered over: the vanishing criterion
    transfers to the adapted setting only on those strata whose relations are
    weighted-homogeneous, which is a real restriction on the repair as the round stated it.

The full determinant asymptotic is not re-derived here; the existing scripts cover the
forward, already-selected-face direction.  What is checked is the data the repaired
converse names.
"""

import sympy as sp

z, n = sp.symbols("z n", positive=True)
u1, u2, lam = sp.symbols("u1 u2 lam", positive=True)
PARAMS = (u1, u2)
R = 3


def valuation(expr):
    """rho, gamma with expr ~ gamma n^{-rho}; (oo, 0) when identically zero."""
    e = sp.simplify(expr)
    if e == 0:
        return sp.oo, sp.Integer(0)
    eps = sp.Symbol("eps", positive=True)
    f = sp.simplify(e.subs(n, 1 / eps))
    lead = sp.limit(f, eps, 0)
    if lead not in (sp.oo, -sp.oo, sp.nan) and lead != 0:
        return sp.Integer(0), sp.simplify(lead)
    for num, den in [(a, b) for b in (1, 2) for a in range(-8, 8 * b + 1) if a != 0]:
        rho = sp.Rational(num, den)
        g = sp.limit(sp.simplify(f / eps**rho), eps, 0)
        if g not in (sp.oo, -sp.oo, sp.nan) and g != 0:
            return rho, sp.simplify(g)
    raise RuntimeError(f"no valuation for {e}")


def adapted_numerator(bs, path):
    """(nu#, H#) from the numerator coefficients' valuations along the path."""
    data = []
    for j, bj in bs.items():
        rho, gamma = valuation(bj.subs(path) if hasattr(bj, "subs") else bj)
        data.append((j, rho, gamma))
    finite = [(j, r_, g) for j, r_, g in data if r_ != sp.oo]
    if not finite:
        return sp.oo, sp.Integer(0), data          # path-flat
    nu = min(j + r_ for j, r_, _ in finite)
    H = sum(g * z**j for j, r_, g in finite if j + r_ == nu)
    return nu, sp.expand(H), data


def numerator_limit(bs, path, nu):
    """Coefficientwise limit of n^{nu} B(z/n, u_n)."""
    expr = sum((bj.subs(path) if hasattr(bj, "subs") else bj) * (z / n) ** j
               for j, bj in bs.items())
    scaled = sp.expand(sp.simplify(n**nu * expr))
    if scaled == 0:
        return sp.Integer(0)          # a flat numerator: zero at every normalization
    poly = sp.Poly(scaled, z)
    out = 0
    for k, c in zip(range(poly.degree(), -1, -1), poly.all_coeffs()):
        lim = sp.limit(sp.simplify(c), n, sp.oo)
        assert lim not in (sp.oo, -sp.oo), f"n^nu B blows up at z^{k}: nu# too small"
        out += lim * z**k
    return sp.expand(out)


# ------------------------------------------------------------------ (1) numerator
print("(1) adapted numerator H# against the actual numerator limit")
NUM_CASES = [
    ("two coefficients tie", {1: u2, 0: u1 - u2},
     {u1: lam / n, u2: lam / n - lam / n**2}),
    ("one coefficient wins", {1: u1, 0: u1**3},
     {u1: lam / n, u2: lam / n}),
    ("constant numerator", {0: sp.Integer(1)},
     {u1: lam / n, u2: lam / n - lam / n**2}),
]
for name, bs, path in NUM_CASES:
    nu, H, data = adapted_numerator(bs, path)
    assert nu != sp.oo, f"{name}: expected a finite nu#"
    lim = numerator_limit(bs, path, nu)
    assert sp.simplify(H - lim) == 0, f"{name}: H# = {H} but the limit is {lim}"
    tie = sum(1 for j, r_, _ in data if r_ != sp.oo and j + r_ == nu)
    print(f"   {name:>22}: nu# = {nu}, H# = {H}   ({tie} coefficient(s) on the face)")

# ------------------------------------------------------------------ (2) path-flat
print("\n(2) the path-flat numerator")
flat_bs = {1: u1 - u2, 0: (u1 - u2) ** 2}
flat_path = {u1: lam / n, u2: lam / n}          # u1 - u2 vanishes identically
nu, H, _ = adapted_numerator(flat_bs, flat_path)
assert nu == sp.oo and H == 0, f"expected a flat numerator, got nu#={nu}, H#={H}"
for nu_try in (0, 1, 2, 5, 20):
    lim = numerator_limit(flat_bs, flat_path, nu_try)
    assert lim == 0, f"a flat numerator must vanish at every normalization; n^{nu_try} gave {lim}"
print("   every b_j vanishes along the path: no finite nu#, H# = 0, and n^nu B -> 0")
print("   at every nu tried, so no normalization produces a nonzero numerator limit.")


def hankel_Jk(H, P, k):
    """J_k via its Hankel form: det[varpi_{s+t-2}], varpi_s = residue sum of z^s e^z H/P."""
    if sp.expand(H) == 0:
        return sp.Integer(0)
    roots = sp.roots(sp.Poly(sp.expand(P), z))
    assert sum(roots.values()) == sp.Poly(sp.expand(P), z).degree(), "P must split"
    mu = []
    for s in range(2 * k - 1):
        tot = 0
        for root, mult in roots.items():
            g = sp.cancel(z**s * H * (z - root) ** mult / P) * sp.exp(z)
            tot += (g.subs(z, root) if mult == 1
                    else sp.diff(g, z, mult - 1).subs(z, root) / sp.factorial(mult - 1))
        mu.append(sp.simplify(sp.expand(tot)))
    return sp.simplify(sp.Matrix(k, k, lambda i, j: mu[i + j]).det())


print("\n(2b) the vanishing criterion on the adapted pair")
P_ad = z**3 + lam * z**2 + lam * z + lam**2       # the transverse-jet adapted face
for k in (1, 2):
    val = hankel_Jk(sp.Integer(0), P_ad, k)
    assert val == 0, f"J_{k}(0, P#) must vanish, got {val}"
print("   J_k(0, P#) = 0 for k = 1, 2: a flat numerator kills the principal profile.")

Hn = lam * z + lam
r_eff = 3 - sp.degree(sp.gcd(sp.Poly(Hn, z), sp.Poly(P_ad, z)), z)
J1 = hankel_Jk(Hn, P_ad, 1)
print(f"   with H# = {Hn}: r_eff = {r_eff}, and J_1 is "
      f"{'nonzero' if sp.simplify(J1) != 0 else 'zero'}, as r_eff >= 1 requires.")
assert r_eff >= 1 and sp.simplify(J1) != 0

# -------------------------------------------- (3) adapted strata and their invariance
print("\n(3) are the adapted strata invariant under the weighted scaling?")


def relation_homogeneous(cs, path, params):
    """Is every relation among the coefficient functions weighted-homogeneous for rho_j?

    Eliminates the parameters from the coefficient map to get the image's ideal, then tests
    each generator for weighted homogeneity in the weights rho_j the path induces.
    """
    syms = sp.symbols(f"c0:{len(cs)}")
    rhos = {}
    for j, cj in cs.items():
        rho, _ = valuation(cj.subs(path) if hasattr(cj, "subs") else cj)
        rhos[j] = rho
    # Lex elimination drops the LEADING variables, so the parameters must be listed first
    # for the generators free of them to be the image's ideal.
    gb = sp.groebner([syms[j] - cs[j] for j in cs], *params, *syms, order="lex")
    rels = [g for g in gb.exprs if not (set(g.free_symbols) & set(params))]
    verdicts = []
    for g in rels:
        P = sp.Poly(sp.expand(g), *syms)
        ws = {sum(rhos[j] * e for j, e in enumerate(m)) for m in P.monoms()}
        verdicts.append((g, len(ws) == 1, sorted(ws, key=str)))
    return rhos, verdicts


CASES3 = [
    ("transverse jet", {2: u1, 1: u1 - u2, 0: u1 * (u1 - u2)},
     {u1: lam / n, u2: lam / n - lam / n**2}),
    # c_0 = c_1 + c_1^2 relates two coefficients of DIFFERENT total weight, so the image
    # cannot be invariant under the weighted scaling whatever the path.
    ("non-homogeneous image", {2: u1, 1: u2, 0: u2 + u2**2},
     {u1: lam / n, u2: lam / n**3}),
]
any_fail = False
for name, cs, path in CASES3:
    rhos, verdicts = relation_homogeneous(cs, path, PARAMS)
    if not verdicts:
        print(f"   {name:>22}: coefficient map dominant, no relation to check")
        continue
    for g, ok, ws in verdicts:
        any_fail |= not ok
        print(f"   {name:>22}: rho = {[rhos[j] for j in sorted(rhos)]}, relation {g} "
              f"-> {'weighted-homogeneous' if ok else f'NOT homogeneous, weights {ws}'}")

assert any_fail, (
    "a non-weighted-homogeneous adapted stratum was expected; without one the caveat "
    "below would be vacuous and should be deleted"
)
print("\n   So the adapted coefficient stratum need NOT be invariant under")
print("   eq:appNF-weighted-scaling.  The adapted pair still reproduces the limit -- that")
print("   is checked in verify_appA_adapted_exposed_pair.py and does not use invariance --")
print("   but lem:appNF-effective-rank and the vanishing criterion are stated generically")
print("   on an INVARIANT stratum, so their transfer to the adapted setting holds only")
print("   where the relations are weighted-homogeneous.  That restriction is not stated")
print("   in the repair as the round delivered it.")

print("\nALL PASS")
