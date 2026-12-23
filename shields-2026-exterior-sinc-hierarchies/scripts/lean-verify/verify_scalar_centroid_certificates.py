"""Check the `linear_combination` certificates and `ring` identities of ScalarCentroid.lean.

Each `linear_combination e_1 * h_1 + ... + e_k * h_k` closing a goal `L = R`
succeeds exactly when

    (L - R) - sum_i e_i * (lhs(h_i) - rhs(h_i)) == 0

as a polynomial identity.  Every certificate below is checked that way, plus the
two pure `ring` identities.  Also re-derives chi's degree-2 coefficients from the
inverse relation independently, as a cross-check on the statements themselves.
"""

import sympy as sp

d1, d2, d3, c1, c2, c3, r, w, n = sp.symbols("d1 d2 d3 c1 c2 c3 r w n")

# The three hypotheses, as `lhs - rhs`.
hchi1 = d1 * c1 - 1                      # w^1 coefficient of h(chi(w)) = w
hchi2 = (d1 * c2 - d2 * c1**2) - 0       # w^2 coefficient of h(chi(w)) = w
hratio = c1 * r - c2                     # w^1 coefficient of w chi'(w)/chi(w)

failures = []


def check(name, goal_lhs, goal_rhs, certificate):
    residue = sp.expand((goal_lhs - goal_rhs) - certificate)
    ok = sp.simplify(residue) == 0
    print(f"{'PASS' if ok else 'FAIL'}  {name}   residue = {residue}")
    if not ok:
        failures.append(name)


# --- trunc_comp_expand: a pure `ring` identity ------------------------------
chi_trunc = c1 * w + c2 * w**2
check(
    "trunc_comp_expand",
    d1 * chi_trunc - d2 * chi_trunc**2,
    ((d1 * c1) * w + (d1 * c2 - d2 * c1**2) * w**2
     - (2 * d2 * c1 * c2) * w**3 - (d2 * c2**2) * w**4),
    0,
)

# --- chi_coeff_one: goal after `rw [eq_div_iff hd1]` is `c1 * d1 = 1` -------
check("chi_coeff_one", c1 * d1, 1, hchi1)

# --- chi_coeff_two: goal `c2 * d1^3 = d2` ----------------------------------
check(
    "chi_coeff_two",
    c2 * d1**3, d2,
    (d2 * (d1 * c1 + 1)) * hchi1 + d1**2 * hchi2,
)

# --- chi_ratio_expand: goal after `rw [div_eq_iff hw]` ----------------------
check(
    "chi_ratio_expand",
    d1 * (c1 * w + c2 * w**2), (1 + (d1 * c2) * w) * w,
    w * hchi1,
)

# --- chi_logDeriv_expand ---------------------------------------------------
check(
    "chi_logDeriv_expand",
    (c1 * w + c2 * w**2) * (1 + r * w),
    w * (c1 + 2 * c2 * w) + (c2 * r) * w**3,
    w**2 * hratio,
)

# --- scalarMoment1_eq: goal `d1 * c2 * d1^2 = d2` ---------------------------
check(
    "scalarMoment1_eq",
    d1 * c2 * d1**2, d2,
    (d2 * (d1 * c1 + 1)) * hchi1 + d1**2 * hchi2,
)

# --- scalarGamma1_eq inner step: goal `r * d1^2 = d2` -----------------------
check(
    "scalarGamma1_eq",
    r * d1**2, d2,
    (d2 * (d1 * c1 + 1) - d1**2 * r) * hchi1 + d1**2 * hchi2 + d1**3 * hratio,
)

# --- power_sum_one: pure `ring` after unfolding -----------------------------
m1, g1 = d2 / d1**2, -(d2 / d1**2)
check("power_sum_one", n * m1 + g1, (n - 1) * m1, 0)

# --- exists_power_sum_one: pure `ring` after the cast rewrite ---------------
check("exists_power_sum_one", (n - 1) * m1, n * m1 + g1, 0)

# --- Independent cross-check of the statements themselves -------------------
# Series reversion to order 3: solve h(chi(w)) = w with h and chi carrying
# their genuine degree-3 tails, confirming (a) c1, c2 are what the paper says
# and (b) d3, c3 do not reach the w^1, w^2 coefficients.
h = lambda t: d1 * t - d2 * t**2 + d3 * t**3
chi = c1 * w + c2 * w**2 + c3 * w**3
comp = sp.Poly(sp.expand(h(chi)), w)
coeff1, coeff2 = comp.coeff_monomial(w), comp.coeff_monomial(w**2)
print(f"\n[w^1] h(chi(w)) = {coeff1}")
print(f"[w^2] h(chi(w)) = {sp.expand(coeff2)}")
assert sp.expand(coeff1 - d1 * c1) == 0, "w^1 coefficient is not d1*c1"
assert sp.expand(coeff2 - (d1 * c2 - d2 * c1**2)) == 0, "w^2 coefficient wrong"

sol = sp.solve([coeff1 - 1, coeff2], [c1, c2], dict=True)
sol = [s for s in sol if s.get(c1) != 0]
print(f"solved: c1 = {sol[0][c1]}, c2 = {sp.simplify(sol[0][c2])}")
assert sp.simplify(sol[0][c1] - 1 / d1) == 0, "c1 != 1/d1"
assert sp.simplify(sol[0][c2] - d2 / d1**3) == 0, "c2 != d2/d1^3"

# m_1 = [w^1] log(d1 chi(w)/w) and gamma_1 = -[w^1] log(w chi'(w)/chi(w)),
# evaluated on the solved series, must be +/- d2/d1^2.
chi_s = chi.subs({c1: 1 / d1, c2: d2 / d1**3})
m1_series = sp.series(sp.log(sp.simplify(d1 * chi_s / w)), w, 0, 2).removeO()
g1_series = -sp.series(
    sp.log(sp.simplify(w * sp.diff(chi_s, w) / chi_s)), w, 0, 2
).removeO()
m1_val = sp.simplify(sp.expand(m1_series).coeff(w, 1))
g1_val = sp.simplify(sp.expand(g1_series).coeff(w, 1))
print(f"m_1 = {m1_val},  gamma_1 = {g1_val}")
assert sp.simplify(m1_val - d2 / d1**2) == 0, "m_1 != d2/d1^2"
assert sp.simplify(g1_val + d2 / d1**2) == 0, "gamma_1 != -d2/d1^2"

# The centroid itself: n*m_1 + gamma_1 = (n-1) d2/d1^2.
assert sp.simplify(n * m1_val + g1_val - (n - 1) * d2 / d1**2) == 0, "centroid"

if failures:
    raise SystemExit(f"FAILED: {failures}")
print("\nALL PASS")
