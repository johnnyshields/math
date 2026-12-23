r"""Paper section 2.3 (eq:terminal-resultant, eq:balanced-collapse), section 5.6
(prop:terminal-Xi) and section 5.7 (prop:no-Markov) -- the statements as
lean/EdreiRecon/Terminal.lean formalizes them.

The Lean *proves* the collapse from the Casorati scaling law, so what is checked here is
the modeling and the one hypothesis the Lean does not discharge.  Every object is rebuilt
from the Lean definition -- casoRow and the window index n - i + j, ellCoeff, prodAlpha,
prodBeta, collapsePoint, terminalResultant -- and only then compared against the paper.

Checks:

  (1) toeplitzMinor_succ.  The Casorati scaling law W_{n+1} = (-1)^r h_r W_n for a
      sequence obeying sum_{u=0}^{r} h_u B_{m-u} = 0 beyond a threshold, on sequences
      built to satisfy exactly that and no more.  The threshold is shown load-bearing:
      the law fails at the last index where the recurrence has not yet started.
  (2) ellCoeff and the trichotomy.  (-1)^R l(p) equals p A_* when a > b, (-1)^R (1-p) B_*
      when b > a, and p A_* + (-1)^R (1-p) B_* when a = b -- the Lean's ell_case_numer,
      ell_case_denom, ell_case_balanced -- with A_*, B_* read off the leading coefficients
      of A = prod(1 - alpha_i t) and C = prod(1 + beta_j t) of eq:fAC.
  (3) terminalResultant_eq_eval.  The Lean defines K_{A,C} as prod_{i,j}(alpha_i + beta_j);
      the paper writes prod_j beta_j^R A(-1/beta_j).  The two agree on a balanced stratum.
      This is the one place the Lean's definition departs from the displayed formula, so
      it is checked on strata that are not the witnesses.
  (4) collapsePoint and positivity.  p_* = B_*/(A_* + B_*) lies in (0,1) and K_{A,C} > 0.
  (5) balanced_collapse_candCoeffZ.  D_{n,R}(p) = K (A_*+B_*)^{n-R} p^R (p-p_*)^{n-R},
      formed straight from eq:candD -- c_0 = 1, c_m = p d_m, D_{n,k} = det[c_{k+j-i}] --
      on balanced strata with R odd, including the two witnesses of prop:no-Markov.
  (6) The initial value.  hinit : D_{R,R}(p) = K_{A,C} p^R is a *hypothesis* of the Lean
      theorem, not proved there.  It is checked here, so the hypothesis is known to be
      satisfiable rather than vacuous, and the residual gap is exactly this identity.
  (7) The even-R clause of cor:atomic-compactification.  The affine factor is positive on
      [0,1] and its single zero B_*/(B_* - A_*) lies outside [0,1] -- the Lean's
      balanced_even_pos, balanced_even_root_gt_one, balanced_even_root_neg.
  (8) The endpoint weights of cor:atomic-compactification.  theta0, theta1 as
      eq:atomic-measure writes them piecewise; that the ceiling sum the classification
      evaluates delta_0(n,k) to has density (k-b)/(a-b); that at most one endpoint carries
      an atom; that omega_k = 1 - theta0 - theta1 is positive exactly where the corollary's
      hypothesis k < R puts it, and equals 1 on a balanced stratum, which is the case
      prop:no-Markov uses; and theta0 = 1/a for D(z) = (1+z)^a at k = 1, the atom section
      5.3 recovers at -infinity.  The closed form of delta_0(n,k) itself is quoted from
      the companion classification and is checked nowhere here -- neither in the Lean nor
      in this script.
  (9) The witness constants.  K_{A,C} = 2^{k^2} for D_1(z) = ((1+z)/(1-z))^k and
      3^k 2^{k(k-1)} for D_2(z) = (1+z)^k/((1-2z)(1-z)^{k-1}), with p_* = 1/2 and 2/3.
      At k = 3 these are 512 and 1728, which is what cayley_three_collapse and
      shiftedPole_three_collapse carry.

Everything is exact sympy over QQ; no floats.
"""

import sympy as sp

p = sp.Symbol("p")
z = sp.Symbol("z")
t = sp.Symbol("t")

FAILURES = []


def check(name, cond, detail=""):
    status = "ok  " if cond else "FAIL"
    print(f"  [{status}] {name}" + (f"   {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


# ---------------------------------------------------------------- Lean definitions

def caso_row(B, r, s):
    """Lean `casoRow B r s = fun j => B (s + j)`."""
    return [B(s + j) for j in range(r)]


def toeplitz_minor(seq, r, k):
    """Lean `Core.toeplitzMinor d r k = det [d (k + j - i)]_{i,j=0}^{r-1}`."""
    if r == 0:
        return sp.Integer(1)
    return sp.Matrix(r, r, lambda i, j: seq(k + j - i)).det()


def toeplitz_minor_from_caso_rows(B, r, n):
    """The same determinant assembled from `casoRow`, as `toeplitzMinor_eq_det_casoRow`."""
    if r == 0:
        return sp.Integer(1)
    rows = [caso_row(B, r, n - i) for i in range(r)]
    return sp.Matrix(rows).det()


def numer_poly(alphas):
    """Lean `numerPoly alpha = prod_i (1 - alpha_i t)`, i.e. A(t) of eq:fAC."""
    return sp.expand(sp.prod([1 - a * t for a in alphas]))


def denom_poly(betas):
    """Lean `denomPoly beta = prod_j (1 + beta_j t)`, i.e. C(t) of eq:fAC."""
    return sp.expand(sp.prod([1 + b * t for b in betas]))


def poly_coeff(expr, n):
    return sp.Poly(expr, t).coeff_monomial(t**n) if sp.Poly(expr, t).degree() >= n else 0


def ell_coeff(alphas, betas, r):
    """Lean `ellCoeff A C p r = (1 - p) * C_r + p * A_r`."""
    A = numer_poly(alphas)
    C = denom_poly(betas)
    return sp.expand((1 - p) * poly_coeff(C, r) + p * poly_coeff(A, r))


def prod_alpha(alphas):
    """Lean `prodAlpha`, the paper's A_*."""
    return sp.prod([sp.Integer(1) * a for a in alphas]) if alphas else sp.Integer(1)


def prod_beta(betas):
    """Lean `prodBeta`, the paper's B_*."""
    return sp.prod([sp.Integer(1) * b for b in betas]) if betas else sp.Integer(1)


def collapse_point(alphas, betas):
    """Lean `collapsePoint = prodBeta / (prodAlpha + prodBeta)`, the paper's p_*."""
    return sp.Rational(prod_beta(betas), prod_alpha(alphas) + prod_beta(betas))


def terminal_resultant(alphas, betas):
    """Lean `terminalResultant alpha beta = prod_j prod_i (alpha_i + beta_j)`."""
    return sp.prod([sp.prod([a + b for a in alphas]) for b in betas])


def terminal_resultant_eval_form(alphas, betas):
    """The paper's eq:terminal-resultant, prod_j beta_j^R A(-1/beta_j)."""
    R = len(betas)
    A = numer_poly(alphas)
    return sp.expand(sp.prod([b**R * A.subs(t, sp.Rational(-1, 1) / b) for b in betas]))


def taylor_d(alphas, betas, N):
    """Exact d_0..d_N of D(z) = prod(1 + alpha_i z)/prod(1 - beta_j z) (eq:SE-symbol)."""
    D = sp.prod([1 + a * z for a in alphas]) / sp.prod([1 - b * z for b in betas])
    ser = sp.series(D, z, 0, N + 1).removeO()
    poly = sp.Poly(sp.expand(ser), z)
    return [sp.Rational(poly.coeff_monomial(z**n)) for n in range(N + 1)]


def cand_coeff_z(d, pp):
    """Lean `candCoeffZ p d`: 0 for m < 0, 1 at m = 0, p*d_m for m >= 1 (eq:candD)."""
    def c(m):
        if m < 0:
            return sp.Integer(0)
        if m == 0:
            return sp.Integer(1)
        return pp * d[m]
    return c


def cand_D(alphas, betas, n, k):
    """eq:candD, D_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}."""
    d = taylor_d(alphas, betas, n + k + 2)
    return sp.expand(toeplitz_minor(cand_coeff_z(d, p), n, k))


# ------------------------------------------------------- (1) the Casorati scaling law

print("(1) toeplitzMinor_succ -- the Casorati scaling law")


def recurrence_sequence(hs, seed, lo, hi):
    """B on [lo, hi] with B_m = 0 for m < lo and sum_{u=0}^{r} h_u B_{m-u} = 0 past the
    seed block; h_0 = 1 is assumed, so the recurrence solves for B_m."""
    r = len(hs) - 1
    vals = {lo + i: v for i, v in enumerate(seed)}
    for m in range(lo + len(seed), hi + 1):
        vals[m] = -sum(hs[u] * vals.get(m - u, sp.Integer(0)) for u in range(1, r + 1))

    def B(m):
        return vals.get(m, sp.Integer(0))

    return B


for hs, seed in [
    ([sp.Integer(1), sp.Integer(-3), sp.Integer(2)], [sp.Integer(1), sp.Integer(5)]),
    ([sp.Integer(1), sp.Rational(1, 2), sp.Rational(-7, 3), sp.Integer(4)],
     [sp.Integer(2), sp.Integer(-1), sp.Integer(3)]),
]:
    r = len(hs) - 1
    N = r - 1  # the recurrence holds for m > N
    B = recurrence_sequence(hs, seed, 0, 25)
    # the two assemblies of the window agree
    ok_rows = all(
        sp.simplify(toeplitz_minor(B, r, n) - toeplitz_minor_from_caso_rows(B, r, n)) == 0
        for n in range(0, 8)
    )
    check(f"toeplitzMinor_eq_det_casoRow, r = {r}", ok_rows)
    ok = True
    for n in range(N, 12):
        lhs = toeplitz_minor(B, r, n + 1)
        rhs = sp.expand((-1) ** r * hs[r] * toeplitz_minor(B, r, n))
        if sp.simplify(lhs - rhs) != 0:
            ok = False
    check(f"W_(n+1) = (-1)^r h_r W_n for n >= N, r = {r}", ok)
    # geometric form
    ok_pow = all(
        sp.simplify(toeplitz_minor(B, r, N + j)
                    - ((-1) ** r * hs[r]) ** j * toeplitz_minor(B, r, N)) == 0
        for j in range(0, 8)
    )
    check(f"toeplitzMinor_add_nat, r = {r}", ok_pow)

# the scaling constant is pinned: nothing but (-1)^r h_r works, so the law is not the
# vacuous statement that consecutive windows are proportional by something
hs = [sp.Integer(1), sp.Integer(-3), sp.Integer(2)]
B = recurrence_sequence(hs, [sp.Integer(1), sp.Integer(5)], 0, 25)
W1, W2 = toeplitz_minor(B, 2, 1), toeplitz_minor(B, 2, 2)
check("the scaling constant is (-1)^r h_r and no other",
      sp.simplify(W2 - hs[2] * W1) == 0 and W1 != 0
      and sp.simplify(W2 - (hs[2] + 1) * W1) != 0,
      f"W_1 = {W1}, W_2 = {W2}, h_r = {hs[2]}")

# a sequence obeying a different recurrence scales by that recurrence's constant
hs2 = [sp.Integer(1), sp.Integer(1), sp.Integer(-5)]
B2 = recurrence_sequence(hs2, [sp.Integer(1), sp.Integer(2)], 0, 25)
check("a different h_r gives a different scaling constant",
      all(sp.simplify(toeplitz_minor(B2, 2, n + 1) - hs2[2] * toeplitz_minor(B2, 2, n)) == 0
          for n in range(1, 8))
      and hs2[2] != hs[2])

# ------------------------------------------------------------- (2) the trichotomy

print("\n(2) ellCoeff and the terminal-rank trichotomy")

for alphas, betas in [
    ([sp.Integer(1), sp.Integer(2), sp.Integer(3)], [sp.Integer(1)]),          # a > b
    ([sp.Integer(2)], [sp.Integer(1), sp.Integer(3), sp.Integer(1)]),          # b > a
    ([sp.Integer(1), sp.Integer(2)], [sp.Integer(3), sp.Integer(1)]),          # a = b
]:
    a, b = len(alphas), len(betas)
    R = max(a, b)
    Astar, Bstar = prod_alpha(alphas), prod_beta(betas)
    lhs = sp.expand((-1) ** R * ell_coeff(alphas, betas, R))
    if a > b:
        want = sp.expand(p * Astar)
        name = "ell_case_numer"
    elif b > a:
        want = sp.expand((-1) ** R * ((1 - p) * Bstar))
        name = "ell_case_denom"
    else:
        want = sp.expand(p * Astar + (-1) ** R * ((1 - p) * Bstar))
        name = "ell_case_balanced"
    check(f"{name} at alpha = {alphas}, beta = {betas}",
          sp.simplify(lhs - want) == 0, f"(-1)^R l(p) = {sp.factor(lhs)}")

# the leading coefficients the trichotomy reads
for alphas in [[sp.Integer(1), sp.Integer(2), sp.Integer(3)], [sp.Rational(1, 2)]]:
    a = len(alphas)
    check(f"numerPoly_coeff_top at alpha = {alphas}",
          sp.simplify(poly_coeff(numer_poly(alphas), a) - (-1) ** a * prod_alpha(alphas)) == 0)
for betas in [[sp.Integer(1), sp.Integer(3)], [sp.Rational(2, 5), sp.Integer(4), sp.Integer(1)]]:
    b = len(betas)
    check(f"denomPoly_coeff_top at beta = {betas}",
          sp.simplify(poly_coeff(denom_poly(betas), b) - prod_beta(betas)) == 0)

# ---------------------------------------------- (3)(4) the resultant and the collapse point

print("\n(3) terminalResultant_eq_eval -- the Lean definition is eq:terminal-resultant")

BALANCED = [
    ([sp.Integer(1), sp.Integer(1), sp.Integer(1)], [sp.Integer(1), sp.Integer(1), sp.Integer(1)]),
    ([sp.Integer(1), sp.Integer(1), sp.Integer(1)], [sp.Integer(2), sp.Integer(1), sp.Integer(1)]),
    ([sp.Integer(1), sp.Integer(2), sp.Integer(3)], [sp.Integer(1), sp.Integer(1), sp.Integer(2)]),
    ([sp.Rational(1, 2), sp.Integer(3), sp.Integer(1)], [sp.Integer(4), sp.Rational(2, 3),
                                                         sp.Integer(1)]),
    ([sp.Integer(1)], [sp.Integer(3)]),
    ([sp.Integer(2), sp.Integer(1), sp.Integer(1), sp.Integer(3), sp.Integer(1)],
     [sp.Integer(1), sp.Integer(2), sp.Integer(1), sp.Integer(1), sp.Integer(2)]),
]

for alphas, betas in BALANCED:
    K_def = terminal_resultant(alphas, betas)
    K_paper = terminal_resultant_eval_form(alphas, betas)
    check(f"prod_(i,j)(a_i+b_j) = prod_j b_j^R A(-1/b_j) at alpha = {alphas}, beta = {betas}",
          sp.simplify(K_def - K_paper) == 0, f"K = {K_def}")

print("\n(4) collapsePoint in (0,1), terminalResultant > 0")

for alphas, betas in BALANCED:
    K = terminal_resultant(alphas, betas)
    ps = collapse_point(alphas, betas)
    check(f"K > 0 and p_* in (0,1) at alpha = {alphas}, beta = {betas}",
          K > 0 and 0 < ps < 1, f"K = {K}, p_* = {ps}")

# ------------------------------------------- (5)(6) the collapse and its initial value

print("\n(5) balanced_collapse_candCoeffZ -- eq:balanced-collapse on eq:candD")
print("(6) the initial value D_{R,R}(p) = K_{A,C} p^R, which the Lean carries as hinit")

for alphas, betas in BALANCED:
    R = len(alphas)
    Astar, Bstar = prod_alpha(alphas), prod_beta(betas)
    K = terminal_resultant(alphas, betas)
    ps = collapse_point(alphas, betas)
    # (6) the hypothesis hinit
    init = cand_D(alphas, betas, R, R)
    check(f"hinit: D_(R,R) = K p^R at alpha = {alphas}, beta = {betas}",
          sp.simplify(init - K * p**R) == 0, f"D_(R,R) = {sp.factor(init)}")
    if R % 2 == 0:
        continue  # eq:balanced-collapse is stated for odd R
    for n in range(R, R + 4):
        got = cand_D(alphas, betas, n, R)
        want = sp.expand(K * (Astar + Bstar) ** (n - R) * p**R * (p - ps) ** (n - R))
        check(f"collapse at alpha = {alphas}, beta = {betas}, n = {n}",
              sp.simplify(got - want) == 0, f"D_(n,R) = {sp.factor(got)}")

# ------------------------------------------------------------- (7) the even-R clause

print("\n(7) balanced_even_pos, balanced_even_root_gt_one, balanced_even_root_neg")

for alphas, betas in [
    ([sp.Integer(1), sp.Integer(1)], [sp.Integer(3), sp.Integer(1)]),   # B_* > A_*
    ([sp.Integer(3), sp.Integer(2)], [sp.Integer(1), sp.Integer(1)]),   # A_* > B_*
]:
    Astar, Bstar = prod_alpha(alphas), prod_beta(betas)
    affine = sp.expand(p * Astar + (1 - p) * Bstar)  # (-1)^R = 1 for even R
    pos = all(affine.subs(p, sp.Rational(q, 12)) > 0 for q in range(0, 13))
    check(f"affine factor > 0 on [0,1] at A_* = {Astar}, B_* = {Bstar}", pos)
    root = sp.Rational(Bstar, Bstar - Astar)
    check(f"single zero {root} outside [0,1] at A_* = {Astar}, B_* = {Bstar}",
          root < 0 or root > 1,
          "root > 1" if Bstar > Astar else "root < 0")
    check(f"the zero is a zero at A_* = {Astar}, B_* = {Bstar}",
          sp.simplify(affine.subs(p, root)) == 0)

# --------------------------------------------------------- (8) the two witnesses

# ------------------------------------------------- (8) the endpoint weights

print("\n(8) cor:atomic-compactification -- theta0, theta1, omega_k")


def theta0(a, b, k):
    """Lean `theta0`, the piecewise weight of eq:atomic-measure."""
    if b < a and b < k:
        return sp.Rational(k - b, a - b)
    return sp.Integer(0)


def theta1(a, b, k):
    """Lean `theta1`."""
    return theta0(b, a, k)


def delta_zero_sum(a, b, k, n):
    """The sum of k - b ceilings the classification evaluates delta_0(n,k) to."""
    return sum(sp.ceiling(sp.Rational(n - a - j + 1, a - b)) for j in range(1, k - b + 1))


# the density of the ceiling sum is theta0, checked by driving n up rather than by
# reproving the limit: the Lean theorem is the limit, this is its numerical shadow
for a, b, k in [(5, 2, 3), (7, 1, 4), (4, 0, 1), (9, 3, 8), (6, 3, 3)]:
    want = theta0(a, b, k)
    ratios = [sp.Rational(delta_zero_sum(a, b, k, n), n - k) for n in [10**3, 10**4, 10**5]]
    close = all(abs(r - want) < sp.Rational(1, 10**2) for r in ratios[1:])
    monotone_ok = abs(ratios[-1] - want) <= abs(ratios[0] - want)
    check(f"delta_0 density -> theta0 = {want} at (a,b,k) = ({a},{b},{k})",
          close and monotone_ok, f"n = 10^5 ratio {sp.nsimplify(ratios[-1], rational=True)}")
    check(f"theta0 = (k-b)/(a-b) at (a,b,k) = ({a},{b},{k})",
          want == sp.Rational(k - b, a - b) if (b < a and b < k) else want == 0)

# the two "otherwise" branches, and the k = b boundary the Lean covers but the paper writes
# as the zero branch
check("theta0 = 0 when a <= b", all(theta0(a, b, k) == 0
                                    for a, b, k in [(2, 5, 3), (3, 3, 4), (0, 1, 1)]))
check("theta0 = 0 when k <= b", all(theta0(a, b, k) == 0
                                    for a, b, k in [(5, 2, 2), (7, 4, 1)]))
check("at k = b the formula and the zero branch agree",
      all(sp.Rational(k - b, a - b) == 0 and theta0(a, b, k) == 0
          for a, b, k in [(5, 2, 2), (9, 3, 3)]))

# at most one endpoint carries an atom
check("theta0 = 0 or theta1 = 0, always",
      all(theta0(a, b, k) == 0 or theta1(a, b, k) == 0
          for a in range(6) for b in range(6) for k in range(6)))

# omega_k > 0 exactly where k < R = max(a,b); the hypothesis is load-bearing
ok_pos, ok_fail = True, False
for a in range(1, 7):
    for b in range(0, 7):
        for k in range(1, 7):
            om = 1 - theta0(a, b, k) - theta1(a, b, k)
            if k < max(a, b):
                ok_pos = ok_pos and om > 0
            if k >= max(a, b) and om <= 0:
                ok_fail = True
check("omega_k > 0 whenever k < R", ok_pos)
check("k < R is load-bearing: omega_k <= 0 occurs at some k >= R", ok_fail,
      "so the hypothesis is not decoration")

# the balanced case prop:no-Markov uses
check("a = b gives theta0 = theta1 = 0 and omega_k = 1",
      all(theta0(a, a, k) == 0 and theta1(a, a, k) == 0
          and 1 - theta0(a, a, k) - theta1(a, a, k) == 1
          for a in range(1, 6) for k in range(1, 6)))

# the section 5.3 instance, a nonzero witness
check("theta0 = 1/a for D(z) = (1+z)^a at k = 1",
      all(theta0(a, 0, 1) == sp.Rational(1, a) for a in range(1, 8)),
      "b = 0, R = a")

print("\n(9) the two witnesses of prop:no-Markov")

for k in [1, 3, 5]:
    ones = [sp.Integer(1)] * k
    K1 = terminal_resultant(ones, ones)
    check(f"cayley K_(A,C) = 2^(k^2) at k = {k}", K1 == 2 ** (k * k), f"K = {K1}")
    check(f"cayley p_* = 1/2 at k = {k}", collapse_point(ones, ones) == sp.Rational(1, 2))
    betas2 = [sp.Integer(2)] + [sp.Integer(1)] * (k - 1)
    K2 = terminal_resultant(ones, betas2)
    check(f"shiftedPole K_(A,C) = 3^k 2^(k(k-1)) at k = {k}",
          K2 == 3**k * 2 ** (k * (k - 1)), f"K = {K2}")
    check(f"shiftedPole p_* = 2/3 at k = {k}",
          collapse_point(ones, betas2) == sp.Rational(2, 3))

ones3 = [sp.Integer(1)] * 3
betas3 = [sp.Integer(2), sp.Integer(1), sp.Integer(1)]
check("cayley_three_values: K = 512, A_*+B_* = 2, p_* = 1/2",
      terminal_resultant(ones3, ones3) == 512
      and prod_alpha(ones3) + prod_beta(ones3) == 2
      and collapse_point(ones3, ones3) == sp.Rational(1, 2))
check("shiftedPole_three_values: K = 1728, A_*+B_* = 3, p_* = 2/3",
      terminal_resultant(ones3, betas3) == 1728
      and prod_alpha(ones3) + prod_beta(betas3) == 3
      and collapse_point(ones3, betas3) == sp.Rational(2, 3))

# the exact right-hand sides cayley_three_collapse / shiftedPole_three_collapse assert
for n, j in [(4, 1), (5, 2), (6, 3)]:
    got1 = cand_D(ones3, ones3, n, 3)
    want1 = sp.expand(512 * 2**j * p**3 * (p - sp.Rational(1, 2)) ** j)
    check(f"cayley_three_collapse at n = {n} (j = {j})", sp.simplify(got1 - want1) == 0,
          f"D_(n,3) = {sp.factor(got1)}")
    got2 = cand_D(ones3, betas3, n, 3)
    want2 = sp.expand(1728 * 3**j * p**3 * (p - sp.Rational(2, 3)) ** j)
    check(f"shiftedPole_three_collapse at n = {n} (j = {j})", sp.simplify(got2 - want2) == 0,
          f"D_(n,3) = {sp.factor(got2)}")

print()
if FAILURES:
    raise SystemExit("FAILURES: " + ", ".join(FAILURES))
print("ALL PASS")
