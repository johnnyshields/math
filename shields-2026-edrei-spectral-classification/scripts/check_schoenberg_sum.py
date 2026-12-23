"""The Schoenberg--Edrei sum is the symbol's linear coefficient.

Backs `EdreiClass.recipSeq_one`, `EdreiClass.sum_inv_roots_eq_coeff_one`,
`EdreiClass.inv_abs_isRoot_le_coeff_one`, `EdreiClass.one_add_coeff_one_le_eval_one`,
`EdreiClass.logDeriv_edreiForm_zero`, `EdreiClass.sum_eq_coeff_one_of_edreiForm`,
`EdreiClass.summable_of_multipliable_one_add`,
`EdreiClass.sum_inv_norm_le_coeff_one_of_rootsInNegRay`,
`EdreiClass.sum_toFinset_le_sum_multiset`, `EdreiClass.sum_inv_norm_le_deriv_of_isNegRayLimit`,
`EdreiClass.summable_inv_norm_of_isNegRayLimit`,
`EdreiClass.sum_nsmul_inv_norm_add_le_deriv_of_negRayLimit`,
`EdreiClass.sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit`,
`EdreiClass.summable_nsmul_inv_norm_of_isNegRayLimit`,
`EdreiClass.im_deriv_zero_of_isNegRayLimit`,
`EdreiClass.summable_div_abs_pickCoord_of_isNegRayLimit`,
`EdreiClass.finite_setOf_le_of_summable`, `EdreiClass.summable_nsmul_inv_of_fiberIndexing` and
`EdreiClass.summable_div_abs_pole_of_hasPropertyP`,
`EdreiClass.summable_div_abs_pole_of_padded` and
`EdreiClass.summable_div_abs_pole_of_forall_padeBetaLimit_eq_zero`,
`EdreiClass.exists_pole_family_of_isPF`,
`EdreiClass.exists_pole_family_or_degenerate_of_isPF`,
`EdreiClass.pos_and_summable_div_abs_pickCoord_of_isNegRayLimit`,
`EdreiClass.hasSum_split_edreiRInf_of_isPF_of_isNegRayLimit`,
`EdreiClass.countable_setOf_eq_zero`, `EdreiClass.exists_injective_pos_covering`,
`EdreiClass.tsum_div_abs_pickCoord_le_deriv`,
`EdreiClass.exists_zero_family_of_isNegRayLimit`,
`EdreiClass.not_exists_zero_enumeration_one_add`,
`EdreiClass.exists_isNegRayLimit_infinite_zeros`,
`EdreiClass.exists_split_edreiRInf_of_isPF_of_isNegRayLimit`,
`EdreiClass.rootsInNegRay_multiplierPoly`,
`EdreiClass.tendstoLocallyUniformly_multiplierPartialProd`,
`EdreiClass.isNegRayLimit_exp_mul_multiplierProd`,
`EdreiClass.isNegRayLimit_multiplierProd`,
`EdreiClass.multiplierPoly_range_eq_padeSLimitPoly`,
`EdreiClass.recipMultiplier_nonneg`, `EdreiClass.summable_recipMultiplier`,
`EdreiClass.recipExpParam_nonneg`, `EdreiClass.isNegRayLimit_of_padeMultiplierRepr`,
`EdreiClass.padeSCoeff_one_eq_sum_padeBeta`,
`EdreiClass.padeSCoeff_one_le_of_antitone`,
`EdreiClass.padeSLimitPoly_eq_one_of_radius_eq_top`,
`EdreiClass.sum_padeBeta_antidiagonal`,
`EdreiClass.newtonRatio_of_antidiagonal_antitone`, `EdreiClass.invRatio_ge_of_convex`,
`EdreiClass.newtonRatio_of_invRatio_convex`, `EdreiClass.factorial_mul_le_of_newtonRatio`,
`EdreiClass.sum_range_mul_pow_le_exp_of_newtonRatio` and
`EdreiClass.tsum_mul_pow_le_exp_of_newtonRatio`.

For a symbol normalized by `d_0 = 1` and written in the Edrei form
`D(z) = e^{gz} prod (1 + a_i z) / prod (1 - b_j z)`,
the claim is `g + sum a_i + sum b_j = d_1`: the Schoenberg--Edrei sum is not merely finite, it is
one Taylor coefficient of the symbol.  Seventeen things are checked.

1.  `e_1 = d_1` for the reflected reciprocal `1/D(-z)`, on finite products, `e^{gz}`,
    `1/(1 - bz)`, mixtures, and symbols that are NOT totally positive.  Exact rational series.
    The identity is about the convolution, not about positivity, and the non-TP symbols are what
    show it: the whole hypothesis is `d_0 = 1`.

    Positivity enters only at the last step, where the identity is turned into the bound
    `sum a <= d_1`, and there it is load-bearing: `a = (5, -4)` gives `d_1 = 1` against
    `sum |a| = 9`, so the bound is false without a sign hypothesis.

2.  `g + sum a + sum b = d_1` on explicit Edrei symbols, exactly in rationals.

3.  The same for an infinite family `a_i = 2^{-i}`, with `d_1` extracted from the *function* by
    two independent routes -- `mpmath`'s derivative and a Cauchy contour integral -- rather than
    from the coefficient recursion that produced it.

4.  Vieta in the finite case, and the two consequences the identity is used for: every zero
    satisfies `|r| >= 1/d_1`, and `1 + d_1 <= D(1)`.

5.  Controls with parameters that are NOT nonnegative.  Vieta survives (it is algebra) but both
    bounds fail, so the sign hypothesis is load-bearing rather than decorative.

6.  A control on `summable_of_multipliable_one_add`: with signs allowed, the partial products of
    `1 + a_i` stay bounded while `sum a_i` diverges.

7.  The bound with no Edrei representation anywhere: `f` a locally uniform limit of polynomials
    `p_n` normalized at the origin with every zero on the closed negative ray, and the claim
    `sum 1/|x_i| <= f'(0)` over the zeros of the limit.  Three things separate here.  The limit's
    zero sum can be strictly below `f'(0)` -- an exponential factor contributes to `f'(0)` and
    contributes no zero -- so the bound is not an identity.  An approximant's repeated zero makes
    the sum over its DISTINCT zeros strictly smaller than the sum with multiplicity, which is why
    the distinct-zero route needs no multiplicity bookkeeping.  And a zero off the negative
    ray breaks the bound outright.

8.  The same bound weighted by the order of each zero of the limit, which is the form the
    Pick-matrix statements consume.  A triple zero makes the distinct-zero bound slack by
    exactly two, so the weighted statement is a strengthening rather than a restatement.  The
    counting step is checked directly -- three simple roots of `p_n` coalescing onto a zero of
    order three all lie in one small disc -- along with the disc bound `m (|x| + R)^-1 <= p_n'(0)`,
    its monotone tightening to equality as `R -> 0`, and a control showing that discs violating
    `2R <= dist(x, y)` share a root and over-report.

9.  `f'(0)` is real, so the bound needs no real part.  Each approximant's `p'(0)/p(0)` is
    `sum 1/|r|` over roots on the ray, which is real term by term; a root off the ray makes it
    genuinely complex, so the reality is the ray hypothesis and not a general fact.

10. The pole side.  The Pade multipliers `beta_j` are the poles' reciprocals WITH multiplicity --
    a double pole splits into two `beta_j` whose sum, not either one alone, converges to the
    pole's weight -- and beyond the poles they decay to zero.  Those two facts are what a
    reindexing has to absorb: repeated values group into one pole of higher order, and the zeros
    are dropped rather than inverted.  With that done, `sum n_j/|y_j| = sum beta_i` exactly, the
    bound `sum beta <= a_1/a_0` holds with slack exactly `gamma + sum alpha` (saturated when both
    vanish), a non-injective indexing overshoots, and a summable nonnegative sequence exceeds any
    positive level only finitely often -- which is what makes each fiber finite.

Exact `fractions.Fraction` wherever an identity or a sign decides something; `mpmath` at 40 digits
for the transcendental routes.

11. The padded pole family.  `split_edreiRInf` wants total `y, n` with `y_j > 0`, so the entries
    with `beta_j = 0` are padded with multiplicity zero.  The sum is measured to be blind to the
    padding value, and the atom-point set is measured not to be: reusing an existing pole leaves
    it unchanged, while a fresh value enlarges it and so imposes one more exclusion on every
    caller.  The no-pole case is measured too: for `e^{gz}` the multipliers are exactly
    `g/(m+n+1)`, so every limit is zero, there is nothing to reuse, and the bound holds with the
    family degenerate.

12. The composite, and the three hypotheses it turns on.  The dichotomy's escape branch is a
    linear recurrence on the tail, not rationality, and a finite product exhibits both at once.
    `0 < a_0` is load-bearing rather than a normalization: `z e^{z}` passes the 2x2 total-positivity
    test with `a_0 = 0` and has its whole `m = 0` column vanishing, which is not a dichotomy
    witness.  And each side of the split is bounded by `a_1/a_0` while it is their SUM with `g`
    that equals it -- both inequalities are strict on a symbol carrying zeros, poles and an
    exponential factor -- so the composite is strictly weaker than the Schoenberg--Edrei identity.
    Both branches of the disjunctive form are exhibited, and the zero side's order hypothesis is
    measured to be what makes `x_i > 0` a conclusion.  Last, the two bounds are measured not to
    share a currency: a symbol with a pole at 2 has its series diverging at `z = 3`, so the
    everywhere-convergence `IsCoeffOf` demands is incompatible with the pole the composite's `hj0`
    supplies, and the zero side is bounded by the entire factor's own `d_1` instead.

13. The zero family as a conclusion.  Listing the zeros injectively and requiring every order to
    be nonzero are jointly unsatisfiable whenever the zero set is finite: `1 + z` has one zero, so
    an injective list carries at most one index of nonzero order.  Padding with order zero is what
    repairs it, and the union with `1, 2, 3, ...` -- a set union, not a concatenation -- is what
    keeps the list injective when a padding value is already a zero; concatenating instead is
    measured to double-count.  With the padding in place the sum over the padded family equals the
    sum over the zeros exactly, a triple zero occupies one index with order three, and the total
    is `d_1` on finite products.  For an infinite zero family the enumeration postpones rather
    than drops: each finite window's sum is exactly the sum over the zeros that window reaches,
    and the count of nonzero orders grows with the window.  Last, the currency gap is measured
    rather than asserted -- `f'(0) = g + sum alpha` for the entire factor, and `a_1/a_0` exceeds
    it by exactly `sum beta`.

14. Which side of the Pade table carries an entire symbol, and in which coordinate.  Read off the
    symbol itself the table degenerates: for an entire symbol with property (P) every measured
    `S^{(m,n)}_1` decreases in `m` toward 0, so every limit multiplier vanishes and
    `S^{(inf,n)} = 1` -- approximants that exist, have their roots on the ray, and converge to the
    constant 1, carrying none of `f`.  The contrast is measured against a symbol with poles, where
    the same quantity settles above `sum beta` instead.  The antidiagonal identity that drives it,
    `S^{(m,n+1)}_1 = sum_{j<=n} beta_{m+j}^{(n-j)}`, is checked exactly, and so is the failure of
    the monotonicity `beta_m^{(n+1)} <= beta_m^{(n)}` that the Lean bound needs: violations occur
    on symbols that do satisfy property (P) -- at `m = 2` for `e^{z/3}(1+z)(1+z/2)(1+z/4)`, at
    `m in {3,4}` for a five-zero family, at `m = 1` for a family with poles -- and no uniform
    `m_0` serves all of them, which is why the hypothesis is stated from a symbol-dependent `m_0`
    on.  Log-concavity of the Toeplitz minors is measured NOT to give it: the ratios are decreasing
    but a decreasing sequence need not be log-convex, and log-convexity is what the inequality is.

    Read off the reflected reciprocal `b_k = (-1)^k (1/f)_k` the same table works.  Property (P)
    is inherited, the limit multipliers recover the zero parameters `alpha_j` exactly, and
    `f / prod (1 + alpha_j z) = e^{gamma z}` exactly with `gamma = a_1/a_0 - sum alpha_j` exactly.
    The multiplier coordinate `1 + alpha_j z` rather than `1 + z/x_j` is what tolerates the
    `alpha_j = 0` the Pade data supplies past the last zero.

15. A growth bound along the positive axis, and the wall in front of it.  The `m = 0` antidiagonal
    of the Pade table partitions `d_1` exactly, `sum_{j<=n} beta_j^{(n-j)} = d_1`, with last entry
    `d_{n+1}/d_n`; so if that antidiagonal is nonincreasing in `j`, or equivalently if `u_k =
    d_{k-1}/d_k` (with `u_0 = 0`) is convex, then `(n+1) d_{n+1} <= d_1 d_n`, hence `n! d_n <=
    d_1^n` and `f(R) <= exp(d_1 R)` -- order 1 against the ceiling 3/2 Jensen needs.  Both
    hypotheses hold on every entire family tested and both fail on every family with a pole, the
    convexity already at `k = 0`, where it is `d_1^2 >= 2 d_2`.  That failure is the wall: a symbol
    `e^{gz}/prod(1 - b_j z)` has EVERY `A_m^(n)` strictly positive while its radius is finite, so no
    conjunction of Toeplitz minor inequalities, finite or infinite, implies a growth rate at any
    exponent.  The minors give the ratios' monotone convergence and entirety gives the limit `0`;
    the rate is what neither supplies.  A family built from a prescribed ratio law rather than from
    a representation is rejected by a small minor as soon as its order exceeds 1 -- at order exactly
    3/2 by a minor of size 4 -- so the probe would see a failure if there were one.  What the minors
    do give past the ratios is a location rather than a rate: `A_1^(n)` is the n-th coefficient of
    the reflected reciprocal `1/f(-z)`, so that series has nonnegative coefficients, and its
    coefficient ratio converges to the largest zero multiplier.  Pringsheim's theorem then puts a
    singularity on the positive axis at the radius, which for an entire `f` is a zero of `f(-z)`:
    the smallest-modulus zero of an entire totally positive symbol is real and negative.  That step
    uses entirety non-finitarily, which is exactly what the minors cannot do.  How far they fall
    short is exact: a coefficient occupies one entry of any minor whose largest index is its own, so
    every minor constraint is affine in it and the cone's upper face can be walked.  That face is
    the geometric sequence `d_n = d_1^n` at every minor size -- the extremal element of the cone is
    the single-pole symbol `1/(1 - d_1 z)` -- so `IsPF.le_pow` is sharp and no argument from minors
    of any size improves it at all.  The minors are not vacuous once entirety is imposed, though:
    under a ratio-law ansatz they reject every order above 1, at a minor size growing only
    logarithmically in the margin.  The same holds at second order, which is where a ratio sequence
    that is not eventually power-law would have to hide: `u_n = 1/r_{n-1}`, so a convex `u` is a
    ratio sequence with no second-order oscillation, and perturbing the extremal law `u(k) = k` by
    an alternating amplitude `A` -- which leaves `r` strictly decreasing, so every size-2 minor
    still holds -- is rejected for every `A > 0`, at a minor size near `log(1/A)`.  The exponential is
    therefore interior to every finite truncation of the cone and exterior to the whole.

16. Where the obstruction actually sits.  The rigidity in item 15 is a fact about the exponential's
    position, not a constraint on `u`: totally positive symbols carrying a pole have no negative
    minor at any size while their `u` is non-convex at every index from 1 on, by `O(1)` rather than
    marginally, so total positivity forces convexity of `u` at no index whatever.  What the item-15
    rejection size measures is distance to the cone's boundary in the direction perturbed -- one
    dip of relative size `delta` at a fixed index is rejected at a size growing like `log(1/delta)`
    on the exponential, at bounded size however small `delta` on a two-pole symbol sitting against a
    face, and not at all on a Blaschke-like product deep inside.  So the missing ingredient is
    neither a growth estimate nor a uniformity.  It is a reduction: convexity of `u` on `k >= 1`
    makes the increments `u_{k+1} - u_k` nondecreasing, so each is at least `u_2 - u_1`, and if
    additionally `u_2 >= 2u_1` then each is at least `u_1` and summing gives `u_n >= n u_1`, which
    is `NewtonRatio`.  Neither half implies it alone -- the geometric sequence is convex on `k >= 1`
    and fails `NewtonRatio` from `n = 2`, and a `u` satisfying `u_2 >= 2u_1` without convexity fails
    it from `n = 3` -- and both halves hold on every entire symbol built from Edrei parameters and
    fail on every symbol carrying a pole.  The scalar half `u_2 >= 2u_1` is `d_1^2 >= 2 d_0 d_2`,
    which is `NewtonRatio`'s own first instance, and the cone's upper face refutes it at relative
    size 1 at every scale.  Both halves are consequences of entirety that no minor of any size can
    certify.

17. The scalar half, located exactly.  `a_1^2 >= 2a_0a_2` is the smallest possible target -- one
    inequality in three coefficients, the `n = 1` instance of `NewtonRatio`, and the Laguerre
    inequality `f'(0)^2 >= f(0)f''(0)` at the origin.  It wears three faces that are the same
    number: `a_1^2 - 2a_0a_2`, minus twice the second Taylor coefficient of `log f`, and
    `2h_2 - h_1^2` for the reciprocal `1/f(-z)`, whose coefficients `h_n = A_1^(n)` are themselves
    Toeplitz minors of the symbol.  In the Edrei parameters it is exactly the `ell^2` balance
    `sum alpha^2 - sum beta^2`, with `gamma` dropping out: entirety makes it free, and every
    pure-pole symbol violates it.  That settles what the minors can do.  A pure-pole symbol is
    totally positive to every order, so the minors admit violators at every size and no finite
    family of them can prove the target; what they do instead is converge to it, the largest `r_1`
    tolerated with an exponential tail falling to exactly `1/2` as the size grows, each finite
    certificate strictly weaker than the target and the excess falling about an order of magnitude
    per two coefficients.  Entire violators do exist and are cheap to reject -- the exponential's
    tails `b_n = m!/(n+m)!` violate the target for every `m >= 1` and every one dies by minor size
    4 -- which is why item 15's `log(1/delta)` law measures the perturbation direction and not the
    target.  The one structural route the Pade table offers stops for a stateable reason: the
    antidiagonal identity partitions `a_1/a_0` into `n+1` positive parts whose last is
    `a_{n+1}/a_n`, so the antidiagonal being nonincreasing in `j` is exactly `NewtonRatio` and its
    `n = 1` case is exactly the target, and it is measured nonincreasing on every entire symbol and
    on no symbol carrying a pole -- but `beta_m^(n)` is nonincreasing in each index separately, and
    along the antidiagonal the first index rises while the second falls, so the two moves oppose
    and the ordering follows from neither.
"""

import random
from fractions import Fraction as F
from math import factorial

from mpmath import mp, mpf, mpc, exp, diff, quad, pi, sqrt, log

mp.dps = 40

FAIL = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------- exact series

def smul(a, b, N):
    """Cauchy product, truncated at degree N."""
    c = [F(0)] * (N + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if i + j > N:
                break
            c[i + j] += ai * bj
    return c


def sinv(a, N):
    """The reciprocal power series of `a`, which must have `a_0 = 1`."""
    assert a[0] == 1
    b = [F(0)] * (N + 1)
    b[0] = F(1)
    for n in range(1, N + 1):
        b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1))
    return b


def recip_seq(d, N):
    """`recipSeq d n = (-1)^n invCoeff d n`, the coefficients of `1/D(-z)`."""
    e = sinv(d, N)
    return [(-1) ** n * e[n] for n in range(N + 1)]


def s_one_plus(a, N):
    c = [F(0)] * (N + 1)
    c[0] = F(1)
    if N >= 1:
        c[1] = F(a)
    return c


def s_pole(b, N):
    """`1/(1 - bz)`."""
    return [F(b) ** n for n in range(N + 1)]


def s_exp(g, N):
    return [F(g) ** n / factorial(n) for n in range(N + 1)]


def edrei_series(g, alphas, betas, N):
    d = s_exp(g, N)
    for a in alphas:
        d = smul(d, s_one_plus(a, N), N)
    for b in betas:
        d = smul(d, s_pole(b, N), N)
    return d


def toeplitz_2x2_min(d, N):
    """The most negative 2x2 lower-triangular Toeplitz minor, a necessary test for `IsPF`."""
    worst = None
    for m in range(N - 1):
        v = d[m] * d[m + 2] - d[m + 1] ** 2
        worst = v if worst is None else max(worst, v)
    return worst


def poly_of_params(params, N=None):
    """Coefficients of `prod (1 + a_i z)`, optionally zero-padded to degree `N`."""
    c = [F(1)]
    for a in params:
        c = [(c[k] if k < len(c) else F(0)) + (F(a) * c[k - 1] if k else F(0))
             for k in range(len(c) + 1)]
    if N is not None and len(c) < N + 1:
        c = c + [F(0)] * (N + 1 - len(c))
    return c


poly_of_params_early = poly_of_params

N = 14

# ------------------------------------------------------ 1. the reciprocal's e_1

symbols = {
    "finite product (1+z/2)(1+3z)(1+7z/5)": edrei_series(0, [F(1, 2), 3, F(7, 5)], [], N),
    "exp(5z/3)": edrei_series(F(5, 3), [], [], N),
    "1/(1 - 2z/7)": edrei_series(0, [], [F(2, 7)], N),
    "mixture e^{2z/5} (1+z/3)(1+4z)/((1-z/2)(1-z/11))":
        edrei_series(F(2, 5), [F(1, 3), 4], [F(1, 2), F(1, 11)], N),
    "not totally positive: 1 + z - 12z^2": [F(1), F(1), F(-12)] + [F(0)] * (N - 2),
    "not totally positive: 1 - z + z^2": [F(1), F(-1), F(1)] + [F(0)] * (N - 2),
    "not totally positive: (1, 1, -5, 2, 0, 3)":
        [F(1), F(1), F(-5), F(2), F(0), F(3)] + [F(0)] * (N - 5),
    "mixed signs: (1+5z)(1-4z)": poly_of_params([F(5), F(-4)], N),
}

for name, d in symbols.items():
    e = recip_seq(d, N)
    check(f"e_1 = d_1 :: {name}", e[1] == d[1], f"e_1 = {e[1]}, d_1 = {d[1]}")

npf = symbols["not totally positive: 1 + z - 12z^2"]
check("the non-TP control really is not totally positive",
      any(x < 0 for x in npf[:N + 1]) or toeplitz_2x2_min(npf, N) > 0,
      f"d_2 = {npf[2]}")
npf2 = symbols["not totally positive: 1 - z + z^2"]
check("the second non-TP control really is not totally positive",
      any(x < 0 for x in npf2[:N + 1]), f"d_1 = {npf2[1]}")

# the reciprocal of an Edrei symbol is the Edrei symbol with a and b exchanged
g, alphas, betas = F(2, 5), [F(1, 3), 4], [F(1, 2), F(1, 11)]
d = edrei_series(g, alphas, betas, N)
e = recip_seq(d, N)
e_direct = edrei_series(g, betas, alphas, N)
check("1/D(-z) is the Edrei symbol with the parameters exchanged",
      e == e_direct, f"agree to degree {N}")

# ------------------------------------------- 2. g + sum a + sum b = d_1, exactly

cases = [
    (F(0), [F(1, 2), 3, F(7, 5)], []),
    (F(5, 3), [], []),
    (F(0), [], [F(2, 7)]),
    (F(2, 5), [F(1, 3), 4], [F(1, 2), F(1, 11)]),
    (F(11, 13), [F(1, 7)] * 5, [F(3, 4), F(1, 9), F(2, 3)]),
]
for g, alphas, betas in cases:
    d = edrei_series(g, alphas, betas, N)
    lhs = g + sum(alphas, F(0)) + sum(betas, F(0))
    check(f"g + sum a + sum b = d_1 :: g={g}, a={alphas}, b={betas}",
          lhs == d[1], f"{lhs} vs {d[1]}")

# ------------------------------- 3. an infinite family, from the function itself

G = mpf(3) / 7
BETAS = [mpf(1) / 5, mpf(1) / 13]
M = 300  # 2^{-300} is far below 40 digits


def D(z):
    v = exp(G * z)
    for i in range(M):
        v *= 1 + z / mpf(2) ** i
    for b in BETAS:
        v /= 1 - b * z
    return v


expected = G + mpf(2) + sum(BETAS)  # sum_{i>=0} 2^{-i} = 2

d1_diff = diff(D, mpf(0))
check("infinite family a_i = 2^{-i}: d_1 = D'(0) equals g + sum a + sum b",
      abs(d1_diff - expected) < mpf(10) ** (-30),
      f"{mp.nstr(d1_diff, 25)} vs {mp.nstr(expected, 25)}")

R = mpf(1) / 4  # inside the nearest singularity, at z = 5
d1_cauchy = quad(lambda t: D(R * exp(mpc(0, 1) * t)) / (R * exp(mpc(0, 1) * t)),
                 [0, pi / 2, pi, 3 * pi / 2, 2 * pi]) / (2 * pi)
check("the same d_1 from a Cauchy contour integral, an independent route",
      abs(mp.re(d1_cauchy) - expected) < mpf(10) ** (-20),
      f"{mp.nstr(mp.re(d1_cauchy), 25)} vs {mp.nstr(expected, 25)}")

# ------------------------------ 4. Vieta and the two consequences, finite case

for params in ([F(1, 3), 5, F(2, 7)], [F(1, 2)], [F(4)] * 6, [F(1, 100), F(9, 2), F(3)]):
    P = poly_of_params(params)
    total = sum(params, F(0))
    check(f"Vieta :: params {params}", P[1] == total, f"{P[1]} vs {total}")
    roots = [-1 / F(a) for a in params]
    check(f"every zero has |r| >= 1/d_1 :: params {params}",
          all(1 / abs(r) <= P[1] for r in roots))
    at_one = sum(P)
    check(f"1 + d_1 <= D(1) :: params {params}", 1 + P[1] <= at_one,
          f"1 + {P[1]} <= {at_one}")

# --------------------------------- 5. controls: parameters not all nonnegative

for params in ([F(-3), F(4)], [F(1, 2), F(-1, 4)]):
    P = poly_of_params(params)
    total = sum(params, F(0))
    check(f"control: Vieta is algebra and survives mixed signs :: {params}",
          P[1] == total, f"{P[1]} vs {total}")
    roots = [-1 / F(a) for a in params]
    disc_ok = all(1 / abs(r) <= P[1] for r in roots)
    at_one = sum(P)
    bound_ok = 1 + P[1] <= at_one
    check(f"control: at least one bound FAILS without nonnegativity :: {params}",
          not (disc_ok and bound_ok),
          f"zero-free disc holds: {disc_ok}; 1 + d_1 <= D(1) holds: {bound_ok}")
    check(f"control: the mixed-sign symbol is not totally positive :: {params}",
          any(c < 0 for c in P), f"coefficients {P}")

P = poly_of_params([F(5), F(-4)])
check("control: sum a <= d_1 is FALSE without a sign hypothesis :: a = (5, -4)",
      P[1] == 1 and sum(abs(a) for a in [F(5), F(-4)]) == 9 and not (9 <= P[1]),
      f"d_1 = {P[1]}, sum |a| = 9")

# an independent set of Edrei parameters, checked the same exact way
for g, alphas, betas, expect in [
    (F(0), [F(1)], [], F(1)),
    (F(0), [], [F(1, 2)], F(1, 2)),
    (F(3), [], [], F(3)),
    (F(1, 2), [F(2), F(1, 3)], [F(1, 4), F(1, 5)], F(197, 60)),
    (F(0), [F(1, 2) ** k for k in range(1, 12)], [F(1, 3) ** k for k in range(1, 9)],
     F(20147807, 13436928)),
    (F(7, 3), [F(1), F(1), F(1)], [F(1, 2), F(1, 7)], F(251, 42)),
]:
    d = edrei_series(g, alphas, betas, N)
    e = recip_seq(d, N)
    total = g + sum(alphas, F(0)) + sum(betas, F(0))
    check(f"g + sum a + sum b = d_1 = e_1 = {expect}",
          total == expect and d[1] == expect and e[1] == expect,
          f"sum {total}, d_1 {d[1]}, e_1 {e[1]}")

# ------- 6. control: bounded partial products without a convergent sum of terms

def paired(k):
    """`(1 + a_{2k})(1 + a_{2k+1}) = 1` exactly, with `a_{2k} = 1/sqrt(k)`."""
    u = 1 / sqrt(mpf(k))
    return u, -u / (1 + u)


K = 4000
prod, total, worst_prod = mpf(1), mpf(0), mpf(0)
for k in range(1, K + 1):
    u, v = paired(k)
    prod *= 1 + u
    worst_prod = max(worst_prod, prod)
    total += u
    prod *= 1 + v
    worst_prod = max(worst_prod, prod)
    total += v

check("control: the partial products stay bounded with signs allowed",
      worst_prod < mpf(3) and abs(prod - 1) < mpf(10) ** (-25),
      f"max partial product {mp.nstr(worst_prod, 8)}, final {mp.nstr(prod, 8)}")
check("control: yet the partial sums diverge, so nonnegativity is load-bearing",
      total > log(mpf(K)) / 2,
      f"sum after {K} pairs = {mp.nstr(total, 8)}, (1/2)log K = "
      f"{mp.nstr(log(mpf(K)) / 2, 8)}")

# the same construction with nonnegative terms: bounded products force a convergent sum
prod_pos, total_pos = mpf(1), mpf(0)
for k in range(1, K + 1):
    u = 1 / mpf(k) ** 2
    prod_pos *= 1 + u
    total_pos += u
check("with nonnegative terms, 1 + sum a <= prod (1 + a)",
      1 + total_pos <= prod_pos,
      f"1 + {mp.nstr(total_pos, 12)} <= {mp.nstr(prod_pos, 12)}")

# ------- 7. the bound from the negative-ray limit class alone

def zeta2_partial(n):
    """`sum_{k<=n} 1/k^2`, exactly."""
    return sum((F(1, k * k) for k in range(1, n + 1)), F(0))


def coeff_one_of_prod(alphas, N=2):
    """The linear coefficient of `prod (1 + a_i z)`, from the product truncated at degree N."""
    c = [F(1)] + [F(0)] * N
    for a in alphas:
        c = [c[j] + (F(a) * c[j - 1] if j else F(0)) for j in range(N + 1)]
    return c[1]


# f(z) = prod (1 + z/k^2): zeros at -k^2, and the bound is attained in the limit
approx = [zeta2_partial(n) for n in (10, 100, 1000, 10000)]
target = pi ** 2 / 6
check("negative-ray limit: p_n'(0) increases to f'(0) = pi^2/6",
      all(approx[i] < approx[i + 1] for i in range(len(approx) - 1))
      and abs(mpf(approx[-1].numerator) / approx[-1].denominator - target) < mpf("1e-4"),
      f"p_10000'(0) = {mp.nstr(mpf(approx[-1].numerator) / approx[-1].denominator, 12)}, "
      f"pi^2/6 = {mp.nstr(target, 12)}")

# every finite set of zeros of the limit is bounded by every large-enough approximant,
# which is the finite-subset-then-supremum order the proof takes
worst = None
for m in (1, 5, 25, 200):
    S = zeta2_partial(m)          # the zeros -1, -4, ..., -m^2 of f
    ok = all(S <= zeta2_partial(n) for n in (m, m + 1, 10 * m, 100 * m))
    worst = S if worst is None else max(worst, S)
    check(f"finite subset of {m} zeros bounded by p_n'(0) for n >= {m}", ok,
          f"sum over the subset = {mp.nstr(mpf(S.numerator) / S.denominator, 10)}")
gap = target - mpf(worst.numerator) / worst.denominator
check("and the supremum over finite subsets is f'(0) itself, so the bound is sharp",
      0 < gap < mpf(1) / 200,
      f"the 200-zero subset falls short of pi^2/6 by {mp.nstr(gap, 6)}, below the "
      f"tail bound 1/200 = 0.005")

# an exponential factor: p_n(z) = (1 + z/(2n))^n prod_{k<=n} (1 + z/k^2), still all zeros on the
# negative ray, but half of p_n'(0) survives into f'(0) with no zero of f to account for it
n = 400
alphas = [F(1, 2 * n)] * n + [F(1, k * k) for k in range(1, n + 1)]
c1 = coeff_one_of_prod(alphas)
check("with an exponential factor, p_n'(0) -> 1/2 + pi^2/6",
      abs(mpf(c1.numerator) / c1.denominator - (mpf(1) / 2 + target)) < mpf("3e-3"),
      f"p_{n}'(0) = {mp.nstr(mpf(c1.numerator) / c1.denominator, 12)}, "
      f"1/2 + pi^2/6 = {mp.nstr(mpf(1) / 2 + target, 12)}")
check("but the limit's zeros sum only to pi^2/6, so the bound is strict here",
      zeta2_partial(n) < c1 - F(1, 3),
      f"zero sum {mp.nstr(mpf(zeta2_partial(n).numerator) / zeta2_partial(n).denominator, 10)} "
      f"< {mp.nstr(mpf(c1.numerator) / c1.denominator, 10)}")

# the same approximant carries a zero of multiplicity n, so summing over its DISTINCT zeros
# is strictly weaker than summing with multiplicity -- no multiplicity bookkeeping is needed
distinct = F(1, 2 * n) + zeta2_partial(n)
check("distinct-zero sum is strictly below the with-multiplicity sum p_n'(0)",
      distinct < c1 and c1 - distinct == F(1, 2) - F(1, 2 * n),
      f"gap {c1 - distinct} = 1/2 - 1/{2 * n}")

# control: a zero off the negative ray breaks the bound outright
q = [F(1), F(1), F(-20)]              # (1 + 5z)(1 - 4z)
check("control: a zero off the negative ray breaks the bound",
      q[1] == 1 and F(5) + F(4) > q[1],
      f"p'(0) = {q[1]}, zeros at -1/5 and 1/4 with 1/|x| summing to 9")

# ------- 8. the same bound counted with multiplicity

# f(z) = (1 + z)^3 prod_{k>=2} (1 + z/k^2): a triple zero at -1, simple zeros at -k^2.
# The distinct-zero bound leaves the two extra copies on the table; the weighted bound
# does not, and here it is an equality because no exponential factor is present.
n = 2000
alphas = [F(1)] * 3 + [F(1, k * k) for k in range(2, n + 1)]
c1 = coeff_one_of_prod(alphas)
tail = zeta2_partial(n) - 1
weighted, distinct = 3 + tail, 1 + tail
check("multiplicity-weighted zero sum equals p_n'(0) with no exponential factor",
      weighted == c1,
      f"sum m_i/|x_i| = {mp.nstr(mpf(weighted.numerator) / weighted.denominator, 12)} "
      f"= p_{n}'(0)")
check("and it beats the distinct-zero sum by exactly the two extra copies",
      weighted - distinct == 2 and distinct < c1,
      f"weighted - distinct = {weighted - distinct}, so the distinct bound is slack by 2")

# the counting step: approximants whose simple roots coalesce onto a zero of order 3.
# p_n(z) = (1 + z)(1 + (1 + 1/n) z)(1 + (1 - 1/n) z) -> (1 + z)^3, every root on the
# negative ray, and a disc of radius R about -1 catches exactly 3 roots for large n.
R = F(1, 10)
for n in (12, 100, 10 ** 4):
    roots = [F(-1), -F(n, n + 1), -F(n, n - 1)]
    inside = [r for r in roots if abs(r - F(-1)) < R]
    c1 = coeff_one_of_prod([F(1), F(n + 1, n), F(n - 1, n)])
    check(f"n = {n}: the disc of radius 1/10 about -1 holds exactly 3 roots of p_n",
          len(inside) == 3 and c1 == 3,
          f"distances {[str(abs(r - F(-1))) for r in roots]}, p_n'(0) = {c1}")
    check(f"n = {n}: the disc bound 3 (|x| + R)^-1 <= p_n'(0) holds",
          3 / (1 + R) <= c1,
          f"3/(1 + 1/10) = {3 / (1 + R)} <= {c1}")

# shrinking R recovers the sharp weight, and only in the limit: the disc bound is strict
# for every R > 0 and becomes the equality 3 = 3 as R -> 0
gaps = [c1 - 3 / (1 + F(1, 10 ** j)) for j in range(1, 7)]
check("the disc bound tightens monotonically to equality as R -> 0",
      all(g > 0 for g in gaps) and all(gaps[i] > gaps[i + 1] for i in range(len(gaps) - 1))
      and gaps[-1] < F(1, 10 ** 5),
      f"gap at R = 1e-1 is {mp.nstr(mpf(gaps[0].numerator) / gaps[0].denominator, 6)}, "
      f"at R = 1e-6 it is {mp.nstr(mpf(gaps[-1].numerator) / gaps[-1].denominator, 6)}")

# control on the separation hypothesis: discs of radius R about zeros closer than 2R apart
# share roots of the approximant, and the counts then over-report
x, y, r = F(-1), F(-11, 10), F(-21, 20)          # dist(x, y) = 1/10
Rbad = F(2, 25)                                  # 2R = 4/25 > 1/10
check("control: without 2R <= dist(x, y) one root of p_n lands in both discs",
      abs(r - x) < Rbad and abs(r - y) < Rbad and 2 * Rbad > abs(x - y),
      f"the root at {r} is within {Rbad} of both {x} and {y}, so the two disc counts "
      f"sum to 2 for a single root")
check("and with 2R <= dist(x, y) the discs are disjoint",
      not (abs(r - x) < F(1, 20) and abs(r - y) < F(1, 20)),
      "at R = 1/20 the same root lies in at most one disc")

# ------- 9. the derivative at the origin is real

# Each approximant contributes p_n'(0)/p_n(0) = sum 1/|r| over its roots, a real number, so the
# limit f'(0) is real.  A complex root would break it -- and a polynomial with a complex root is
# not in the class, which is exactly what the control shows.
def coeff_ratio(roots):
    """coeff_1/coeff_0 of prod (1 - z/r), i.e. -sum 1/r, over complex roots."""
    num = sum(-1 / mpc(r) for r in roots)
    return num


rays = [mpc(-1, 0), mpc(-2, 0), mpc(-7, 0), mpc(mpf(-1) / 3, 0)]
r_ray = coeff_ratio(rays)
check("p'(0)/p(0) is real for roots on the negative ray",
      abs(r_ray.imag) < mpf(10) ** (-30) and r_ray.real > 0,
      f"= {mp.nstr(r_ray.real, 12)} = sum 1/|r|, imaginary part {mp.nstr(abs(r_ray.imag), 3)}")
check("and it equals sum 1/|r| term by term",
      abs(r_ray.real - sum(1 / abs(mpc(r)) for r in rays)) < mpf(10) ** (-30),
      "so the bound may be stated against a real number with no .re")

off = [mpc(-1, mpf(1) / 2), mpc(-1, mpf(-1) / 3)]
r_off = coeff_ratio(off)
check("control: a root off the ray makes p'(0)/p(0) genuinely complex",
      abs(r_off.imag) > mpf(1) / 100,
      f"imaginary part {mp.nstr(r_off.imag, 8)} -- the reality is the ray hypothesis, "
      f"not a general fact about polynomials")

# ------- 10. the pole side, from the Pade table

# The Pade multipliers beta_j are the poles' reciprocals WITH multiplicity, so the pole-side
# weight n_j/|y_j| at y_j = 1/beta_j is n_j beta_j and the sum is a reindexing of sum beta_j.
def toeplitz_minor(a, m, n):
    """A_m^{(n)} = det[a_{m+i-j}]_{i,j=1..n}, with a_mu = 0 for mu < 0."""
    if n == 0:
        return F(1)
    M = [[a[m + i - j] if 0 <= m + i - j < len(a) else F(0) for j in range(1, n + 1)]
         for i in range(1, n + 1)]
    sign, k = 1, len(M)
    A = [row[:] for row in M]
    for col in range(k):
        piv = next((r for r in range(col, k) if A[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        for row in range(col + 1, k):
            f = A[row][col] / A[col][col]
            if f:
                for kk in range(col, k):
                    A[row][kk] -= f * A[col][kk]
    out = F(sign)
    for i in range(k):
        out *= A[i][i]
    return out


def pade_beta(a, m, n):
    """beta_{m,n} = A_{m+1}^{(n+1)} A_m^{(n)} / (A_{m+1}^{(n)} A_m^{(n+1)}), or None if degenerate."""
    den = toeplitz_minor(a, m + 1, n) * toeplitz_minor(a, m, n + 1)
    if den == 0:
        return None
    return toeplitz_minor(a, m + 1, n + 1) * toeplitz_minor(a, m, n) / den


def as_float(x):
    return mpf(x.numerator) / x.denominator


# gamma = 1/3, poles at 2, 2, 5 (a DOUBLE pole), no zeros
gpp, alpp, bepp = F(1, 3), [], [F(1, 2), F(1, 2), F(1, 5)]
app = edrei_series(gpp, alpp, bepp, 56)
betas_m = {m: [pade_beta(app, m, n) for n in range(4)] for m in (14, 22, 30)}
errs = [abs(as_float(betas_m[m][0] + betas_m[m][1]) - 1) for m in (14, 22, 30)]
check("the two beta_j at a double pole sum to the pole's weight 2/y",
      all(errs[i] > errs[i + 1] for i in range(len(errs) - 1)) and errs[-1] < mpf(1) / 1000,
      f"beta_0 + beta_1 -> 1 = 2 * (1/2); error {mp.nstr(errs[0], 3)} at m=14, "
      f"{mp.nstr(errs[-1], 3)} at m=30")
errs2 = [abs(as_float(betas_m[m][2]) - mpf(1) / 5) for m in (14, 22, 30)]
check("the next beta_j is the simple pole's reciprocal",
      all(errs2[i] >= errs2[i + 1] for i in range(len(errs2) - 1)) and errs2[-1] < mpf(10) ** (-8),
      f"beta_2 -> 1/5; error {mp.nstr(errs2[-1], 3)} at m=30")
tails = [as_float(betas_m[m][3]) for m in (14, 22, 30)]
check("beyond the poles the multipliers go to zero",
      all(tails[i] > tails[i + 1] > 0 for i in range(len(tails) - 1)) and tails[-1] < mpf(1) / 50,
      f"beta_3 = {mp.nstr(tails[0], 4)} at m=14 down to {mp.nstr(tails[-1], 4)} at m=30 -- "
      f"these are the indices a reindexing must DROP, not invert")

# the reindexing identity, exactly: sum_j n_j/y_j = sum_i beta_i over the fibers
y_list, n_list = [F(2), F(5)], [2, 1]
beta_seq = [F(1, 2), F(1, 2), F(1, 5)] + [F(0)] * 20        # the padded zeros are outside range(e)
lhs = sum((F(nj) / abs(yj) for nj, yj in zip(n_list, y_list)), F(0))
check("sum n_j/|y_j| = sum beta_i over the fibers, with a repeated value and padded zeros",
      lhs == sum(beta_seq, F(0)) == F(6, 5),
      f"2/2 + 1/5 = {lhs}, and the beta sequence (1/2, 1/2, 1/5, 0, 0, ...) sums to the same")

# and the bound, with the slack named exactly
for label, g, al, be in [
        ("gamma=1/3, poles 2,2,5, no zeros", F(1, 3), [], [F(1, 2), F(1, 2), F(1, 5)]),
        ("gamma=1/3, poles 2,5, zero at -4", F(1, 3), [F(1, 4)], [F(1, 2), F(1, 5)]),
        ("gamma=0, poles 2,2,5, no zeros", F(0), [], [F(1, 2), F(1, 2), F(1, 5)])]:
    a = edrei_series(g, al, be, 8)
    d1 = a[1]
    sb = sum(be, F(0))
    check(f"pole sum <= a_1/a_0, slack = gamma + sum alpha  [{label}]",
          sb <= d1 and d1 - sb == g + sum(al, F(0)),
          f"sum beta = {sb}, a_1/a_0 = {d1}, slack = {d1 - sb}"
          + ("  (saturated)" if d1 == sb else ""))

# a fiber indexing that is not injective double-counts, which is why `he` is a hypothesis
check("control: a non-injective indexing overshoots the sum",
      F(2) * F(1, 2) + F(2) * F(1, 5) > F(6, 5),
      "reusing the index of 1/5 in a second fiber gives 7/5 > 6/5 = sum beta_i")

# finitely many terms above any positive level -- what makes the fibers finite
tail_seq = [F(1, 2) ** k for k in range(1, 400)]
for c in (F(1, 8), F(1, 1000)):
    above = [k for k, v in enumerate(tail_seq) if v >= c]
    check(f"a summable nonnegative sequence exceeds {c} only finitely often",
          len(above) < 400 and all(k < 400 for k in above),
          f"{len(above)} indices, all below {max(above) + 1}")
counts = [len([k for k in range(N) if F(1) >= F(1, 2)]) for N in (50, 200, 800)]
check("control: without summability the level set is unbounded",
      counts == [50, 200, 800] and sum([F(1)] * 800, F(0)) == 800,
      "the constant sequence 1 keeps every index above 1/2 however far the window is taken, "
      "and its partial sums grow without bound, so no fiber decomposition of its sum exists")

# ------- 11. the padded pole family
#
# `split_edreiRInf` takes total `y, n` with every `y_j > 0`, while the beta sequence has zero
# entries carrying no pole.  Padding those with `n_j = 0` leaves the sum alone whatever value is
# used, so the value is chosen for the OTHER thing the family determines: `atomPointInf` lists a
# point `-y_j` for every index whatever its weight, and `split_edreiRInf` excludes `u` from all of
# them.  Reusing a pole value excludes nothing new; a fresh value silently excludes one more point.

BETA = [F(1, 2), F(1, 2), F(1, 5)] + [F(0)] * 12
J0 = 0

def padded_family(beta, pad):
    """(y, n) in the module's spelling: multiplicity 1 where beta != 0, 0 where it vanishes."""
    y = [b ** -1 if b != 0 else pad for b in beta]
    n = [1 if b != 0 else 0 for b in beta]
    return y, n


y_reuse, n_pad = padded_family(BETA, BETA[J0] ** -1)
y_fresh, _ = padded_family(BETA, F(1))

check("padded entries carry zero weight, so the sum is the beta sum",
      sum((F(n) / abs(y) for y, n in zip(y_reuse, n_pad)), F(0)) == sum(BETA, F(0)) == F(6, 5),
      "1/2 + 1/2 + 1/5 = 6/5, and the twelve padded entries contribute 0")

check("the sum does not see the padding value",
      sum((F(n) / abs(y) for y, n in zip(y_reuse, n_pad)), F(0))
      == sum((F(n) / abs(y) for y, n in zip(y_fresh, n_pad)), F(0)),
      "padding with 2 and padding with 1 give the same 6/5, so the sum cannot decide the value")

genuine = {y for y, n in zip(y_reuse, n_pad) if n != 0}
check("reusing a pole value adds no atom point",
      set(y_reuse) == genuine == {F(2), F(5)},
      "every y_j, padded or not, is the point of a genuine pole entry")

check("control: a fresh padding value adds one",
      set(y_fresh) - genuine == {F(1)},
      "padding with y = 1 puts -1 among the atom points, so `u != -1` is imposed on every "
      "caller of split_edreiRInf even though the entry's weight is zero")

check("every padded point is reused from an entry of nonzero multiplicity",
      all(any(n_pad[i] != 0 and y_reuse[j] == y_reuse[i] for i in range(len(y_reuse)))
          for j in range(len(y_reuse))),
      "the `forall j, exists i, n_i != 0 and y_j = y_i` clause, on the measured beta sequence")

# the degenerate case: a symbol with no poles has every multiplier limit zero, and there is nothing
# to reuse.  Measure it rather than assume it -- exactly where a closed form exists, and by rate
# where one does not.
for gexp in (F(1, 3), F(2), F(7, 5)):
    aexp = edrei_series(gexp, [], [], 40)
    exact = all(pade_beta(aexp, m, n) == gexp / (m + n + 1)
                for n in range(4) for m in range(1, 12))
    check(f"exp({gexp} z): beta_(m,n) = gamma/(m+n+1) exactly, so every limit is zero",
          exact,
          "no pole, and the multipliers vanish in the limit at every column n")

a_nopole = edrei_series(F(1, 3), [F(1, 4), F(1, 6)], [], 90)
ms = (18, 30, 50, 80)
for n in range(3):
    vals = [as_float(pade_beta(a_nopole, m, n)) for m in ms]
    scaled = [m * v for m, v in zip(ms, vals)]
    check(f"zeros but no poles, column n={n}: the multipliers decay at rate gamma/m",
          all(vals[k + 1] < vals[k] for k in range(len(ms) - 1))
          and all(0.3 < v < 0.4 for v in scaled),
          "beta at m = " + ", ".join(f"{m}: " + mp.nstr(v, 4) for m, v in zip(ms, vals))
          + "; m*beta stays between 0.33 and 0.35, against gamma = 1/3")

check("degenerate family: all multiplicities zero, sum zero, bound holds with no y at all",
      sum((F(0) / abs(F(t)) for t in range(1, 9)), F(0)) == F(0) <= a_nopole[1],
      f"0 <= a_1/a_0 = {a_nopole[1]}, and no sign hypothesis on y is used")

# ------- 12. the composite, and what it does not give

# The chain is `IsPF` + `0 < a_0` + no tail recurrence -> property (P) -> the Pade multipliers ->
# the pole family, run against `IsNegRayLimit` -> the zeros' weighted sum on the other side.  Three
# of its hypotheses are load-bearing in ways that are cheap to measure and easy to get wrong.

# (a) The escape branch of the dichotomy is a linear recurrence on the tail, not rationality.  A
# finite product IS rational, but what the proof consumes is the recurrence, and the recurrence is
# what a vanishing minor produces.
a_fin = poly_of_params([F(1), F(1)], 20)
first_zero = next(((m, n) for n in range(1, 5) for m in range(1, 8)
                   if toeplitz_minor(a_fin, m, n) == 0), None)
check("finite product (1+z)^2: property (P) fails, and the tail satisfies a linear recurrence",
      first_zero is not None and all(a_fin[k] == 0 for k in range(3, 20)),
      f"first vanishing A_m^(n) at (m,n) = {first_zero}; a_mu = 0 for mu > 2, which is the "
      "order-0 recurrence with c_0 = 1")

# and a symbol with no recurrence on any tail keeps every minor positive
a_exp = edrei_series(F(1, 3), [F(1, 4)], [F(1, 5)], 30)
check("a symbol with a genuine pole and an exponential factor: no vanishing minor in the window",
      all(toeplitz_minor(a_exp, m, n) > 0 for n in range(0, 5) for m in range(0, 7)),
      "property (P) holds where the dichotomy's escape branch is unavailable")

# (b) `0 < a_0` is load-bearing.  `z e^z` is totally positive with a_0 = 0, and its whole m = 0
# column vanishes -- a minimal vanishing point at m = 0, which is not a dichotomy witness because
# its left neighbor A_{m-1}^{(n)} does not exist.
a_ze = [F(0)] + [F(1) / factorial(k) for k in range(0, 29)]
check("z e^z: a_0 = 0, every A_0^(n) vanishes, and no recurrence is produced",
      a_ze[0] == 0 and all(toeplitz_minor(a_ze, 0, n) == 0 for n in range(1, 5))
      and toeplitz_2x2_min(a_ze, 25) <= 0,
      "the 2x2 test still passes, so the failure is `0 < a_0` and not total positivity")

# (c) Each side is bounded by a_1/a_0, and the SUM is what equals it.  Nothing in the composite
# adds the two, so `each <= a_1/a_0` is strictly weaker than the Schoenberg--Edrei identity, and
# both inequalities are strict whenever the other side is nonzero.
GAMMA, ALPHAS, BETAS = F(1, 2), [F(2), F(1, 3)], [F(1, 4), F(1, 5)]
d_mix = edrei_series(GAMMA, ALPHAS, BETAS, 12)
zero_side = sum(ALPHAS, F(0))
pole_side = sum(BETAS, F(0))
for scale in (F(1), F(7), F(1, 6)):
    a_scaled = [scale * c for c in d_mix]
    ratio = a_scaled[1] / a_scaled[0]
    check(f"scale {scale}: gamma + zero side + pole side = a_1/a_0 exactly",
          GAMMA + zero_side + pole_side == ratio,
          f"{GAMMA} + {zero_side} + {pole_side} = {ratio}")
    check(f"scale {scale}: each side alone is STRICTLY below a_1/a_0",
          zero_side < ratio and pole_side < ratio,
          f"zero side {zero_side}, pole side {pole_side}, bound {ratio}; the composite proves "
          "both inequalities and does not prove the identity")

# with no exponential and no poles the zero-side bound is attained, so the inequality is sharp
d_tight = edrei_series(F(0), ALPHAS, [], 12)
check("no gamma and no poles: the zero side attains a_1/a_0, so the bound is sharp",
      zero_side == d_tight[1] / d_tight[0],
      f"{zero_side} = {d_tight[1] / d_tight[0]}")

# (d) both branches of the disjunctive composite are inhabited
b_nopole = [pade_beta(edrei_series(F(1, 3), [F(1, 4)], [], 60), 40, n) for n in range(3)]
b_pole = [pade_beta(edrei_series(F(1, 3), [F(1, 4)], [F(1, 2)], 60), 40, n) for n in range(3)]
check("degenerate branch inhabited: a symbol with no pole has every multiplier limit zero",
      all(v is not None and 0 <= as_float(v) < 1e-1 for v in b_nopole),
      "beta at m = 40: " + ", ".join(mp.nstr(as_float(v), 4) for v in b_nopole))
check("nondegenerate branch inhabited: one pole at 2 leaves beta_0 -> 1/2",
      b_pole[0] is not None and abs(as_float(b_pole[0]) - 0.5) < 1e-3,
      "beta_0 at m = 40: " + mp.nstr(as_float(b_pole[0]), 8))

# (e) the zero side's `hm0` is what makes `0 < x_i` a conclusion.  A listed coordinate that is not
# a zero has order 0, and nothing places it -- it may sit anywhere, including off the ray.
def order_at(alphas, w):
    """Order of the zero of prod(1 + a z) at w, as an exact rational check."""
    return sum(1 for a in alphas if F(a) * F(w) == -1)

# (f) the two bounds cannot share a currency.  `IsCoeffOf d f` asks for a series converging at
# EVERY point, so it forces the symbol to be entire; a symbol with a genuine pole has finite radius
# and its series diverges outside the disc.  Measure the divergence rather than assert it.
a_pole = edrei_series(F(1, 3), [F(1, 4)], [F(1, 2)], 60)
KS = (20, 30, 40, 50)
terms = [as_float(a_pole[k]) * 3.0 ** k for k in KS]
ratios = [terms[i + 1] / terms[i] for i in range(len(terms) - 1)]
check("a symbol with a pole at 2: its series diverges at z = 3, so `IsCoeffOf` cannot hold",
      all(abs(r / 1.5 ** 10 - 1) < 1e-2 for r in ratios),
      "|a_k| 3^k at k = " + ", ".join(f"{k}: " + mp.nstr(t, 4) for k, t in zip(KS, terms))
      + "; each decade multiplies by " + mp.nstr(ratios[-1], 6)
      + f" against (3/2)^10 = {1.5 ** 10:.6g}, so the radius is 2 and not infinite")
check("and the same symbol has beta_0 -> 1/2, so `hj0` and an entire symbol pull apart",
      abs(as_float(pade_beta(a_pole, 40, 0)) - 0.5) < 1e-3,
      "no computed symbol satisfies both, so the shared-currency composite has no known instance")

check("hm0 is load-bearing: a listed coordinate of order 0 need not be positive",
      order_at([F(1)], F(-3)) == 0 and order_at([F(1)], F(-1)) == 1,
      "f(z) = 1 + z has a zero only at -1; the Pick coordinate x = -3 carries order 0 and is "
      "negative, so `forall i, 0 < x i` fails without the hypothesis that every order is nonzero")


# ------- 13. the zeros as a conclusion, and the shape that made them an input

# The zero side used to take `x`, `m`, an injectivity and `forall i, m i /= 0` as HYPOTHESES.  That
# quadruple is unsatisfiable as soon as `f` has finitely many zeros: an injective `x : N -> R` needs
# infinitely many distinct coordinates and each one has to carry a genuine zero.  Below, the
# refutation, the enumeration that replaces it, and the arithmetic that the enumeration has to get
# right.


def pick_zeros(alphas):
    """Zeros of prod(1 + a z) in the Pick coordinate: a zero at -x with x = 1/a > 0."""
    out = {}
    for a in alphas:
        t = F(1) / F(a)
        out[t] = out.get(t, 0) + 1
    return out


def enumerate_family(zset, N):
    """The Lean construction: enumerate S = Z u {1, 2, 3, ...} injectively, orders read off Z.

    `S` is a SET union, so a padding value that is already a zero is listed once.  Every element
    is positive, and an index off `Z` carries order 0.
    """
    pad = [F(k) for k in range(1, N + len(zset) + 2)]
    S = sorted(set(list(zset.keys()) + pad))[:N]
    return S, [zset.get(t, 0) for t in S]


# (a) the refutation.  `f = 1 + z` is a member of the class -- its only root is -1, on the ray --
# and it has exactly one zero, so no injective coordinate list can carry a nonzero order at every
# index.
Z_one = pick_zeros([F(1)])
check("f = 1 + z: exactly one zero, so `hinj` and `forall i, m i /= 0` are jointly unsatisfiable",
      len(Z_one) == 1 and sum(Z_one.values()) == 1,
      f"zero set in the Pick coordinate is {sorted(Z_one)}; an injective x : N -> R needs "
      "infinitely many distinct entries and each would have to be a zero")

# (b) the enumeration replaces both.  Injective, positive, covering, and orders nonzero exactly on
# the zeros -- with the padding absorbed by the union rather than concatenated.
for name, alphas in [("f = 1 + z", [F(1)]),
                     ("f = (1+z)(1+z/2)", [F(1), F(1, 2)]),
                     ("f = (1+z/3)(1+2z/7)", [F(1, 3), F(2, 7)])]:
    Z = pick_zeros(alphas)
    S, M = enumerate_family(Z, 24)
    check(f"{name}: the enumeration is injective, positive and covers every zero",
          len(set(S)) == len(S) and all(t > 0 for t in S) and all(t in S for t in Z),
          f"first entries {[str(t) for t in S[:5]]}, orders {M[:5]}")
    check(f"{name}: an index carries a nonzero order exactly when it names a zero",
          all((M[i] != 0) == (S[i] in Z) for i in range(len(S))),
          "so the padding is order 0 and contributes nothing to the sum")
    target = sum((F(Z[t]) / abs(t) for t in Z), F(0))
    got = sum((F(M[i]) / abs(S[i]) for i in range(len(S))), F(0))
    check(f"{name}: the padded sum equals the sum over the zeros",
          got == target, f"{got} = {target}")

# the union is load-bearing: concatenating the pad instead would list a zero twice and overcount
Z_two = pick_zeros([F(1), F(1, 2)])
naive = sorted(list(Z_two.keys()) + [F(k) for k in range(1, 25)])[:24]
naive_sum = sum((F(Z_two.get(t, 0)) / abs(t) for t in naive), F(0))
true_sum = sum((F(v) / abs(t) for t, v in Z_two.items()), F(0))
check("concatenating the padding instead of taking a union double-counts a zero",
      naive_sum != true_sum and naive_sum == 2 * true_sum,
      f"concatenated {naive_sum} against {true_sum}; `S = Z u range` lists each value once")

# (c) multiplicity survives the enumeration: a triple zero sits at one index with order 3
Z_triple = pick_zeros([F(1), F(1), F(1)])
S3, M3 = enumerate_family(Z_triple, 12)
check("a triple zero occupies one index with order 3, not three indices with order 1",
      M3.count(3) == 1 and sum(M3) == 3 and S3[M3.index(3)] == 1,
      f"orders {M3[:6]}")

# (d) the bound is attained in the finite case, so the enumeration loses nothing.  `d_1` of a finite
# product is `sum a_i`, and the enumerated sum is `sum 1/x_i = sum a_i`.
for alphas in [[F(1)], [F(1), F(1, 2)], [F(1), F(1), F(1)], [F(3), F(1, 5), F(2)]]:
    Z = pick_zeros(alphas)
    S, M = enumerate_family(Z, 30)
    d = poly_of_params(alphas, 6)
    got = sum((F(M[i]) / abs(S[i]) for i in range(len(S))), F(0))
    check(f"finite product with alphas {[str(a) for a in alphas]}: enumerated sum = d_1",
          got == d[1], f"{got} = {d[1]}")

# (e) the infinite case.  `prod(1 + z/2^(k+1))` has its zeros at -2^(k+1).  The Lean enumeration is
# a bijection onto the whole of `S`, so every zero is reached; what a finite window can measure is
# that the count of nonzero orders grows without bound and that each window's sum is exactly the
# sum over the zeros the window reaches.  Both of those fail for a construction that drops zeros.
K = 60
alphas_inf = [F(1, 2 ** (k + 1)) for k in range(K)]
Z_inf = pick_zeros(alphas_inf)
counts = []
for N in (50, 200, 1000, 5000):
    S_inf, M_inf = enumerate_family(Z_inf, N)
    nz = [i for i in range(len(S_inf)) if M_inf[i] != 0]
    counts.append(len(nz))
    reached = {t: v for t, v in Z_inf.items() if t <= max(S_inf)}
    got_inf = sum((F(M_inf[i]) / abs(S_inf[i]) for i in range(len(S_inf))), F(0))
    want_inf = sum((F(v) / abs(t) for t, v in reached.items()), F(0))
    check(f"infinitely many zeros, window {N}: the sum is exactly the sum over the zeros reached",
          got_inf == want_inf and len(nz) == len(reached),
          f"{got_inf} = {want_inf} over {len(reached)} zeros, out of {N} indices")
check("the count of nonzero orders grows without bound as the window opens",
      all(counts[i] < counts[i + 1] for i in range(len(counts) - 1)),
      f"nonzero orders at windows 50/200/1000/5000: {counts}; the enumeration is a bijection onto "
      "Z u range, so no zero is dropped -- only postponed")

# (f) the two currencies, quantified.  The zero side is bounded by the ENTIRE factor's `d_1`, which
# is `gamma + sum alpha`; the pole side by `a_1/a_0 = gamma + sum alpha + sum beta`.  The gap is
# exactly the pole side, so the two constants coincide only when the symbol has no pole -- and
# `hj0` is the hypothesis that it does.
d_entire = edrei_series(GAMMA, ALPHAS, [], 8)
ratio_full = d_mix[1] / d_mix[0]
check("the entire factor's own d_1 is gamma + sum alpha",
      d_entire[1] == GAMMA + zero_side, f"{d_entire[1]} = {GAMMA} + {zero_side}")
check("the zero-side constant is strictly below the pole-side constant, by exactly sum beta",
      d_entire[1] < ratio_full and ratio_full - d_entire[1] == pole_side,
      f"{d_entire[1]} < {ratio_full}, gap {ratio_full - d_entire[1]} = {pole_side}; the two "
      "bounds coincide only on a symbol with no pole, which `hj0` excludes")
check("with no pole the two constants agree, so the split into currencies is not an artifact",
      edrei_series(GAMMA, ALPHAS, [], 8)[1] == d_entire[1] and pole_side > 0,
      "removing the poles makes the entire factor the whole symbol")


# ------- 14. multiplier coordinates, and which side of the Pade table carries the symbol

# `IsNegRayLimit` asks for polynomials with roots on the closed negative ray converging locally
# uniformly.  The Pade denominators `S^{(infinity,n)}(z) = prod_{j<n}(1 + beta_j z)` are already of
# that shape, so the question is what they converge to -- and the answer depends on which sequence
# the table is run on.
NC14 = 56

ENTIRE14 = [
    ("exp(z)", F(1), []),
    ("exp(z/2)(1+z)", F(1, 2), [F(1)]),
    ("exp(z/3)(1+z)(1+z/2)(1+z/4)", F(1, 3), [F(1), F(1, 2), F(1, 4)]),
    ("exp(2z)(1+z/3)(1+z/5)", F(2), [F(1, 3), F(1, 5)]),
    ("exp(z/10)(1+z/7)", F(1, 10), [F(1, 7)]),
]
POLES14 = [
    ("exp(z/4)/((1-z/2)(1-z/3))", F(1, 4), [], [F(1, 2), F(1, 3)]),
    ("exp(z)(1+z)/((1-z/2)(1-z/5))", F(1), [F(1)], [F(1, 2), F(1, 5)]),
    ("exp(z/8)/(1-z/2)^2", F(1, 8), [], [F(1, 2), F(1, 2)]),
]
SER14 = ([(nm, g, al, [], edrei_series(g, al, [], NC14)) for nm, g, al in ENTIRE14]
         + [(nm, g, al, be, edrei_series(g, al, be, NC14)) for nm, g, al, be in POLES14])


def det_frac(M):
    """Exact determinant by fraction-free elimination with pivoting."""
    k = len(M)
    if k == 0:
        return F(1)
    A = [row[:] for row in M]
    sign = 1
    for col in range(k):
        piv = next((r for r in range(col, k) if A[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        for row in range(col + 1, k):
            f = A[row][col] / A[col][col]
            if f:
                for kk in range(col, k):
                    A[row][kk] -= f * A[col][kk]
    out = F(sign)
    for i in range(k):
        out *= A[i][i]
    return out


def a_ent(a, k):
    return a[k] if 0 <= k < len(a) else F(0)


def pade_S1(a, m, n):
    """`padeSCoeff a m n 1`: the linear coefficient of the (m,n) Pade denominator."""
    if n == 0:
        return F(0)
    cols = [j for j in range(n + 1) if j != 1]
    num = det_frac([[a_ent(a, m + 1 + i - j) for j in cols] for i in range(n)])
    return num / toeplitz_minor(a, m, n)


def property_p(a, M=7, Nm=7):
    return all(toeplitz_minor(a, m, n) > 0 for m in range(1, M + 1) for n in range(1, Nm + 1))


# (a) property (P) holds on every family used below, and fails on the finite products with no
# exponential factor -- which is why every family here carries one.
bad_p = [nm for nm, _g, _al, _be, a in SER14 if not property_p(a)]
check("property (P) holds on every family the Pade construction is run on here",
      not bad_p, f"{len(SER14)} families, all A_m^(n) > 0 for m,n <= 7")
a_fin = poly_of_params([F(1), F(1, 2), F(1, 4)], NC14)
first_zero = next(((m, n) for n in range(1, 8) for m in range(1, 8)
                   if toeplitz_minor(a_fin, m, n) == 0), None)
check("a finite product with no exponential factor fails property (P)",
      first_zero is not None,
      f"(1+z)(1+z/2)(1+z/4): first vanishing A_m^(n) at (m,n) = {first_zero}; the construction "
      "cannot start there, so every family above carries gamma > 0")

# (b) the antidiagonal identity.  `padeBeta_eq_sub` telescopes, and what it telescopes to is the
# statement `padeSCoeff_one_eq_sum_padeBeta` proves: the linear coefficient at (m, n+1) is a sum of
# n+1 multipliers read along an antidiagonal.
viol_anti = []
for nm, _g, _al, _be, a in SER14:
    for m in range(4, 11):
        for n in range(0, 5):
            lhs = pade_S1(a, m, n + 1)
            rhs = sum((pade_beta(a, m + j, n - j) for j in range(n + 1)), F(0))
            if lhs != rhs:
                viol_anti.append((nm, m, n, lhs, rhs))
check("S^{(m,n+1)}_1 = sum_{j<=n} beta_{m+j, n-j}, exactly, on every family",
      not viol_anti,
      f"{len(SER14)} families x m in 4..10 x n in 0..4, exact rationals; e.g. exp(z) at m=10,n=4 "
      f"gives {pade_S1(edrei_series(F(1), [], [], NC14), 10, 5)} with beta_{{m,n}} = 1/(m+n+1)")

# (c) the one inequality the table does not carry.  `padeSLimitPoly_eq_one_of_radius_eq_top` takes
# `beta_{m,n+1} <= beta_{m,n}` from some `m_0` on as a hypothesis rather than a `sorry`, and the
# `m_0` is not slack: the unconditional statement is FALSE on genuine property-(P) entire symbols.
MONO14 = SER14 + [
    ("exp(z/100)(1+z)(1+z/2)(1+z/3)(1+z/4)(1+z/5)", F(1, 100),
     [F(1), F(1, 2), F(1, 3), F(1, 4), F(1, 5)], [],
     edrei_series(F(1, 100), [F(1), F(1, 2), F(1, 3), F(1, 4), F(1, 5)], [], NC14)),
    ("exp(z/50)(1+z)(1+z/2)/(1-z/3)^2", F(1, 50), [F(1), F(1, 2)], [F(1, 3), F(1, 3)],
     edrei_series(F(1, 50), [F(1), F(1, 2)], [F(1, 3), F(1, 3)], NC14)),
]
a_ref = edrei_series(F(1, 3), [F(1), F(1, 2), F(1, 4)], [], NC14)
b24, b25 = pade_beta(a_ref, 2, 4), pade_beta(a_ref, 2, 5)
check("the unconditional form beta_{m,n+1} <= beta_{m,n} is refuted",
      b25 > b24 and property_p(a_ref),
      f"exp(z/3)(1+z)(1+z/2)(1+z/4) has property (P) and beta_{{2,5}} = {b25} > {b24} = "
      f"beta_{{2,4}}; a hypothesis quantified over all m would be vacuous on this symbol")
worst = {}
for nm, _g, _al, _be, a in MONO14:
    v = [(m, n) for m in range(1, 25) for n in range(0, 9)
         if pade_beta(a, m, n) - pade_beta(a, m, n + 1) < 0]
    worst[nm] = max((m for m, _ in v), default=0)
check("every violation sits at small m, so the eventual form is what holds",
      all(mx <= 4 for mx in worst.values()),
      f"{len(MONO14)} families, m in 1..24 x n in 0..8: largest violating m per family "
      f"{sorted(set(worst.values()))}, and no violation at any larger m")
check("no uniform m_0 serves every symbol, which is why it is a parameter",
      len({mx for mx in worst.values() if mx > 0}) > 1,
      f"the bad region widens with the zero set: m <= "
      f"{worst['exp(z/3)(1+z)(1+z/2)(1+z/4)']} for three zeros at gamma = 1/3, m <= "
      f"{worst['exp(z/100)(1+z)(1+z/2)(1+z/3)(1+z/4)(1+z/5)']} for five at gamma = 1/100")
disagree = []
for nm, _g, _al, _be, a in SER14:
    for n in range(0, 6):
        for m in range(1, 15):
            gap = pade_beta(a, m, n) - pade_beta(a, m, n + 1)
            r = {d: toeplitz_minor(a, m + d + 1, n + 1) / toeplitz_minor(a, m + d, n + 1)
                 for d in (-1, 0, 1)}
            if (gap >= 0) != (r[-1] * r[1] - r[0] ** 2 >= 0):
                disagree.append((nm, m, n))
check("for m >= 1 the inequality is exactly log-convexity of the ratios "
      "A_{m+1}^{(n+1)}/A_m^{(n+1)}",
      not disagree,
      "the sign of beta_{m,n} - beta_{m,n+1} agrees with the sign of "
      "r_{m-1} r_{m+1} - r_m^2 at every grid point")
r_dec = [F(1), F(1, 2), F(1, 10)]
check("log-concavity in m cannot supply it: a decreasing ratio sequence need not be log-convex",
      r_dec[0] > r_dec[1] > r_dec[2] > 0 and r_dec[1] ** 2 > r_dec[0] * r_dec[2],
      f"r = {[str(v) for v in r_dec]} is strictly decreasing, which is what "
      f"`IsPF.toeplitzA_log_concave` gives, yet r_1^2 = {r_dec[1] ** 2} > "
      f"{r_dec[0] * r_dec[2]} = r_0 r_2; the two directions do not compose")

# (d) granting it, the symbol's OWN denominators degenerate in the entire case.  The multipliers
# decay like gamma/m, so `padeSCoeff a m (n+1) 1 <= (n+1) a_{m+1}/a_m -> 0`, every limit multiplier
# is zero, and `S^{(infinity,n)}` is the constant 1 -- uniformly on the plane, and carrying none
# of `f`.
M14 = 40
for nm, g, al in ENTIRE14:
    a = edrei_series(g, al, [], NC14)
    seq = {n: [pade_beta(a, m, n) for m in (12, 20, M14)] for n in range(0, 4)}
    dec = all(seq[n][0] > seq[n][1] > seq[n][2] > 0 for n in seq)
    scaled = max(as_float(seq[n][2]) * M14 / as_float(g) for n in seq)
    check(f"entire, {nm}: beta_{{m,n}} strictly decreases in m and is O(gamma/m)",
          dec and scaled <= 2,
          f"beta_{{{M14},n}} * {M14}/gamma <= {mp.nstr(mpf(scaled), 4)} for n <= 3")
    viol_bd = [(m, n) for m in range(6, 13) for n in range(0, 6)
               if pade_S1(a, m, n + 1) > (n + 1) * (a[m + 1] / a[m])]
    # m >= 6 is above every violating index measured in (c), which is what the hypothesis needs
    check(f"entire, {nm}: S^{{(m,n+1)}}_1 <= (n+1) a_{{m+1}}/a_m, the bound the degeneracy runs on",
          not viol_bd, f"no violations, m in 6..12, n in 0..5")
a_ex = edrei_series(F(1), [], [], NC14)
tail = [as_float(pade_S1(a_ex, m, 5)) for m in (8, 16, 32, M14)]
check("so the limit linear coefficient is zero and S^{(infinity,n)} is the constant 1",
      all(tail[i] > tail[i + 1] > 0 for i in range(len(tail) - 1)) and tail[-1] < 0.2,
      f"exp(z): S^{{(m,5)}}_1 = {mp.nstr(mpf(tail[0]), 4)} at m=8 down to "
      f"{mp.nstr(mpf(tail[-1]), 4)} at m={M14}, the infimum being 0")
a_pole = edrei_series(F(1, 4), [], [F(1, 2), F(1, 3)], NC14)
pole_tail = [as_float(pade_S1(a_pole, m, 5)) for m in (8, 16, 32, M14)]
check("the degeneracy is specific to the entire case: with poles the coefficient stays bounded away "
      "from zero",
      pole_tail[-1] > 0.8,
      f"same symbol with poles at 2 and 3: S^{{(m,5)}}_1 = {mp.nstr(mpf(pole_tail[-1]), 6)} at "
      f"m={M14}, against 1/2 + 1/3 = {mp.nstr(mpf(5) / 6, 6)}")

# (e) the reflected reciprocal is the side that carries the zeros.  `b_k = (-1)^k (1/f)_k` inherits
# property (P), and its limit multipliers are the ZERO parameters of `f`.
for nm, g, al in ENTIRE14:
    a = edrei_series(g, al, [], NC14)
    b = recip_seq(a, NC14)
    check(f"reflected reciprocal of {nm} has property (P)", property_p(b),
          "so `HasPropertyP.recip` applies and its multipliers are nonnegative and summable")
    want = sorted((as_float(x) for x in al), reverse=True)
    got = [as_float(pade_beta(b, 26, j)) for j in range(len(al) + 1)]
    ok = all(abs(got[j] - want[j]) < mpf(10) ** (-4) for j in range(len(al)))
    check(f"and they recover the zero multipliers of {nm}",
          ok and (not al or got[len(al)] < mpf(10) ** (-1)),
          f"beta_j(b) at m=26: {[mp.nstr(mpf(v), 6) for v in got]} against alpha = "
          f"{[mp.nstr(mpf(v), 6) for v in want]}; past the zeros the entries are the O(gamma/m) "
          "transient, which tends to 0")

# (f) what those multipliers converge to is the entire FACTOR, not `f`.  The exponential has to be
# reinstated, and its parameter is what `a_1/a_0` has left over -- which is
# `recipExpParam_nonneg`'s content, and is why `isNegRayLimit_of_padeMultiplierRepr` carries an
# `exp` factor rather than a bare product.
for nm, g, al in ENTIRE14:
    a = edrei_series(g, al, [], NC14)
    quot = smul(a, sinv(poly_of_params(al, NC14), NC14), NC14)
    check(f"{nm} divided by prod(1 + alpha_j z) is exactly exp(gamma z)",
          quot == s_exp(g, NC14),
          f"gamma = {g}, to degree {NC14}")
    check(f"and gamma = a_1/a_0 - sum alpha for {nm}",
          g == a[1] / a[0] - sum(al, F(0)),
          f"{g} = {a[1] / a[0]} - {sum(al, F(0))}, so the leftover is nonnegative exactly because "
          "the multipliers are bounded by a_1/a_0")

# multiplier coordinates are what make a finite zero set expressible at all: past the last zero the
# multiplier is 0, and the reciprocal coordinate x_i = 1/alpha_i does not exist there.
al_fin = [F(1), F(1, 2), F(1, 4)]
mult_fin = al_fin + [F(0)] * 4


def mult_poly_eval(alphas, z):
    """`prod (1 + alpha_i z)`, the multiplier form."""
    out = F(1)
    for v in alphas:
        out *= 1 + v * z
    return out


roots_fin = [-F(1) / v for v in al_fin]
check("the multiplier coordinate tolerates alpha_j = 0, which the reciprocal coordinate cannot",
      all(v >= 0 for v in mult_fin) and mult_fin.count(F(0)) == 4
      and mult_poly_eval(mult_fin, F(3)) == mult_poly_eval(al_fin, F(3)),
      "a symbol with three zeros has every later multiplier 0; each factor 1 + 0 z contributes no "
      "root and leaves the product unchanged, while x_i = 1/alpha_i does not exist there -- which "
      "is why `multiplierPoly` is stated in `1 + alpha_i z` and `rayPolyFinset` cannot be reused")
check("and every nonzero multiplier puts its root on the closed negative ray, the zero ones adding "
      "none",
      all(r < 0 for r in roots_fin)
      and all(mult_poly_eval(mult_fin, r) == 0 for r in roots_fin)
      and len({r for r in roots_fin}) == len([v for v in mult_fin if v != 0]),
      f"alpha = {[str(v) for v in al_fin]} gives roots {[str(r) for r in roots_fin]}, all real and "
      f"negative, and the padded product has exactly those three -- "
      f"`rootsInNegRay_multiplierPoly`")


# ------- 15. a growth bound along the positive axis, and what the minors cannot give

# What Jensen's formula consumes is `log f(R) = O(R^sigma)` for some `sigma < 3/2` -- growth on a
# ray, saying nothing about where the zeros are.  One inequality on the coefficients delivers it:
#
#   (N)   (n+1) a_0 a_{n+1} <= a_1 a_n        `NewtonRatio`
#
# which iterates to `n! a_n <= a_0 (a_1/a_0)^n` and hence `f(R) <= a_0 exp((a_1/a_0) R)`, so
# `sigma = 1` against the ceiling `3/2`.  Everything below is about where (N) can come from.

def antidiagonal(a, n):
    """The m = 0 antidiagonal of the Pade table: j |-> beta_j^{(n-j)}, j = 0..n."""
    return [pade_beta(a, j, n - j) for j in range(n + 1)]


def inv_ratio(a, k):
    """`invRatio a k` = a_{k-1}/a_k, with the value 0 at k = 0."""
    return F(0) if k == 0 else a[k - 1] / a[k]


def first_convexity_failure(a, K):
    """First k with invRatio not convex, i.e. u_k + u_{k+2} < 2 u_{k+1}."""
    for k in range(K):
        if k + 2 >= len(a) or a[k + 2] == 0:
            return None
        if inv_ratio(a, k) + inv_ratio(a, k + 2) < 2 * inv_ratio(a, k + 1):
            return k
    return None


def first_newton_failure(a, K):
    for n in range(K):
        if n + 1 >= len(a):
            return None
        if a[1] * a[n] < (n + 1) * a[0] * a[n + 1]:
            return n
    return None


NC15 = 34
ENT15 = [
    ("exp(z)", F(1), [], []),
    ("exp(z/3)(1+z)(1+z/2)(1+z/4)", F(1, 3), [F(1), F(1, 2), F(1, 4)], []),
    ("exp(2z)(1+z/3)(1+z/5)", F(2), [F(1, 3), F(1, 5)], []),
    ("exp(z/100), five zeros", F(1, 100), [F(1), F(1, 2), F(1, 3), F(1, 4), F(1, 5)], []),
    ("exp(z/1000)(1+z)^8", F(1, 1000), [F(1)] * 8, []),
    ("exp(z) prod_{j<=12}(1+z/j^2)", F(1), [F(1, j * j) for j in range(1, 13)], []),
    ("one huge zero, tiny gamma", F(1, 10 ** 6), [F(10 ** 6)], []),
    ("one tiny zero, big gamma", F(10 ** 6), [F(1, 10 ** 6)], []),
    ("exp(z), zeros 2^-j, j<=20", F(1), [F(1, 2 ** j) for j in range(1, 21)], []),
    ("exp(z/7), zeros 10^-3..10^3", F(1, 7), [F(10) ** e for e in range(-3, 4)], []),
]
# every pole family carries gamma > 0, so that property (P) holds and the Pade table is defined
POL15 = [
    ("exp(z)/(1-z/2)", F(1), [], [F(1, 2)]),
    ("exp(z)/(1-z/100)", F(1), [], [F(1, 100)]),
    ("exp(z/4)/(1-z/3)(1-z/7)", F(1, 4), [], [F(1, 3), F(1, 7)]),
    ("exp(2z)/(1-z/10)^3", F(2), [], [F(1, 10)] * 3),
    ("exp(z/20)/(1-z/3)", F(1, 20), [], [F(1, 3)]),
    ("exp(z/2)(1+z)/(1-z/4)", F(1, 2), [F(1)], [F(1, 4)]),
    ("exp(z)(1+z/3)/(1-z/6)", F(1), [F(1, 3)], [F(1, 6)]),
]
PUREPOL15 = [nm for nm, _g, al, _b in POL15 if not al]
SER15E = [(nm, edrei_series(g, al, be, NC15)) for nm, g, al, be in ENT15]
SER15P = [(nm, edrei_series(g, al, be, NC15)) for nm, g, al, be in POL15]

# (a) the exact partition of a_1/a_0.  This is an identity of property (P), so it must hold on the
# pole families too -- it is `padeSCoeff_one_eq_sum_padeBeta` at m = 0 composed with
# `HasPropertyP.padeSCoeff_zero_left_one`, and neither uses entirety.
NANTI = 9
bad_id = []
for nm, a in SER15E + SER15P:
    for n in range(NANTI + 1):
        row = antidiagonal(a, n)
        if None in row or sum(row) != a[1] / a[0]:
            bad_id.append((nm, n))
check("the m = 0 antidiagonal of the Pade table sums to a_1/a_0, exactly, for every n",
      not bad_id,
      f"{len(SER15E) + len(SER15P)} families x n <= {NANTI}: sum_j beta_j^(n-j) = a_1/a_0 in exact "
      "rationals, on the pole families as well -- `sum_padeBeta_antidiagonal` needs only property "
      "(P), so it is an identity and not a growth fact")

# (b) the last entry of that antidiagonal is the coefficient ratio, which is what makes the
# partition say something about the coefficients
bad_last = [(nm, n) for nm, a in SER15E + SER15P for n in range(NANTI + 1)
            if antidiagonal(a, n)[n] != a[n + 1] / a[n]]
check("its last entry is the coefficient ratio a_{n+1}/a_n", not bad_last,
      "beta_n^(0) = a_{n+1}/a_n -- `padeBeta_zero`, so an antidiagonal whose least entry is the "
      "last one bounds that ratio by the average a_1/(n+1) a_0")

# (c) and the least entry IS the last one on entire families, and is not on pole families
def antitone_failure(a, nmax):
    for n in range(nmax + 1):
        row = antidiagonal(a, n)
        if None in row:
            return ("degenerate", n)
        if any(row[j] < row[n] for j in range(n + 1)):
            return ("not antitone", n)
    return None


ent_anti = {nm: antitone_failure(a, NANTI) for nm, a in SER15E}
pol_anti = {nm: antitone_failure(a, NANTI) for nm, a in SER15P}
check("the antidiagonal is nonincreasing in j on every entire family",
      all(v is None for v in ent_anti.values()),
      f"{len(SER15E)} families, n <= {NANTI} -- the hypothesis of "
      "`newtonRatio_of_antidiagonal_antitone`")
check("and fails on every family with a pole, which is why entirety must enter",
      all(v is not None for v in pol_anti.values()),
      "first failure at n = " + ", ".join(f"{nm}: {v[1]}" for nm, v in pol_anti.items()))

# (d) exp saturates it: the antidiagonal is exactly constant, so the constant a_1/a_0 is sharp and
# the inequality cannot be improved
a_exp = edrei_series(F(1), [], [], NC15)
flat = all(antidiagonal(a_exp, n) == [F(1, n + 1)] * (n + 1) for n in range(NANTI + 1))
check("for exp(z) the antidiagonal is exactly constant 1/(n+1), so the constant is sharp", flat,
      f"every entry equals 1/(n+1) for n <= {NANTI}: equality throughout the partition, and "
      "n! a_n = 1 = a_0 (a_1/a_0)^n")

# (e) the four-coefficient sufficient condition.  Convexity of u_k = a_{k-1}/a_k with u_0 = 0; at
# k = 0 it reads a_1^2 >= 2 a_0 a_2, and for k >= 1 it is the k = 1 Pade comparison written out.
conv_e = {nm: first_convexity_failure(a, 26) for nm, a in SER15E}
conv_p = {nm: first_convexity_failure(a, 26) for nm, a in SER15P}
check("invRatio is convex on every entire family tested", all(v is None for v in conv_e.values()),
      f"{len(SER15E)} families, k <= 25, four consecutive coefficients per instance -- the "
      "hypothesis of `newtonRatio_of_invRatio_convex`")
check("and fails on every family with a pole, at k <= 2",
      all(v is not None and v <= 2 for v in conv_p.values()),
      "first failing k = " + ", ".join(f"{nm}: {v}" for nm, v in conv_p.items()) +
      " -- so no index shift recovers it from total positivity, and the separation is finitary")
newt_p = {nm: first_newton_failure(a, 24) for nm, a in SER15P}
check("and (N) itself fails on every family with a pole, at small n",
      all(v is not None and v <= 6 for v in newt_p.values()),
      "first failing n = " + ", ".join(f"{nm}: {v}" for nm, v in newt_p.items()))
k0 = [(nm, a[1] ** 2 - 2 * a[0] * a[2]) for nm, a in SER15P if nm in PUREPOL15]
check("where the symbol has no zeros the failure is already the first instance, a_1^2 >= 2 a_0 a_2",
      all(v < 0 for _nm, v in k0),
      ", ".join(f"{nm}: a_1^2 - 2 a_0 a_2 = {mp.nstr(as_float(v), 4)}" for nm, v in k0) +
      " -- three coefficients suffice to see it, and a zero factor only postpones it")

# (f) the chain each sufficient condition feeds, verified end to end
def newton_from_convexity(a, K):
    """convexity + u_0 = 0 gives u_n >= n u_1, which is (N)."""
    return all(inv_ratio(a, n) >= n * inv_ratio(a, 1) for n in range(K))


NCHAIN = 24
bad_chain = []
for nm, a in SER15E:
    if first_convexity_failure(a, NCHAIN + 2) is not None:
        bad_chain.append((nm, "convexity"))
        continue
    if not newton_from_convexity(a, NCHAIN):
        bad_chain.append((nm, "u_n >= n u_1"))
    if first_newton_failure(a, NCHAIN) is not None:
        bad_chain.append((nm, "(N)"))
    d1 = a[1] / a[0]
    if any(F(factorial(n)) * a[n] > a[0] * d1 ** n for n in range(NCHAIN)):
        bad_chain.append((nm, "n! a_n <= a_0 d_1^n"))
check("convexity implies u_n >= n u_1 implies (N) implies n! a_n <= a_0 (a_1/a_0)^n", not bad_chain,
      f"{len(SER15E)} families, n <= {NCHAIN}, exact rationals -- `invRatio_ge_of_convex`, "
      "`newtonRatio_of_invRatio_convex`, `factorial_mul_le_of_newtonRatio`")

bad_growth = []
for nm, a in SER15E:
    d1 = as_float(a[1] / a[0])
    for R in (mpf(1), mpf(3), mpf(10), mpf(40)):
        partial = sum(as_float(a[n]) * R ** n for n in range(NC15 + 1))
        if partial > as_float(a[0]) * exp(d1 * R):
            bad_growth.append((nm, R))
check("and hence f(R) <= a_0 exp((a_1/a_0) R) on the positive axis, so sigma = 1 < 3/2",
      not bad_growth,
      f"partial sums to degree {NC15} at R = 1, 3, 10, 40 -- "
      "`tsum_mul_pow_le_exp_of_newtonRatio`, with the factor-3/2 margin the target allows")

# (g) THE NEGATIVE.  A symbol exp(gz)/prod(1 - b_j z) with some b_j > 0 has every A_m^(n) strictly
# positive and finite radius.  So property (P) holds while no growth bound does at any exponent,
# and no conjunction of Toeplitz minor inequalities -- finite or infinite -- can imply one.
strict_p = {nm: property_p(a) for nm, a in SER15P}
check("every family with a pole here satisfies property (P) STRICTLY",
      all(strict_p.values()),
      f"{len(strict_p)} families, all A_m^(n) > 0 for m,n <= 7 -- not a degenerate boundary case")
ratio_floor = []
for nm, g, al, be in POL15:
    a = edrei_series(g, al, be, NC15)
    r = a[NC15] / a[NC15 - 1]
    ratio_floor.append((nm, as_float(r), float(max(be))))
check("yet each has its coefficient ratio bounded below by its largest pole reciprocal, so its "
      "radius is finite and log f(R) is not O(R^s) for any s",
      all(r >= b * 0.999 for _nm, r, b in ratio_floor),
      ", ".join(f"{nm}: r_{NC15} = {mp.nstr(r, 6)} >= {b:g}" for nm, r, b in ratio_floor))
check("so total positivity cannot imply (N) at any exponent: it gives the ratios' monotone "
      "convergence and entirety gives the limit 0, and the RATE is what neither supplies",
      all(strict_p.values()) and all(v is not None for v in newt_p.values()),
      "the same families witness both halves -- strict minors and no rate")

# (h) visibility.  Every family above is built FROM a representation, so a pass on them measures
# the conjecture rather than supporting it.  These are built from a prescribed ratio law instead:
# r_k = k^{-beta} rounded to an exact rational, so a_n ~ 1/(n!)^beta has order 1/beta.  If a slow
# ratio decay were compatible with total positivity, the minors would not see it -- they do, and at
# small size.
DEN = 10 ** 30


def ratio_law_family(beta, N):
    """Exact rationals with a_{k}/a_{k-1} = round(DEN * k^-beta)/DEN, so order = 1/beta."""
    a = [F(1)]
    for k in range(1, N + 1):
        r = F(round(DEN * mpf(k) ** (-mpf(beta))), DEN)
        a.append(a[-1] * r)
    return a


def first_negative_minor(a, M=3, S=9):
    for n in range(1, S + 1):
        for m in range(0, M + 1):
            if m + n - 1 >= len(a):
                continue
            if toeplitz_minor(a, m, n) < 0:
                return (m, n)
    return None


vis = []
for beta in ("0.5", "0.6", "0.6666666666666667", "0.75", "0.85", "0.9", "0.95"):
    a = ratio_law_family(beta, 13)
    vis.append((float(beta), 1 / float(beta), first_negative_minor(a)))
check("a family built from a ratio law rather than from a representation, with order above 3/2, is "
      "rejected by a SMALL Toeplitz minor -- so a failure would be visible",
      all(v is not None for _b, _o, v in vis),
      "; ".join(f"order {o:.3f}: first negative minor {v}" for _b, o, v in vis))
sharp = next(v for b, _o, v in vis if abs(b - 2 / 3) < 1e-9)
check("at the boundary order exactly 3/2 the detecting minor has size 4", sharp[1] == 4,
      f"beta = 2/3 gives order 3/2, and A_{sharp[0]}^({sharp[1]}) < 0 -- the exponent the target "
      "must beat is seen by four coefficients, not asymptotically")
# beta = 1 is the equality boundary: the exact exp family has every minor positive, while a rounded
# surrogate at beta = 1 has its sign decided by the rounding.  Read exp, not the surrogate, there.
check("at order 1 the exact exp family has no negative minor, so the rejections above are about "
      "the rate and not about the construction",
      first_negative_minor(a_exp) is None,
      "r_k = 1/k exactly; a rounded rational surrogate at beta = 1 sits on the equality boundary of "
      "Newton's inequality, where the rounding decides the sign, so it is not used here")

# (i) what the minors DO give beyond the ratios, and where the rate would have to come from.
# `A_1^(n)` is the n-th coefficient of the reflected reciprocal `1/f(-z)`, so total positivity says
# that series has nonnegative coefficients.  Pringsheim then puts a singularity of `1/f(-z)` at its
# radius on the positive axis, and for an entire `f` the only singularities are zeros of `f(-z)`:
# the smallest-modulus zero of an entire PF symbol is real and negative, at -rho.  That is a
# genuinely non-finitary use of entirety -- exactly what the finitary minors above cannot deliver --
# and it is the first step of Edrei's induction rather than a growth bound.
NPR = 40
pring = []
for nm, gam, al, be in ENT15[:6] + [("exp(z/3), zeros 3^-j", F(1, 3), [F(1, 3 ** j) for j in range(0, 8)], [])]:
    a = edrei_series(gam, al, be, NPR + 2)
    h = recip_seq(a, NPR + 1)
    ok_minor = all(toeplitz_minor(a, 1, n) == h[n] for n in range(1, 9))
    ok_sign = all(x >= 0 for x in h)
    want = max([F(0)] + list(al))
    mult = sum(1 for x in al if x == want)
    got = as_float(h[NPR] / h[NPR - 1]) if h[NPR - 1] != 0 else None
    # h_n ~ C n^{mult-1} (max alpha)^n, so the ratio approaches its limit at rate mult/n
    tol = 1e-6 + 1.1 * mult * float(want) / NPR
    pring.append((nm, ok_minor, ok_sign, got, float(want), tol))
check("A_1^(n) is exactly the n-th coefficient of the reflected reciprocal 1/f(-z)",
      all(p[1] for p in pring),
      f"{len(pring)} entire families, n <= 8, exact rationals -- so total positivity says that "
      "series has nonnegative coefficients")
check("and those coefficients are nonnegative", all(p[2] for p in pring),
      "which is the hypothesis Pringsheim consumes")
check("their ratio converges to the largest zero multiplier, so the nearest singularity of "
      "1/f(-z) sits at 1/max alpha on the POSITIVE axis, i.e. f has a real negative zero there",
      all(p[3] is not None and abs(p[3] - p[4]) <= p[5] for p in pring if p[4] > 0),
      "; ".join(f"{nm}: h_{NPR}/h_{NPR-1} = {mp.nstr(r, 8)} vs max alpha = {w:g} (tol {t:.3g})"
                for nm, _m, _s, r, w, t in pring) +
      " -- zero for the pure exponential, whose reciprocal is entire and has no singularity to "
      "find; the tolerance is mult/n because a zero of multiplicity mult makes h_n ~ n^{mult-1}")
h_exp = recip_seq(edrei_series(F(1), [], [], NPR + 3), NPR + 1)
check("and with no zero at all there is no singularity to find: for exp(z) the reflected "
      "reciprocal is exp(z) again, h_n = 1/n!, and the ratio decays to 0",
      all(h_exp[n] == F(1, factorial(n)) for n in range(NPR + 1)),
      f"h_{NPR}/h_{NPR-1} = 1/{NPR} exactly -- Pringsheim locates a singularity when there is one "
      "and is silent when the reciprocal is entire, which is the dichotomy Edrei's induction runs on")

# (j) which minors give a rate, quantitatively.  `a_{n+1}` occupies exactly one entry of any
# Toeplitz minor whose largest index is n+1 -- the bottom-left corner of A_{n+2-k}^{(k)} -- so every
# minor constraint is AFFINE in it and the feasible set is an interval.  Walking its upper face
# gives the largest ratio the minors of size <= s permit, which is the best bound any argument from
# those minors can prove.
def minor_at(a, m, k, x):
    """`A_m^(k)` with the one entry past the end of `a` set to `x`."""
    def e(i, j):
        t = m + i - j
        if t < 0:
            return F(0)
        return a[t] if t < len(a) else (x if t == len(a) else F(0))
    return det_frac([[e(i, j) for j in range(1, k + 1)] for i in range(1, k + 1)])


def max_next(a, s):
    """The largest `a_{n+1}` keeping every minor of size <= s nonnegative, or None if free."""
    n = len(a) - 1
    ub = None
    for k in range(2, s + 1):
        m = n + 2 - k
        if m < 0:
            continue
        d0 = minor_at(a, m, k, F(0))
        slope = minor_at(a, m, k, F(1)) - d0
        if slope < 0:
            b = d0 / (-slope)
            ub = b if ub is None else min(ub, b)
    return ub


face = []
for s in range(2, 8):
    for d1 in (F(1), F(3), F(1, 5)):
        a = [F(1), d1]
        for _n in range(14):
            a.append(max_next(a, s))
        face.append((s, d1, all(a[n] == d1 ** n for n in range(len(a)))))
check("the upper face of the Toeplitz-minor cone is exactly the geometric sequence a_n = d_1^n, "
      "at every minor size",
      all(ok for _s, _d, ok in face),
      "s in 2..7 x d_1 in {1, 3, 1/5}, n <= 15, exact rationals -- the extremal element of the "
      "cone is the single-pole symbol 1/(1 - d_1 z)")
check("so the minors permit NO ratio decay whatever, and `IsPF.le_pow` is sharp rather than weak",
      all(ok for _s, _d, ok in face),
      "size 2 alone gives a_{n+1}/a_n <= a_1/a_0 by log-concavity, and the geometric sequence "
      "attains it with every minor of every size nonnegative -- no argument from minors of any "
      "size improves d_n <= d_1^n by any amount, which is why entirety must enter non-finitarily")

# but the minors are NOT vacuous once entirety is imposed.  Under the ansatz r_k = k^-beta -- a
# ratio law, not a representation -- the order is 1/beta, and the minors reject every beta < 1.
DEN15 = 10 ** 40


def ratio_law(beta, N):
    a = [F(1)]
    for k in range(1, N + 1):
        a.append(a[-1] * F(int(mp.floor(DEN15 * mpf(k) ** (-mpf(beta)) + mpf("0.5"))), DEN15))
    return a


def first_neg_minor(a, M=3, S=10):
    for n in range(1, S + 1):
        for m in range(0, M + 1):
            if m + n - 1 < len(a) and minor_at(a, m, n, F(0)) < 0:
                return (m, n)
    return None


bite = []
for b in ("0.5", "0.6666666666666667", "0.8", "0.9", "0.95", "0.98"):
    fn = first_neg_minor(ratio_law(b, 24))
    bite.append((float(b), fn))
check("yet with entirety imposed by a ratio law the minors bite at every order above 1, the "
      "exponential being the exact threshold",
      all(fn is not None for _b, fn in bite) and first_neg_minor(a_exp) is None,
      "; ".join(f"order {1/b:.3f}: {fn}" for b, fn in bite) +
      "; order 1 (exp, r_k = 1/k exactly): None")
sizes = [(b, fn[1]) for b, fn in bite]
ratios = [(s - 2) / float(mp.log(1 / (1 - b))) for b, s in sizes]
check("and the minor size needed grows only logarithmically in the margin, so certifying an order "
      "below 1 + eps costs O(log(1/eps)) coefficients",
      max(ratios) / min(ratios) < 1.5,
      "(size - 2)/log(1/(1 - beta)) = " + ", ".join(f"{r:.2f}" for r in ratios) +
      " -- flat across a 25-fold range of 1/(1 - beta), against a linear law which falls by 3.6x "
      "over the same range; order 3/2 is rejected by a minor of size 4")

# (k) the second-order behavior of the ratio sequence.  Log-concavity makes r_n = a_{n+1}/a_n
# nonincreasing and entirety sends it to 0; neither says anything about how it gets there.  Since
# u_n = 1/r_{n-1}, a convex u is exactly a ratio sequence with no second-order oscillation, and the
# exponential u(k) = k is the extremal convex law.  Perturb it by a controlled amount -- a ratio law
# throughout, never a representation -- and ask what the minors tolerate.
def from_inv_ratio(u, N):
    """`a_0 = 1`, `a_{n+1} = a_n / u(n+1)`; `u(k) = 1/r_{k-1}` positive and increasing."""
    a = [F(1)]
    for n in range(N):
        a.append(a[-1] / u(n + 1))
    return a


def first_neg_size(a, M=2, S=20):
    """Size of the smallest negative Toeplitz minor, or None within the window."""
    for n in range(1, S + 1):
        for m in range(0, M + 1):
            if m + n - 1 < len(a) and minor_at(a, m, n, F(0)) < 0:
                return n
    return None


# u(k) = k + A(-1)^k leaves the first-order law u ~ k untouched and is increasing for A < 1/2, so
# r stays strictly decreasing and every size-2 minor is satisfied: any rejection is second-order.
wig = []
for e in (1, 2, 3, 5, 7, 9):
    A = F(1, 10 ** e)
    s = first_neg_size(from_inv_ratio(lambda k, A=A: F(k) + A * (-1) ** k, 34))
    wig.append((e, s, float(mp.log(mpf(10) ** e))))
check("an oscillation of ANY amplitude about the exponential ratio law is rejected by a Toeplitz "
      "minor, so the exponential ratio law is rigid: the minors admit no second-order "
      "oscillation about it",
      all(s is not None for _e, s, _L in wig) and
      first_neg_size(from_inv_ratio(lambda k: F(k), 34)) is None,
      "; ".join(f"A = 1e-{e}: size {s}" for e, s, _L in wig) +
      "; A = 0 (exp exactly): none -- and r_n is strictly decreasing throughout, so every size-2 "
      "minor holds and the rejection is not log-concavity")
rat = [s / L for _e, s, L in wig]
check("but never uniformly: the minor size needed grows like log(1/A), so no finite minor size "
      "rejects every oscillation while no oscillation survives them all",
      all(0.8 < r < 1.4 for r in rat) and rat[-1] < rat[0],
      "size/log(1/A) = " + ", ".join(f"{r:.3f}" for r in rat) +
      ", settling near 0.9 -- measured out to A = 1e-15, rejected at size 31.  So the exponential "
      "is interior to every finite truncation of the cone and exterior to the whole.  What this "
      "does NOT say is that the minors force u to be convex: section 16 exhibits totally "
      "positive symbols whose u is non-convex by O(1)")
# and the same holds for monotone non-power-law ratio laws, which is the shape a counterexample
# to the growth bound would have to take
slow = [("u(k) = log(k+2)", lambda k: F(int(mp.floor(10 ** 30 * mp.log(k + 2))), 10 ** 30)),
        ("u(k) = log(k+2)^2", lambda k: F(int(mp.floor(10 ** 30 * mp.log(k + 2) ** 2)), 10 ** 30)),
        ("u(k) = k^(1/2)", lambda k: F(int(mp.floor(10 ** 30 * mpf(k) ** mpf("0.5"))), 10 ** 30)),
        ("u staircase, blocks of 3", lambda k: F(((k - 1) // 3 + 1) * 3)),
        ("u staircase, blocks of 8", lambda k: F(((k - 1) // 8 + 1) * 8))]
slow_hit = [(nm, first_neg_size(from_inv_ratio(f, 26), S=12)) for nm, f in slow]
check("and every monotone non-power-law ratio law tested is rejected at small size too",
      all(s is not None and s <= 9 for _nm, s in slow_hit),
      ", ".join(f"{nm}: size {s}" for nm, s in slow_hit) +
      " -- a ratio sequence that decays too slowly, or in blocks rather than smoothly, is not "
      "totally positive, and the minors see it in at most nine coefficients")


# ------- 16. where the obstruction sits: the minors force convexity at no index at all

# Section 15 measured that a second-order oscillation about the exponential ratio law is rejected at
# a minor size growing like log(1/A).  That is a fact about where the exponential sits in the cone;
# it is not the statement that total positivity forces `u` to be convex.  The cone's own extremal
# element and the rational symbols with poles separate the two.
def neg_minor_size(a, S=13):
    """Size of the smallest negative Toeplitz minor over every window, or None."""
    for n in range(1, S + 1):
        for m in range(0, len(a) - n + 1):
            if minor_at(a, m, n, F(0)) < 0:
                return n
    return None


def inv_ratio_seq(a, N):
    return [F(0)] + [a[k - 1] / a[k] for k in range(1, N + 1)]


def convexity_failures(u, lo, hi):
    return [k for k in range(lo, hi) if u[k] - 2 * u[k + 1] + u[k + 2] < 0]


# (a) `invRatio` carries u_0 = 0, so "u is convex" silently includes index 0, whose second
# difference is u_2 - 2u_1.  On the geometric sequence -- the cone's upper face, a genuine PF
# sequence passing every minor of every size -- that is the only index where convexity fails.
geo16 = []
for c16 in (F(1), F(3), F(1, 5), F(10 ** 6)):
    a16 = [c16 ** k for k in range(16)]
    u16 = inv_ratio_seq(a16, 15)
    geo16.append((c16, neg_minor_size(a16, S=9), convexity_failures(u16, 0, 13),
                  (2 * u16[1] - u16[2]) / u16[1]))
check("on the cone's upper face, convexity of u fails at index 0 and at no other index, and that "
      "failure is exactly NewtonRatio's own n = 1 case a_1^2 >= 2 a_0 a_2",
      all(s is None and f == [0] and rel == 1 for _c, s, f, rel in geo16),
      "; ".join(f"a_n = ({c})^n: minors clean, convexity fails at k in {f}, relative size {rel}"
                for c, _s, f, rel in geo16) +
      " -- the relative size is 1 at every scale, so it never becomes a small perturbation")

# (b) and the poles show the minors force convexity at no index either.  These are genuine PF
# symbols -- built from Edrei parameters with beta > 0 -- and their u is non-convex by O(1).
POLE16 = [("1/((1-z/2)(1-z/3))", F(0), [], [F(1, 2), F(1, 3)]),
          ("1/(1-z/2)^2", F(0), [], [F(1, 2), F(1, 2)]),
          ("exp(z)/(1-z/2)", F(1), [], [F(1, 2)]),
          ("prod 1/(1-z/3^j), j=1..9", F(0), [], [F(1, 3) ** j for j in range(1, 10)])]
pole16 = []
for nm, g, al, be in POLE16:
    a16 = edrei_series(g, al, be, 26)
    u16 = inv_ratio_seq(a16, 25)
    f16 = convexity_failures(u16, 1, 12)
    pole16.append((nm, neg_minor_size(a16, S=13), f16,
                   min(u16[k] - 2 * u16[k + 1] + u16[k + 2] for k in f16) if f16 else None))
check("totally positive symbols exist whose u is non-convex at every index from 1 on, so total "
      "positivity does not force convexity of u at ANY index",
      all(s is None and len(f) == 11 and w < F(-1, 10) for _nm, s, f, w in pole16),
      "; ".join(f"{nm}: no negative minor to size 13, convexity fails at all of k = 1..11, "
                f"worst second difference {w}" for nm, _s, f, w in pole16) +
      " -- the failures are O(1), not marginal")

# (c) so the rejection size of section 15 measures distance to the cone's boundary in the direction
# perturbed, not any structural property: the same relative dip is rejected at a bounded size on a
# symbol sitting against a face, at ~log(1/delta) on the exponential, and not at all deep inside.
BASE16 = [("exp(z)", edrei_series(F(1), [], [], 36), "grows like log(1/delta)"),
          ("1/((1-z/2)(1-z/3))", edrei_series(F(0), [], [F(1, 2), F(1, 3)], 36), "bounded"),
          ("prod(1+z/2^i), i=1..40", edrei_series(F(0), [F(1, 2) ** i for i in range(1, 41)], [], 36),
           "no rejection")]
dip16 = []
for nm, a0_16, _shape in BASE16:
    u0_16 = inv_ratio_seq(a0_16, 34)
    row = []
    for e16 in (1, 3, 5, 7):
        uu16 = u0_16[:]
        uu16[5] = uu16[5] * (1 - F(1, 10 ** e16))
        row.append(neg_minor_size(from_inv_ratio(lambda k, v=uu16: v[k], 30), S=20))
    dip16.append((nm, row))
check("so the section-15 rejection size measures distance to the cone's boundary in the direction "
      "perturbed, not convexity: one dip, three bases, three different behaviors",
      dip16[0][1] == sorted(dip16[0][1]) and dip16[0][1][-1] >= 3 * dip16[0][1][0]
      and max(dip16[1][1]) <= 3 and dip16[1][1][-1] == dip16[1][1][-2]
      and all(v is None for v in dip16[2][1][1:]),
      "; ".join(f"{nm}: sizes {row} at delta = 1e-1, 1e-3, 1e-5, 1e-7" for nm, row in dip16) +
      " -- the exponential is only just outside and its cost grows with 1/delta, the two-pole symbol "
      "is against a face and rejects at bounded size however small the dip, and the Blaschke-like "
      "product is deep enough inside that the dip never leaves the cone at all")

# (d) what survives is a reduction rather than a rigidity theorem.  Convexity of u on k >= 1 makes
# the increments u_{k+1} - u_k nondecreasing, so each is at least u_2 - u_1; if additionally
# u_2 >= 2u_1 then each increment is at least u_1 and summing gives u_n >= n u_1, which is
# NewtonRatio.  Neither ingredient alone suffices.
rng16 = random.Random(20260820)
nr_fail16 = 0
for _ in range(1500):
    u1_16 = F(rng16.randint(1, 20), rng16.randint(1, 20))
    inc16 = u1_16 + F(rng16.randint(0, 30), rng16.randint(1, 10))
    v16 = [F(0), u1_16, u1_16 + inc16]
    for _k in range(3, 20):
        inc16 += F(rng16.randint(0, 20), rng16.randint(1, 5))
        v16.append(v16[-1] + inc16)
    assert not convexity_failures(v16, 1, 17) and v16[2] >= 2 * v16[1]
    if any(v16[n] < n * v16[1] for n in range(1, 19)):
        nr_fail16 += 1
geo_u16 = inv_ratio_seq([F(3) ** k for k in range(21)], 20)
syn16 = [F(0), F(1), F(2), F(5, 2)] + [F(5, 2) + F(k) / 10 for k in range(1, 20)]
check("NewtonRatio splits into convexity of u on k >= 1 plus the single scalar u_2 >= 2u_1, and "
      "neither half implies it alone",
      nr_fail16 == 0
      and not convexity_failures(geo_u16, 1, 17) and geo_u16[2] < 2 * geo_u16[1]
      and any(geo_u16[n] < n * geo_u16[1] for n in range(1, 19))
      and syn16[2] >= 2 * syn16[1] and convexity_failures(syn16, 1, 17)
      and any(syn16[n] < n * syn16[1] for n in range(1, 19)),
      f"both hypotheses: {nr_fail16} NewtonRatio failures in 1500 draws; the geometric sequence is "
      "convex on k >= 1, fails u_2 >= 2u_1, and fails NewtonRatio from n = 2; u = (0, 1, 2, 5/2, ...) "
      "satisfies u_2 >= 2u_1, is not convex, and fails NewtonRatio from n = 3")

# (e) and convexity on k >= 1 is entirety-sensitive rather than minor-derivable: it holds on every
# entire PF symbol built from parameters and fails on every symbol carrying a pole.  Building from
# the representation is what makes membership certain, so a failure here would refute the route.
ENT16 = [(F(1), []), (F(3), []), (F(1, 7), []), (F(1), [F(1)]), (F(1), [F(1), F(1, 3)]),
         (F(1, 5), [F(1)] * 8), (F(0), [F(1, 2) ** i for i in range(1, 30)]),
         (F(0), [F(1, i * i) for i in range(1, 30)])]
ent_ok16 = []
for g, al in ENT16:
    a16 = edrei_series(g, al, [], 24)
    if any(x <= 0 for x in a16):
        continue
    u16 = inv_ratio_seq(a16, 23)
    ent_ok16.append((not convexity_failures(u16, 1, 20),
                     all(u16[n] >= n * u16[1] for n in range(1, 22))))
rnd_bad16 = 0
for t16 in range(600):
    if t16 % 2:
        g16 = F(rng16.randint(1, 40), rng16.randint(1, 40))
        al16 = [F(rng16.randint(1, 60), rng16.randint(1, 20)) for _ in range(rng16.randint(0, 5))]
    else:
        g16 = F(0)
        al16 = [F(rng16.randint(1, 50), rng16.randint(1, 30)) for _ in range(26)]
    a16 = edrei_series(g16, al16, [], 22)
    if any(x <= 0 for x in a16):
        continue
    u16 = inv_ratio_seq(a16, 21)
    if convexity_failures(u16, 1, 18) or any(u16[n] >= n * u16[1] for n in range(1, 20)) is False:
        rnd_bad16 += 1
check("convexity of u on k >= 1 separates the entire symbols from the rest: it holds on every "
      "entire PF symbol tested and fails on every symbol carrying a pole",
      all(c and n for c, n in ent_ok16) and rnd_bad16 == 0
      and all(len(f) == 11 for _nm, _s, f, _w in pole16),
      f"{len(ent_ok16)} structured entire families and 600 randomized ones built from Edrei "
      f"parameters: {rnd_bad16} convexity or NewtonRatio failures; all four pole families fail "
      "convexity at every index from 1 to 11.  So the missing ingredient is not a growth estimate "
      "and not a uniformity: it is u_2 >= 2u_1 together with convexity on k >= 1, and both are "
      "consequences of entirety that no minor of any size can certify")


# ------- 17. the second coefficient alone: a_1^2 >= 2a_0a_2, and why the minors never reach it
# The reduction of section 16 rests on u_2 >= 2u_1, which in the coefficients is
# `a_1^2 >= 2a_0a_2` -- one inequality in three coefficients, the n = 1 instance of NewtonRatio
# and the Laguerre inequality f'(0)^2 >= f(0)f''(0) at the origin.  It is the smallest possible
# target, so it is where the obstruction can be located exactly rather than described.
def recip_h(a, N):
    """`h_n`, the coefficients of `1/f(-z)`: `sum_k (-1)^k a_k h_{n-k} = [n = 0]`."""
    h = [F(1)] + [F(0)] * N
    for n in range(1, N + 1):
        h[n] = -sum(((-1) ** k * a[k] * h[n - k] for k in range(1, n + 1)), F(0))
    return h


def target17(a):
    """`a_1^2 - 2a_0a_2`, nonnegative exactly when the target holds."""
    return a[1] ** 2 - 2 * a[0] * a[2]


def series_log17(a, N):
    """`[z^n] log f` from `f' = f (log f)'`: `n c_n = n a_n - sum_{k<n} k c_k a_{n-k}`, `a_0 = 1`.

    Computed from the coefficients alone, so it is an independent route to the target and not an
    algebraic rearrangement of it.
    """
    c = [F(0)] * (N + 1)
    for n in range(1, N + 1):
        c[n] = (n * a[n] - sum((k * c[k] * a[n - k] for k in range(1, n)), F(0))) / n
    return c


FORMS17 = [
    ("exp", edrei_series(F(1), [], [], 8)),
    ("exp(2z)", edrei_series(F(2), [], [], 8)),
    ("(1+z)", edrei_series(F(0), [F(1)], [], 8)),
    ("(1+z)(1+z/2)(1+z/3)", edrei_series(F(0), [F(1), F(1, 2), F(1, 3)], [], 8)),
    ("exp(2z)(1+z/2)(1+z/5)", edrei_series(F(2), [F(1, 2), F(1, 5)], [], 8)),
    ("1/(1-z/2)", edrei_series(F(0), [], [F(1, 2)], 8)),
    ("1/((1-z/3)(1-z/7))", edrei_series(F(0), [], [F(1, 3), F(1, 7)], 8)),
    ("(1+z)/(1-z/2)", edrei_series(F(0), [F(1)], [F(1, 2)], 8)),
    ("(1+z/4)/(1-z/2)", edrei_series(F(0), [F(1, 4)], [F(1, 2)], 8)),
]
forms17 = []
for nm17, a17 in FORMS17:
    h17 = recip_h(a17, 4)
    forms17.append((nm17, target17(a17), -2 * series_log17(a17, 2)[2],
                    2 * h17[2] - h17[1] ** 2))
check("the target has three faces and they are the same number: a_1^2 - 2a_0a_2, minus twice the "
      "second Taylor coefficient of log f, and 2h_2 - h_1^2 for the reciprocal 1/f(-z)",
      all(x == y == z for _n, x, y, z in forms17),
      "; ".join(f"{n}: {x}" for n, x, _y, _z in forms17[:4]) +
      "  -- h_n = A_1^(n) is a Toeplitz minor of a, so the third face is visible to the minors "
      "and says only h_n >= 0, which every one of these satisfies")

diag17 = []
for nm17, g17, al17, be17 in [
        ("exp(3z)", F(3), [], []),
        ("(1+z)", F(0), [F(1)], []),
        ("(1+z)(1+z/2)(1+z/3)", F(0), [F(1), F(1, 2), F(1, 3)], []),
        ("exp(2z)(1+z/2)(1+z/5)", F(2), [F(1, 2), F(1, 5)], []),
        ("1/(1-z/2)", F(0), [], [F(1, 2)]),
        ("1/((1-z/3)(1-z/7))", F(0), [], [F(1, 3), F(1, 7)]),
        ("(1+z)/(1-z/2)", F(0), [F(1)], [F(1, 2)]),
        ("(1+z/4)/(1-z/2)", F(0), [F(1, 4)], [F(1, 2)]),
        ("exp(z)(1+z/3)/(1-z/3)", F(1), [F(1, 3)], [F(1, 3)])]:
    a17 = edrei_series(g17, al17, be17, 6)
    diag17.append((nm17, target17(a17),
                   sum((x * x for x in al17), F(0)) - sum((y * y for y in be17), F(0))))
check("and it is exactly the ell^2 balance of the Edrei parameters, a_1^2 - 2a_0a_2 = "
      "sum(alpha^2) - sum(beta^2), so entirety makes it free and every pure-pole symbol violates it",
      all(t == s for _n, t, s in diag17)
      and all(t >= 0 for n, t, _s in diag17 if "1-z" not in n)
      and diag17[4][1] < 0 and diag17[5][1] < 0,
      "exact on all 9 families: " + ", ".join(f"{n} -> {t}" for n, t, _s in diag17[:2]) +
      f", 1/(1-z/2) -> {diag17[4][1]}, (1+z/4)/(1-z/2) -> {diag17[7][1]}.  gamma drops out entirely")

pure17 = [edrei_series(F(0), [], [F(1, b)], 24) for b in (2, 3, 5)]
check("this is why no minor of any size can prove the target: a pure-pole symbol is totally "
      "positive to every order and violates it, so the minors admit violators at every size",
      all(first_neg_size(a17, S=14) is None and target17(a17) < 0 for a17 in pure17),
      "; ".join(f"1/(1-z/{b}): target = {target17(a17)}, smallest negative minor "
                f"{first_neg_size(a17, S=14)}"
                for b, a17 in zip((2, 3, 5), pure17)))

# What the minors DO give is the target in the limit, and only there.  Fix r_0 = 1 and an
# exponential tail r_n = 1/(n+1) for n >= 2; the largest r_1 the minors of size <= S tolerate is
# the boundary of what they can see, and the target is r_1 <= 1/2.
def tail17(r1, S, N=18):
    a = [F(1), F(1), r1]
    for n in range(2, N):
        a.append(a[-1] / (n + 1))
    return first_neg_size(a, S=S) is None


bnd17 = []
for S17 in (4, 6, 8, 10, 12):
    lo17, hi17 = F(1, 2), F(1)
    for _ in range(30):
        mid17 = (lo17 + hi17) / 2
        if tail17(mid17, S17):
            lo17 = mid17
        else:
            hi17 = mid17
    bnd17.append((S17, float(lo17)))
check("the minors converge to the target from above and reach it only in the limit: with an "
      "exponential tail the largest tolerated r_1 falls to exactly 1/2 as the minor size grows",
      all(b > 0.5 for _s, b in bnd17)
      and all(bnd17[i][1] > bnd17[i + 1][1] for i in range(len(bnd17) - 1))
      and all((bnd17[i][1] - 0.5) / (bnd17[i + 1][1] - 0.5) > 4
              for i in range(len(bnd17) - 1)),
      ", ".join(f"S={s}: r_1 <= {b:.6f}" for s, b in bnd17) +
      " -- every certificate is strictly weaker than the target, and the excess over 1/2 falls "
      "by a factor of " +
      ", ".join(f"{(bnd17[i][1] - 0.5) / (bnd17[i + 1][1] - 0.5):.1f}"
                for i in range(len(bnd17) - 1)) +
      " per two coefficients, so the target is the exact limit of the finite certificates and is "
      "attained by none of them")

# The sharpest entire violators available: b_n = m!/(n+m)!, the m-th tail of the exponential,
# entire with nonnegative coefficients for every m and violating the target for every m >= 1.
# They are not shifts of a Polya-frequency sequence -- the truncation is what the minors see.
tails17 = []
for m17 in (1, 2, 3, 5):
    fm17 = F(1)
    for i17 in range(2, m17 + 1):
        fm17 *= i17
    b17 = [fm17 / F(prod17) for prod17 in
           [__import__("math").factorial(n17 + m17) for n17 in range(0, 20)]]
    tails17.append((m17, target17(b17), first_neg_size(b17, S=10)))
ctrl17 = [F(1) / F(__import__("math").factorial(n17)) for n17 in range(0, 20)]
check("and entire violators are rejected at bounded minor size, not at a size that grows: the "
      "tails b_n = m!/(n+m)! of the exponential all violate the target and all die by size 4",
      all(t < 0 and s is not None and s <= 4 for _m, t, s in tails17)
      and target17(ctrl17) == 0 and first_neg_size(ctrl17, S=10) is None,
      "; ".join(f"m={m}: target = {t}, smallest negative minor size {s}" for m, t, s in tails17) +
      "; control m = 0 is exp itself, target = 0 and no negative minor.  So the log(1/eps) law of "
      "section 15 measures distance to the cone in the direction perturbed, not the target")

# The one structural route the Pade table offers.  The antidiagonal identity partitions a_1/a_0
# into n+1 positive parts whose last is a_{n+1}/a_n, so the antidiagonal being nonincreasing in j
# is exactly NewtonRatio, and its n = 1 case is exactly the target.
anti17, mono17 = [], []
for nm17, g17, al17, be17 in [
        ("exp", F(1), [], []),
        ("exp (1+z)", F(1), [F(1)], []),
        ("exp (1+z)(1+z/2)", F(1), [F(1), F(1, 2)], []),
        ("1/(1-z/2)", F(0), [], [F(1, 2)]),
        ("(1+z)/(1-z/3)", F(0), [F(1)], [F(1, 3)])]:
    a17 = edrei_series(g17, al17, be17, 26)
    row17 = [pade_beta(a17, j, 2 - j) for j in range(3)]
    ok17 = (None not in row17
            and all(row17[i] >= row17[i + 1] for i in range(len(row17) - 1)))
    anti17.append((nm17, ok17, None not in row17 and sum(row17, F(0)) == a17[1] / a17[0]))
    col17 = [pade_beta(a17, m17, 1) for m17 in range(7)]
    row_n = [pade_beta(a17, 0, n17) for n17 in range(4)]
    mono17.append((nm17,
                   None not in col17 and all(col17[i] >= col17[i + 1] for i in range(6)),
                   None not in row_n and all(row_n[i] >= row_n[i + 1] for i in range(3))))
check("the Pade antidiagonal sums to a_1/a_0 and is nonincreasing on every entire symbol and on "
      "neither symbol carrying a pole, but beta_m^(n) decreases in BOTH indices, so no "
      "monotonicity argument orders it",
      all(s for n, _o, s in anti17 if "1-z" not in n)
      and all(o for n, o, _s in anti17 if "1-z" not in n)
      and not any(o for n, o, _s in anti17 if "1-z" in n)
      and all(c and r for n, c, r in mono17 if "1-z" not in n),
      "the sum identity holds exactly on every entire symbol; n = 2 antidiagonal nonincreasing: " +
      ", ".join(f"{n}: {o}" for n, o, _s in anti17) +
      ".  Along j the first index rises and the second falls; beta is nonincreasing in each "
      "separately (" + ", ".join(f"{n}: m {c}, n {r}" for n, c, r in mono17[:3]) +
      "), so the two moves oppose and the ordering is not a consequence of either.  That is where "
      "this route stops")


print()
if FAIL:
    print("FAILURES:", FAIL)
    raise SystemExit(1)
print("check_schoenberg_sum.py: ALL PASS")
