/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.TheoremA
import EdreiClass.SchoenbergSector
import EdreiClass.SchoenbergGrowth

/-!
# The Schoenberg--Edrei sum is the symbol's linear coefficient

`PickInfinite` carries `∑ mᵢ/xᵢ + ∑ nⱼ/yⱼ < ∞` as a hypothesis in every statement.  It is a
conclusion, and the mechanism is one coefficient: for `D(z) = e^{γz} ∏(1 + αᵢ z)/∏(1 - βⱼ z)`
normalized by `d₀ = 1`,
`γ + ∑ αᵢ + ∑ βⱼ = d₁`.
The Schoenberg--Edrei sum is not merely finite --- it is *equal* to a single Taylor coefficient of
the symbol, so a bound on `d₁` bounds the whole family.

Five layers reach the value and the zero side of the bound.  The first three take an increasingly
strong hypothesis; the last two take a weaker one than any of them and reach the zero side on their
own.  The pole side is separate and is described after them.

**Unconditional, from the convolution alone.**  `recipSeq_one` says the reflected reciprocal
`1/D(-z)` has the same linear coefficient as `D`.  Reading `D(-z)·(1/D(-z)) = 1` at degree one
gives `d₀e₁ - d₁e₀ = 0`, and both `d₀` and `e₀` are `1`.  No positivity enters, which matches the
Edrei form: the reciprocal's parameters are `(γ, β, α)`, a permutation of the original ones, and a
permutation does not move a sum.

**Unconditional, in the finite case.**  For a finite Pólya-frequency polynomial `P` the sector
theorem puts every zero on the negative ray, so `P` splits over `ℝ` and equals `∏(1 + aᵢ z)` with
`aᵢ = -1/rᵢ > 0` (`eq_prod_one_add_roots`).  Vieta then gives `∑ aᵢ = P.coeff 1` exactly
(`sum_inv_roots_eq_coeff_one`).  This is the whole statement, with nothing assumed: the parameters
are constructed rather than posited.  Two consequences of the identity are recorded because they
are what the sum is used for --- every zero satisfies `|r| ≥ 1/d₁` (`inv_abs_isRoot_le_coeff_one`),
and `1 + d₁ ≤ D(1)` (`one_add_coeff_one_le_eval_one`).

**Against a representation, in the infinite case.**  `edreiForm` writes the Edrei product through
canonical products at the zeros `-1/αᵢ` and the poles `1/βⱼ`.  Its logarithmic derivative at the
origin is `γ + ∑ αᵢ + ∑ βⱼ` (`logDeriv_edreiForm_zero`), and for a function with coefficient
sequence `d` the logarithmic derivative at the origin is `d₁/d₀` (`IsCoeffOf.logDeriv_zero`, via
the Taylor series `IsCoeffOf.hasFPowerSeriesAt`).  Equating the two is
`sum_eq_coeff_one_of_edreiForm`.

The summability itself is not assumed there either: `summable_of_multipliable_one_add` derives
`Summable α` from convergence of `∏(1 + αᵢ)` alone, which is what "the symbol has this form"
asserts, so `summable_and_sum_eq_coeff_one_of_edreiForm` takes only the two products' convergence
and returns both the summability and the value.  `summable_inv_norm_of_edreiForm` states the
conclusion in `PickInfinite`'s own coordinates.

**From the negative-ray limit class, with no representation anywhere.**  The zero side of the
bound does not need the Edrei form.  `IsNegRayLimit` --- locally uniform limits of polynomials with
every zero on the closed negative ray --- is supplied unconditionally by
`isNegRayLimit_of_isFinitePFPoly`, and it already bounds the zeros:
`sum_inv_norm_le_deriv_of_isNegRayLimit` gives `∑ ‖xᵢ‖⁻¹ ≤ f'(0)` over any finite set of zeros of
the limit, and `summable_inv_norm_of_isNegRayLimit` turns that into summability with the same
bound.  The proof is an approximation taken in the order that makes it work: fix a *finite* set of
zeros of the limit, put disjoint discs around them, let Hurwitz drop a zero of `pₙ` into each disc,
bound the approximant by Vieta (`sum_inv_norm_le_coeff_ratio_of_rootsInNegRay`), and only then take
the supremum over finite sets.  Nothing is matched globally and no multiplicity is tracked ---
disjoint discs capture distinct zeros, and a sum over distinct zeros is at most the sum with
multiplicity (`sum_toFinset_le_sum_multiset`).  The approximants are not assumed normalized either:
their values at the origin converge to `f(0) = 1`, hence are eventually nonzero, and the bound runs
through the ratio `pₙ'(0)/pₙ(0)`.  `summable_inv_norm_of_isFinitePFPolyLimit` is the composite ---
finite Pólya-frequency approximants in, `∑ ‖xᵢ‖⁻¹ ≤ d₁` out.

**The same, counted with multiplicity.**  `PickInfinite` weights each zero by its order, so the
distinct-zero bound is not yet its hypothesis.  The multiplicity is recovered from the counting
form of Hurwitz already in the tree: `Shields.eventually_factoredOn_of_tendstoUniformlyOn` gives a
`FactoredOn` for `pₙ` on a disc with the *same* number of roots as the limit has there, and
`exists_factoredOn_polynomial` reads that number off `pₙ` as
`card (pₙ.roots.filter (dist · x < R))`, uniquely by `factoredOn_card_eq`.  Disjoint discs then make
those root sub-multisets disjoint inside `pₙ.roots` (`sum_filter_ball_le`), so Vieta bounds the
weighted sum over the discs by `pₙ'(0)/pₙ(0)`, and shrinking `R` recovers `‖x‖⁻¹` from
`(‖x‖ + R)⁻¹`.  The order is packaged as `HasZeroOfOrder f x m` --- a global factorization
`f = (z - x)^m G` with `G` entire and `G x ≠ 0` --- which
`hasZeroOfOrder_of_eventually` produces from the usual local statement.  The chain is
`sum_nsmul_inv_norm_add_le_deriv_of_negRayLimit` (one disc radius),
`sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit` (`R → 0`),
`summable_nsmul_inv_norm_of_isNegRayLimit` (supremum over finite sets), and
`summable_div_abs_of_isNegRayLimit`, which states the conclusion in `split_edreiRInf`'s own
spelling `Summable (i ↦ mᵢ/|xᵢ|)`.

The order is a conclusion too.  `exists_hasZeroOfOrder` gets it from the isolated-zeros principle:
an entire `f` that is nonzero somewhere is not eventually zero at any point, so Mathlib's
`AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` applies at every point of the plane, with
order `0` where `f` does not vanish.  `exists_summable_div_abs_of_isNegRayLimit` is the composite
that assumes nothing but `IsNegRayLimit f`, `f(0) = 1` and an injective real sequence, and returns
both the orders and the summability.

The bound `f'(0)` is a complex number stated through its real part, and it need not be: for an
`IsNegRayLimit` `f` with `f(0) = 1` the derivative at the origin is real.  Each approximant's
`pₙ'(0)/pₙ(0)` is `∑ ‖r‖⁻¹` over the roots, a cast of a real number
(`coeff_ratio_eq_ofReal_sum_inv_norm`), and the ratios converge to `f'(0)`
(`tendsto_coeff_ratio_of_negRayLimit`), so the imaginary part is a limit of zeros
(`im_deriv_zero_of_isNegRayLimit`, `deriv_zero_eq_ofReal_of_isNegRayLimit`).  The bounds are then
stated against a real `t` with `f'(0) = t`, by `sum_nsmul_inv_norm_le_of_deriv_eq_ofReal` and
`summable_nsmul_inv_norm_le_of_deriv_eq_ofReal`, with no `.re` for a caller to carry.

What is *not* here is the representation: that a totally positive Toeplitz symbol admits the Edrei
form is Aissen--Schoenberg--Whitney--Edrei, and nothing in this file attempts it.  When it lands,
`sum_eq_coeff_one_of_edreiForm` becomes unconditional by substitution.  The finite layer is already
unconditional because `finiteASW` supplies the finite representation, and the last two layers are
unconditional in the same way --- what the representation is still needed for is the pole side and
the exact value, not the zeros' summability.  The pole side is untouched here by design: a pole of
`f` is not a zero of `f`, so no approximation of `f` reaches it.

`SchoenbergSumPole` transports these bounds into `PickInfinite`'s reflected coordinate and adds the
pole side from the Pade table.  It sits above this file so that the Pade machinery is imported only
where it is used.

Sorry-free.
-/
open scoped BigOperators NNReal ENNReal Topology

namespace EdreiClass

/-! ### The reciprocal carries the same linear coefficient -/

/-- `invCoeff d 0 = 1`. -/
theorem invCoeff_zero {d : ℕ → ℝ} (hd0 : d 0 = 1) : invCoeff d 0 = 1 := by
  have h := convCoeff_invCoeff hd0 0
  simpa [Shields.convCoeff, hd0] using h

/-- `invCoeff d 1 = -d 1`. -/
theorem invCoeff_one {d : ℕ → ℝ} (hd0 : d 0 = 1) : invCoeff d 1 = -d 1 := by
  have h := convCoeff_invCoeff hd0 1
  rw [Shields.convCoeff] at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp [hd0, invCoeff_zero hd0] at h
  linarith

/-- **The reflected reciprocal has the same linear coefficient.**

`D(-z) \cdot (1/D(-z)) = 1` at degree one reads `d_0 e_1 - d_1 e_0 = 0`, and both `d_0` and `e_0`
are `1`.  No positivity enters: this is the convolution identity alone. -/
theorem recipSeq_one {d : ℕ → ℝ} (hd0 : d 0 = 1) : recipSeq d 1 = d 1 := by
  rw [recipSeq, invCoeff_one hd0]
  ring

/-! ### Vieta in the presented finite product -/

/-- **Vieta for the presented product.**  `∏(1 + yᵢ z)` has linear coefficient `∑ yᵢ`. -/
theorem rootProdCoeff_one {R : Type*} [CommRing R] (ys : List R) :
    Shields.rootProdCoeff ys 1 = ys.sum := by
  induction ys with
  | nil => simp [rootProdCoeff_nil]
  | cons y ys ih => rw [rootProdCoeff_cons_succ, ih, rootProdCoeff_zero, List.sum_cons]; ring


/-! ### The finite case, unconditionally -/

/-- A real polynomial all of whose complex zeros are real splits over `ℝ`. -/
theorem splits_of_im_eq_zero {p : Polynomial ℝ} (hp : p ≠ 0)
    (h : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0) :
    p.Splits := by
  generalize hn : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    rcases le_or_gt p.natDegree 1 with hle | hgt
    · exact Polynomial.Splits.of_natDegree_le_one hle
    · have hmap : (p.map (algebraMap ℝ ℂ)).natDegree = p.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
      have hdeg : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_eq_natDegree (by
          simpa [Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective] using hp), hmap]
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hgt.le
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg
      have him : z.im = 0 := h z hz
      set r : ℝ := z.re with hr
      have hzr : z = ((r : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hr, him]
      have hroot : p.IsRoot r := by
        have hev : (p.map (algebraMap ℝ ℂ)).eval ((r : ℝ) : ℂ) = 0 := by rw [← hzr]; exact hz
        rw [Polynomial.eval_map, show (((r : ℝ)) : ℂ) = algebraMap ℝ ℂ r from rfl,
          Polynomial.eval₂_at_apply] at hev
        change p.eval r = 0
        simpa using congrArg Complex.re hev
      set q : Polynomial ℝ := p /ₘ (Polynomial.X - Polynomial.C r) with hq
      have hfac : (Polynomial.X - Polynomial.C r) * q = p :=
        (Polynomial.mul_divByMonic_eq_iff_isRoot).mpr hroot
      have hq0 : q ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hfac
        exact hp hfac.symm
      have hqdeg : q.natDegree = p.natDegree - 1 := by
        rw [hq, Polynomial.natDegree_divByMonic p (Polynomial.monic_X_sub_C r),
          Polynomial.natDegree_X_sub_C]
      have hqh : ∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 := by
        intro w hw
        refine h w ?_
        rw [← hfac, Polynomial.map_mul, Polynomial.eval_mul, hw, mul_zero]
      have := ih q.natDegree (by omega) hq0 hqh rfl
      rw [← hfac]
      exact (Polynomial.Splits.X_sub_C r).mul this

/-! ### The normalized product `∏(1 + aᵢ z)` -/

/-- The normalized product has constant term `1`. -/
theorem coeff_zero_prod_one_add {R : Type*} [CommRing R] (rs : Multiset R) :
    ((rs.map fun a => 1 + Polynomial.C a * Polynomial.X).prod).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod]
  rw [Multiset.map_map]
  simp

/-- **Vieta.**  The normalized product `∏(1 + aᵢ z)` has linear coefficient `∑ aᵢ`. -/
theorem coeff_one_prod_one_add {R : Type*} [CommRing R] (rs : Multiset R) :
    ((rs.map fun a => 1 + Polynomial.C a * Polynomial.X).prod).coeff 1 = rs.sum := by
  induction rs using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons a rs ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ← ih]
      set Q : Polynomial R := (rs.map fun a => 1 + Polynomial.C a * Polynomial.X).prod with hQ
      have hexp : (1 + Polynomial.C a * Polynomial.X) * Q
          = Q + Polynomial.C a * (Polynomial.X * Q) := by ring
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        coeff_zero_prod_one_add]
      ring

/-- Evaluating the complexification at a real point. -/
theorem eval_map_ofReal (p : Polynomial ℝ) (r : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval ((r : ℝ) : ℂ) = ((p.eval r : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, show (((r : ℝ)) : ℂ) = algebraMap ℝ ℂ r from rfl,
    Polynomial.eval₂_at_apply]
  rfl

/-- Every zero of a finite Pólya-frequency symbol is real and strictly negative. -/
theorem isRoot_neg_of_isFinitePFPoly {P : Polynomial ℝ} (hP : IsFinitePFPoly P)
    {r : ℝ} (hr : P.IsRoot r) : r < 0 := by
  have hray := rootsInNegRay_of_isFinitePFPoly hP ((r : ℝ) : ℂ)
    (by rw [eval_map_ofReal]; exact_mod_cast congrArg (Complex.ofReal) hr)
  have hle : r ≤ 0 := by simpa [negRay] using hray.2
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    subst h
    have hz : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hr
    rw [hP.one] at hz
    norm_num at hz

/-- **The normalized split form.**  A polynomial that splits and is normalized at the origin is
`∏(1 - z/rᵢ)` over its zeros with multiplicity.  The leading constant is not assumed away: it is
pinned to `1` by comparing constant terms. -/
theorem eq_prod_one_add_roots_of_splits {K : Type*} [Field K] {P : Polynomial K}
    (hsplit : P.Splits) (h0 : P.coeff 0 = 1) :
    P = ((P.roots.map fun r => -r⁻¹).map
      fun t => 1 + Polynomial.C t * Polynomial.X).prod := by
  have hP0 : P ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  have hcard : Multiset.card P.roots = P.natDegree := Polynomial.splits_iff_card_roots.mp hsplit
  have hprod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hne : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr hr0
    have hev : P.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [hr0, ← Polynomial.coeff_zero_eq_eval_zero, h0] at hev
    exact one_ne_zero hev
  have hQ : ((P.roots.map fun r => -r⁻¹).map
      fun t => 1 + Polynomial.C t * Polynomial.X).prod
      = (P.roots.map fun r => 1 + Polynomial.C (-r⁻¹) * Polynomial.X).prod := by
    rw [Multiset.map_map]; rfl
  have hsplitfac : (P.roots.map fun r => Polynomial.X - Polynomial.C r).prod
      = Polynomial.C ((P.roots.map fun r => -r).prod)
        * (P.roots.map fun r => 1 + Polynomial.C (-r⁻¹) * Polynomial.X).prod := by
    rw [Multiset.map_congr rfl
      (g := fun r => Polynomial.C (-r) * (1 + Polynomial.C (-r⁻¹) * Polynomial.X))
      (fun r hr => by
        have hr0 : r ≠ 0 := hne r hr
        have hone : (-r) * (-r⁻¹) = 1 := by field_simp
        calc Polynomial.X - Polynomial.C r
            = Polynomial.C (-r) + Polynomial.C ((-r) * (-r⁻¹)) * Polynomial.X := by
              rw [hone, Polynomial.C_1, one_mul, Polynomial.C_neg]; ring
          _ = Polynomial.C (-r) * (1 + Polynomial.C (-r⁻¹) * Polynomial.X) := by
              rw [Polynomial.C_mul]; ring), Multiset.prod_map_mul]
    congr 1
    rw [show (P.roots.map fun r => Polynomial.C (-r))
      = (P.roots.map fun r => -r).map Polynomial.C by rw [Multiset.map_map]; rfl,
      ← map_multiset_prod]
  have hPfac : P = Polynomial.C (P.leadingCoeff * (P.roots.map fun r => -r).prod)
      * (P.roots.map fun r => 1 + Polynomial.C (-r⁻¹) * Polynomial.X).prod := by
    rw [Polynomial.C_mul, mul_assoc, ← hsplitfac, hprod]
  have hc1 : P.leadingCoeff * (P.roots.map fun r => -r).prod = 1 := by
    have hcoeff := congrArg (fun g => Polynomial.coeff g 0) hPfac
    simp only [Polynomial.coeff_C_mul] at hcoeff
    rw [h0, ← hQ, coeff_zero_prod_one_add, mul_one] at hcoeff
    exact hcoeff.symm
  rw [hc1, Polynomial.C_1, one_mul] at hPfac
  rw [hQ]
  exact hPfac

/-- **Vieta at degree one, for the split form.** -/
theorem coeff_one_eq_sum_neg_inv_roots {K : Type*} [Field K] {P : Polynomial K}
    (hsplit : P.Splits) (h0 : P.coeff 0 = 1) :
    P.coeff 1 = (P.roots.map fun r => -r⁻¹).sum := by
  conv_lhs => rw [eq_prod_one_add_roots_of_splits hsplit h0]
  exact coeff_one_prod_one_add _

/-- **The finite Edrei form, at the zeros.**  A finite Pólya-frequency symbol is the normalized
product `∏(1 + aᵢ z)` over `aᵢ = -1/rᵢ`, `rᵢ` running over its zeros with multiplicity. -/
theorem eq_prod_one_add_roots {P : Polynomial ℝ} (hP : IsFinitePFPoly P) :
    P = ((P.roots.map fun r => -r⁻¹).map
      fun t => 1 + Polynomial.C t * Polynomial.X).prod := by
  have hP0 : P ≠ 0 := by
    intro h
    rw [h] at hP
    simpa using hP.one
  exact eq_prod_one_add_roots_of_splits
    (splits_of_im_eq_zero hP0 fun z hz => (rootsInNegRay_of_isFinitePFPoly hP z hz).1) hP.one

/-- The parameters of the finite Edrei form are strictly positive. -/
theorem pos_of_mem_edreiParams {P : Polynomial ℝ} (hP : IsFinitePFPoly P)
    {t : ℝ} (ht : t ∈ P.roots.map fun r => -r⁻¹) : 0 < t := by
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht
  have hrn : r < 0 := isRoot_neg_of_isFinitePFPoly hP (Polynomial.isRoot_of_mem_roots hr)
  have h2 : r⁻¹ < 0 := inv_lt_zero.mpr hrn
  linarith

/-- **The finite Edrei form, unconditionally.**  A finite Pólya-frequency symbol is
`∏(1 + aᵢ z)` with every `aᵢ > 0`, and the number of factors is its degree. -/
theorem exists_prod_one_add_of_isFinitePFPoly {P : Polynomial ℝ} (hP : IsFinitePFPoly P) :
    ∃ a : Multiset ℝ, (∀ t ∈ a, 0 < t) ∧ Multiset.card a = P.natDegree ∧
      P = (a.map fun t => 1 + Polynomial.C t * Polynomial.X).prod := by
  have hP0 : P ≠ 0 := by
    intro h
    rw [h] at hP
    simpa using hP.one
  have hsplit : P.Splits :=
    splits_of_im_eq_zero hP0 fun z hz => (rootsInNegRay_of_isFinitePFPoly hP z hz).1
  refine ⟨P.roots.map fun r => -r⁻¹, fun t ht => pos_of_mem_edreiParams hP ht, ?_,
    eq_prod_one_add_roots hP⟩
  rw [Multiset.card_map, Polynomial.splits_iff_card_roots.mp hsplit]

/-- **The Schoenberg--Edrei sum in the finite case.**  For a finite Pólya-frequency polynomial the
parameters of its Edrei form sum to its linear coefficient, exactly. -/
theorem sum_eq_coeff_one_of_isFinitePFPoly {P : Polynomial ℝ} (hP : IsFinitePFPoly P) :
    ∃ a : Multiset ℝ, (∀ t ∈ a, 0 < t) ∧ Multiset.card a = P.natDegree ∧
      P = (a.map fun t => 1 + Polynomial.C t * Polynomial.X).prod ∧ a.sum = P.coeff 1 := by
  obtain ⟨a, hpos, hcard, hfac⟩ := exists_prod_one_add_of_isFinitePFPoly hP
  exact ⟨a, hpos, hcard, hfac, by rw [hfac, coeff_one_prod_one_add]⟩

/-- The explicit form: the reciprocal zeros of a finite Pólya-frequency symbol sum to its linear
coefficient. -/
theorem sum_inv_roots_eq_coeff_one {P : Polynomial ℝ} (hP : IsFinitePFPoly P) :
    (P.roots.map fun r => -r⁻¹).sum = P.coeff 1 := by
  conv_rhs => rw [eq_prod_one_add_roots hP]
  rw [coeff_one_prod_one_add]

/-! ### What one coefficient controls -/

/-- **The zero-free disc.**  Every zero of a finite Pólya-frequency symbol has `|r| ≥ 1/d₁`. -/
theorem inv_abs_isRoot_le_coeff_one {P : Polynomial ℝ} (hP : IsFinitePFPoly P)
    {r : ℝ} (hr : P.IsRoot r) : |r|⁻¹ ≤ P.coeff 1 := by
  have hP0 : P ≠ 0 := by
    intro h
    rw [h] at hP
    simpa using hP.one
  have hmem : r ∈ P.roots := (Polynomial.mem_roots hP0).mpr hr
  have hmem' : -r⁻¹ ∈ P.roots.map fun r => -r⁻¹ := Multiset.mem_map_of_mem _ hmem
  have hrn : r < 0 := isRoot_neg_of_isFinitePFPoly hP hr
  have habs : |r|⁻¹ = -r⁻¹ := by
    rw [abs_of_neg hrn]
    field_simp
  rw [habs, ← sum_inv_roots_eq_coeff_one hP]
  exact Multiset.single_le_sum (fun t ht => (pos_of_mem_edreiParams hP ht).le) _ hmem'

/-- `1 + ∑ tᵢ ≤ ∏(1 + tᵢ)` for a multiset of nonnegative terms. -/
theorem one_add_sum_le_prod_multiset {a : Multiset ℝ} (h : ∀ t ∈ a, 0 ≤ t) :
    1 + a.sum ≤ (a.map fun t => 1 + t).prod := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons t a ih =>
      have ht : 0 ≤ t := h t (Multiset.mem_cons_self _ _)
      have ha : ∀ u ∈ a, 0 ≤ u := fun u hu => h u (Multiset.mem_cons_of_mem hu)
      have hprod : 0 ≤ (a.map fun t => 1 + t).prod :=
        Multiset.prod_nonneg fun x hx => by
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hx
          linarith [ha u hu]
      have hsum : 0 ≤ a.sum :=
        Multiset.sum_nonneg fun x hx => ha x hx
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      nlinarith [ih ha]

/-- **The Schoenberg bound in the finite case.**  `1 + d₁ ≤ D(1)`: the linear coefficient is
dominated by the value of the symbol at one. -/
theorem one_add_coeff_one_le_eval_one {P : Polynomial ℝ} (hP : IsFinitePFPoly P) :
    1 + P.coeff 1 ≤ P.eval 1 := by
  have hval : P.eval 1 = ((P.roots.map fun r => -r⁻¹).map fun t => 1 + t).prod := by
    conv_lhs => rw [eq_prod_one_add_roots hP]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ => by simp)
  rw [hval, ← sum_inv_roots_eq_coeff_one hP]
  exact one_add_sum_le_prod_multiset fun t ht => (pos_of_mem_edreiParams hP ht).le

/-! ### The linear coefficient is a derivative -/

variable {d : ℕ → ℝ} {f : ℂ → ℂ}

/-- The constant coefficient is the value at the origin. -/
theorem IsCoeffOf.eval_zero (h : IsCoeffOf d f) : f 0 = (d 0 : ℂ) := by
  have h1 : HasSum (fun n : ℕ => (d n : ℂ) * 0 ^ n) (f 0) := h 0
  have h2 : HasSum (fun n : ℕ => (d n : ℂ) * 0 ^ n) ((d 0 : ℂ) * 0 ^ 0) :=
    hasSum_single 0 fun n hn => by simp [zero_pow hn]
  simpa using h1.unique h2

/-- A sequence summable at `z = 1` is bounded. -/
theorem IsCoeffOf.exists_bound (h : IsCoeffOf d f) : ∃ C : ℝ, ∀ n, ‖(d n : ℂ)‖ ≤ C := by
  have h1 : HasSum (fun n : ℕ => (d n : ℂ) * (1 : ℂ) ^ n) (f 1) := h 1
  simp only [one_pow, mul_one] at h1
  obtain ⟨C, hC⟩ := (h1.summable.tendsto_atTop_zero.norm).bddAbove_range
  exact ⟨C, fun n => hC ⟨n, rfl⟩⟩

/-- **The coefficient sequence is the Taylor series at the origin.** -/
theorem IsCoeffOf.hasFPowerSeriesAt (h : IsCoeffOf d f) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n => (d n : ℂ)) 0 := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n => (d n : ℂ)) with hp
  obtain ⟨C, hC⟩ := h.exists_bound
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p C fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm]
    simpa using hC n
  have hpos : 0 < p.radius := lt_of_lt_of_le (by norm_num) hrad
  have hball : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hpos
  refine hball.hasFPowerSeriesAt.congr ?_
  have hnhds : Metric.eball (0 : ℂ) p.radius ∈ nhds (0 : ℂ) :=
    Metric.eball_mem_nhds _ hpos
  filter_upwards [hnhds] with y hy
  have h1 : HasSum (fun n => p n fun _ => y) (p.sum (0 + y)) := hball.hasSum hy
  rw [zero_add] at h1
  have h2 : HasSum (fun n => p n fun _ => y) (f y) := by
    refine (h y).congr_fun fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact h1.unique h2

/-- **The linear coefficient is the derivative at the origin.** -/
theorem IsCoeffOf.deriv_zero (h : IsCoeffOf d f) : deriv f 0 = (d 1 : ℂ) := by
  rw [h.hasFPowerSeriesAt.deriv, FormalMultilinearSeries.ofScalars_apply_eq]
  simp

/-- **The logarithmic derivative at the origin is `d₁/d₀`.** -/
theorem IsCoeffOf.logDeriv_zero (h : IsCoeffOf d f) (hd0 : d 0 = 1) :
    logDeriv f 0 = (d 1 : ℂ) := by
  rw [logDeriv_apply, h.deriv_zero, h.eval_zero, hd0]
  simp

/-! ### The Edrei form and its Schoenberg--Edrei sum -/

/-- The Edrei form `e^{γz} ∏(1 + αᵢ z) / ∏(1 - βⱼ z)`, written through canonical products at the
zeros `-1/αᵢ` and the poles `1/βⱼ`. -/
noncomputable def edreiForm (γ : ℝ) (α β : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((γ : ℂ) * z) * Shields.canonicalProduct (fun i => ((-(α i)⁻¹ : ℝ) : ℂ)) z
    / Shields.canonicalProduct (fun j => (((β j)⁻¹ : ℝ) : ℂ)) z

/-- Every factor is `1` at the origin. -/
theorem edreiForm_zero (γ : ℝ) (α β : ℕ → ℝ) : edreiForm γ α β 0 = 1 := by
  simp [edreiForm, Shields.canonicalProduct]

/-- **The Schoenberg--Edrei sum is the Edrei form's logarithmic derivative at the origin.** -/
theorem logDeriv_edreiForm_zero {γ : ℝ} {α β : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hαs : Summable α) (hβs : Summable β) :
    logDeriv (edreiForm γ α β) 0 = ((γ + ∑' i, α i + ∑' j, β j : ℝ) : ℂ) := by
  set a : ℕ → ℂ := fun i => ((-(α i)⁻¹ : ℝ) : ℂ) with hadef
  set b : ℕ → ℂ := fun j => (((β j)⁻¹ : ℝ) : ℂ) with hbdef
  have ha0 : ∀ i, a i ≠ 0 := fun i => by
    simp only [hadef, ne_eq, Complex.ofReal_eq_zero, neg_eq_zero, inv_eq_zero]
    exact (hα i).ne'
  have hb0 : ∀ j, b j ≠ 0 := fun j => by
    simp only [hbdef, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact (hβ j).ne'
  have hanorm : ∀ i, ‖a i‖⁻¹ = α i := fun i => by
    rw [hadef]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (hα i)), inv_inv]
  have hbnorm : ∀ j, ‖b j‖⁻¹ = β j := fun j => by
    rw [hbdef]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hβ j)), inv_inv]
  have has : Summable fun i => ‖a i‖⁻¹ := by simpa only [hanorm] using hαs
  have hbs : Summable fun j => ‖b j‖⁻¹ := by simpa only [hbnorm] using hβs
  set Px : ℂ → ℂ := Shields.canonicalProduct a with hPx
  set Py : ℂ → ℂ := Shields.canonicalProduct b with hPy
  have hPx0 : Px 0 ≠ 0 := Shields.canonicalProduct_ne_zero ha0 has ha0
  have hPy0 : Py 0 ≠ 0 := Shields.canonicalProduct_ne_zero hb0 hbs hb0
  have hPxd : DifferentiableAt ℂ Px 0 := Shields.differentiable_canonicalProduct has 0
  have hPyd : DifferentiableAt ℂ Py 0 := Shields.differentiable_canonicalProduct hbs 0
  have hE0 : Complex.exp ((γ : ℂ) * 0) ≠ 0 := Complex.exp_ne_zero _
  have hEd : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((γ : ℂ) * w)) 0 :=
    ((differentiableAt_id.const_mul _).cexp)
  have hElog : logDeriv (fun w : ℂ => Complex.exp ((γ : ℂ) * w)) 0 = (γ : ℂ) := by
    have hd : HasDerivAt (fun w : ℂ => Complex.exp ((γ : ℂ) * w))
        (Complex.exp ((γ : ℂ) * 0) * (γ : ℂ)) 0 := by
      simpa [mul_comm] using ((hasDerivAt_id (0 : ℂ)).const_mul ((γ : ℂ))).cexp
    rw [logDeriv_apply, hd.deriv]
    field_simp
  have hsplit : logDeriv (edreiForm γ α β) 0
      = (logDeriv (fun w : ℂ => Complex.exp ((γ : ℂ) * w)) 0 + logDeriv Px 0) - logDeriv Py 0 := by
    rw [show (edreiForm γ α β) = fun w : ℂ => (Complex.exp ((γ : ℂ) * w) * Px w) / Py w from rfl,
      logDeriv_fun_div (f := fun w : ℂ => Complex.exp ((γ : ℂ) * w) * Px w) (g := Py) 0
        (mul_ne_zero hE0 hPx0) hPy0 (hEd.mul hPxd) hPyd,
      logDeriv_fun_mul (f := fun w : ℂ => Complex.exp ((γ : ℂ) * w)) (g := Px) 0 hE0 hPx0 hEd hPxd]
  have hxlog : logDeriv Px 0 = ((∑' i, α i : ℝ) : ℂ) := by
    rw [hPx, Shields.logDeriv_canonicalProduct ha0 has ha0]
    have hterm : ∀ n, (a n - 0)⁻¹ = ((-(α n) : ℝ) : ℂ) := fun n => by
      rw [sub_zero, hadef]
      push_cast
      rw [inv_neg, inv_inv]
    rw [tsum_congr hterm, ← Complex.ofReal_tsum, tsum_neg, Complex.ofReal_neg, neg_neg]
  have hylog : logDeriv Py 0 = (-(∑' j, β j : ℝ) : ℂ) := by
    rw [hPy, Shields.logDeriv_canonicalProduct hb0 hbs hb0]
    have hterm : ∀ n, (b n - 0)⁻¹ = ((β n : ℝ) : ℂ) := fun n => by
      rw [sub_zero, hbdef]
      push_cast
      rw [inv_inv]
    rw [tsum_congr hterm, ← Complex.ofReal_tsum]
  rw [hsplit, hElog, hxlog, hylog]
  push_cast
  ring

/-- **The Schoenberg--Edrei sum is the symbol's linear coefficient.**

Against the Edrei representation, `γ + ∑ αᵢ + ∑ βⱼ` is not merely finite: it *equals* `d₁`.  The
summability of the family is therefore controlled by a single coefficient of the symbol. -/
theorem sum_eq_coeff_one_of_edreiForm {d : ℕ → ℝ} {γ : ℝ} {α β : ℕ → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hαs : Summable α) (hβs : Summable β)
    (hd : IsCoeffOf d (edreiForm γ α β)) :
    γ + ∑' i, α i + ∑' j, β j = d 1 := by
  have hd0 : d 0 = 1 := by
    have := hd.eval_zero
    rw [edreiForm_zero] at this
    exact_mod_cast this.symm
  have h := hd.logDeriv_zero hd0
  rw [logDeriv_edreiForm_zero hα hβ hαs hβs] at h
  exact_mod_cast h

/-! ### Summability as a conclusion -/

/-- **A convergent product of `1 + αᵢ` forces `∑ αᵢ` to converge.**  The partial products increase
to the value of the product, so they are bounded, and `1 + ∑ αᵢ ≤ ∏(1 + αᵢ)` does the rest. -/
theorem summable_of_multipliable_one_add {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i)
    (h : Multipliable fun i => 1 + α i) : Summable α := by
  obtain ⟨L, hL⟩ := h
  have hmono : Monotone fun n => ∏ i ∈ Finset.range n, (1 + α i) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun i _ => by linarith [hα i]) (by linarith [hα n])
  exact summable_of_bounded_prod_one_add hα (hmono.ge_of_tendsto hL.tendsto_prod_nat)

/-- **The Schoenberg--Edrei sum from a representation whose products merely converge.**

Nothing about the family is assumed summable: the hypothesis is that the two products converge at
`z = 1`, which is what "the symbol has this form" asserts.  Summability and the exact value both
come out. -/
theorem summable_and_sum_eq_coeff_one_of_edreiForm {d : ℕ → ℝ} {γ : ℝ} {α β : ℕ → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hαm : Multipliable fun i => 1 + α i) (hβm : Multipliable fun j => 1 + β j)
    (hd : IsCoeffOf d (edreiForm γ α β)) :
    Summable α ∧ Summable β ∧ γ + ∑' i, α i + ∑' j, β j = d 1 := by
  have hαs : Summable α := summable_of_multipliable_one_add (fun i => (hα i).le) hαm
  have hβs : Summable β := summable_of_multipliable_one_add (fun j => (hβ j).le) hβm
  exact ⟨hαs, hβs, sum_eq_coeff_one_of_edreiForm hα hβ hαs hβs hd⟩

/-- **`PickInfinite`'s hypothesis shape, as a conclusion.**  The zeros `-1/αᵢ` and poles `1/βⱼ` of
the Edrei form have summable reciprocal moduli. -/
theorem summable_inv_norm_of_edreiForm {α β : ℕ → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hαm : Multipliable fun i => 1 + α i) (hβm : Multipliable fun j => 1 + β j) :
    (Summable fun i => ‖((-(α i)⁻¹ : ℝ) : ℂ)‖⁻¹) ∧
      (Summable fun j => ‖(((β j)⁻¹ : ℝ) : ℂ)‖⁻¹) := by
  have hαs : Summable α := summable_of_multipliable_one_add (fun i => (hα i).le) hαm
  have hβs : Summable β := summable_of_multipliable_one_add (fun j => (hβ j).le) hβm
  constructor
  · refine hαs.congr fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (hα i)), inv_inv]
  · refine hβs.congr fun j => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hβ j)), inv_inv]

/-- **One coefficient bounds the whole family.**  With `γ ≥ 0` every part of the Schoenberg--Edrei
sum is at most `d₁`. -/
theorem tsum_le_coeff_one_of_edreiForm {d : ℕ → ℝ} {γ : ℝ} {α β : ℕ → ℝ} (hγ : 0 ≤ γ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hαs : Summable α) (hβs : Summable β)
    (hd : IsCoeffOf d (edreiForm γ α β)) :
    ∑' i, α i ≤ d 1 ∧ ∑' j, β j ≤ d 1 := by
  have hsum := sum_eq_coeff_one_of_edreiForm hα hβ hαs hβs hd
  have hα0 : 0 ≤ ∑' i, α i := tsum_nonneg fun i => (hα i).le
  have hβ0 : 0 ≤ ∑' j, β j := tsum_nonneg fun j => (hβ j).le
  constructor <;> linarith


/-! ### Locally uniform limits of polynomials with zeros on the negative ray

`IsNegRayLimit` is a strictly weaker hypothesis than the Edrei form, and the tree supplies it
unconditionally: `isNegRayLimit_of_isFinitePFPoly` puts every locally uniform limit of finite
Pólya-frequency symbols in the class, with no representation anywhere.

The bound survives the limit.  Each approximant is `∏(1 + αᵢ z)` up to a constant, so its reciprocal
zeros sum to `p'(0)/p(0)`; the derivatives converge; and Hurwitz's theorem puts a zero of the
approximant in a small disc about each zero of the limit.  The order is *finite subset first, then
supremum* --- the zeros are never matched globally, and no multiplicity bookkeeping is needed,
because a finite set of distinct zeros of the limit sits in disjoint discs and so captures distinct
zeros of the approximant.
-/

/-- On the ray, away from the origin, the reciprocal zero is the positive real `‖r‖⁻¹`. -/
theorem neg_inv_eq_inv_norm_of_mem_negRay {r : ℂ} (hr : r ∈ negRay) (hr0 : r ≠ 0) :
    -r⁻¹ = ((‖r‖⁻¹ : ℝ) : ℂ) := by
  obtain ⟨him, hre⟩ := hr
  have hlt : r.re < 0 := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext (by simp [h]) (by simp [him])) hr0
  have hrr : r = ((r.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hnorm : ‖r‖ = -r.re := by
    rw [hrr, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_neg hlt]
  rw [hnorm]
  conv_lhs => rw [hrr]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_neg]
  norm_num

/-- The sum of a real multiset cast into `ℂ`. -/
theorem sum_map_ofReal (M : Multiset ℝ) :
    (M.map fun t : ℝ => (t : ℂ)).sum = ((M.sum : ℝ) : ℂ) := by
  refine Multiset.induction_on M (by simp) ?_
  intro a M ih
  simp [ih]

/-- The real part of the sum of a real multiset cast into `ℂ`. -/
theorem re_sum_map_ofReal (M : Multiset ℝ) :
    ((M.map fun t : ℝ => (t : ℂ)).sum).re = M.sum := by
  refine Multiset.induction_on M (by simp) ?_
  intro a M ih
  simp [ih]

/-- A sum over the distinct values of a multiset is at most the sum with multiplicity. -/
theorem sum_toFinset_le_sum_multiset {M : Multiset ℂ} {g : ℂ → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ y ∈ M.toFinset, g y ≤ (M.map g).sum := by
  rw [Finset.sum_multiset_map_count]
  refine Finset.sum_le_sum fun y hy => ?_
  have h1 : 1 ≤ M.count y := Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hy)
  have h1' : (1 : ℝ) ≤ (M.count y : ℝ) := by exact_mod_cast h1
  rw [nsmul_eq_mul]
  nlinarith [hg y]

/-- **The linear coefficient is the sum of the reciprocal moduli**, as an identity in `ℂ`: for a
polynomial with all zeros on the closed negative ray and normalized at the origin, `p₁` is the cast
of a real number, so it carries no imaginary part to discard. -/
theorem coeff_one_eq_ofReal_sum_inv_norm {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 = 1) :
    q.coeff 1 = (((q.roots.map fun r => ‖r‖⁻¹).sum : ℝ) : ℂ) := by
  have hne : ∀ r ∈ q.roots, r ≠ 0 := by
    intro r hr hr0
    have hev : q.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [hr0, ← Polynomial.coeff_zero_eq_eval_zero, h0] at hev
    exact one_ne_zero hev
  rw [coeff_one_eq_sum_neg_inv_roots (IsAlgClosed.splits q) h0]
  rw [Multiset.map_congr rfl (g := fun r => ((‖r‖⁻¹ : ℝ) : ℂ))
    fun r hr => neg_inv_eq_inv_norm_of_mem_negRay
      (hray r (Polynomial.isRoot_of_mem_roots hr)) (hne r hr)]
  rw [show (q.roots.map fun r => ((‖r‖⁻¹ : ℝ) : ℂ))
    = (q.roots.map fun r => ‖r‖⁻¹).map (fun t : ℝ => (t : ℂ)) by rw [Multiset.map_map]; rfl]
  exact sum_map_ofReal _

/-- **The linear coefficient is the sum of the reciprocal moduli.**  For a polynomial with all
zeros on the closed negative ray and normalized at the origin, `p₁` is real and counts the zeros
with multiplicity. -/
theorem coeff_one_re_eq_sum_inv_norm {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 = 1) :
    (q.coeff 1).re = (q.roots.map fun r => ‖r‖⁻¹).sum := by
  have hne : ∀ r ∈ q.roots, r ≠ 0 := by
    intro r hr hr0
    have hev : q.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [hr0, ← Polynomial.coeff_zero_eq_eval_zero, h0] at hev
    exact one_ne_zero hev
  rw [coeff_one_eq_sum_neg_inv_roots (IsAlgClosed.splits q) h0]
  rw [Multiset.map_congr rfl (g := fun r => ((‖r‖⁻¹ : ℝ) : ℂ))
    fun r hr => neg_inv_eq_inv_norm_of_mem_negRay
      (hray r (Polynomial.isRoot_of_mem_roots hr)) (hne r hr)]
  rw [show (q.roots.map fun r => ((‖r‖⁻¹ : ℝ) : ℂ))
    = (q.roots.map fun r => ‖r‖⁻¹).map (fun t : ℝ => (t : ℂ)) by rw [Multiset.map_map]; rfl]
  exact re_sum_map_ofReal _

/-- **The polynomial bound.**  For a polynomial with all zeros on the closed negative ray and
normalized at the origin, any finite set of its zeros has `∑ ‖y‖⁻¹ ≤ p₁`. -/
theorem sum_inv_norm_le_coeff_one_of_rootsInNegRay {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 = 1)
    {T : Finset ℂ} (hT : ∀ y ∈ T, q.eval y = 0) :
    ∑ y ∈ T, ‖y‖⁻¹ ≤ (q.coeff 1).re := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  rw [coeff_one_re_eq_sum_inv_norm hray h0]
  have hsub : T ⊆ q.roots.toFinset := by
    intro y hy
    exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hq0, hT y hy⟩)
  calc ∑ y ∈ T, ‖y‖⁻¹
      ≤ ∑ y ∈ q.roots.toFinset, ‖y‖⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by positivity
    _ ≤ (q.roots.map fun r => ‖r‖⁻¹).sum := sum_toFinset_le_sum_multiset fun y => by positivity

/-- The same bound without the normalization, through the ratio `p₁/p₀`. -/
theorem sum_inv_norm_le_coeff_ratio_of_rootsInNegRay {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 ≠ 0)
    {T : Finset ℂ} (hT : ∀ y ∈ T, q.eval y = 0) :
    ∑ y ∈ T, ‖y‖⁻¹ ≤ (q.coeff 1 / q.coeff 0).re := by
  set c : ℂ := q.coeff 0 with hc
  set P : Polynomial ℂ := Polynomial.C c⁻¹ * q with hP
  have hPray : RootsInNegRay P := by
    intro z hz
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with h | h
    · exact absurd h (inv_ne_zero h0)
    · exact hray z h
  have hP0 : P.coeff 0 = 1 := by
    rw [hP, Polynomial.coeff_C_mul, ← hc, inv_mul_cancel₀ h0]
  have hP1 : P.coeff 1 = q.coeff 1 / c := by
    rw [hP, Polynomial.coeff_C_mul, div_eq_inv_mul]
  have hPT : ∀ y ∈ T, P.eval y = 0 := by
    intro y hy
    rw [hP, Polynomial.eval_mul, hT y hy, mul_zero]
  have := sum_inv_norm_le_coeff_one_of_rootsInNegRay hPray hP0 hPT
  rwa [hP1] at this

/-- The ratio form of the coefficient identity, in `ℂ`: `p₁/p₀` is the cast of a real number. -/
theorem coeff_ratio_eq_ofReal_sum_inv_norm {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 ≠ 0) :
    q.coeff 1 / q.coeff 0 = (((q.roots.map fun r => ‖r‖⁻¹).sum : ℝ) : ℂ) := by
  set c : ℂ := q.coeff 0 with hc
  set P : Polynomial ℂ := Polynomial.C c⁻¹ * q with hP
  have hPray : RootsInNegRay P := by
    intro z hz
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with h | h
    · exact absurd h (inv_ne_zero h0)
    · exact hray z h
  have hP0 : P.coeff 0 = 1 := by
    rw [hP, Polynomial.coeff_C_mul, ← hc, inv_mul_cancel₀ h0]
  have hP1 : P.coeff 1 = q.coeff 1 / c := by
    rw [hP, Polynomial.coeff_C_mul, div_eq_inv_mul]
  have hroots : P.roots = q.roots := by
    rw [hP, Polynomial.roots_C_mul _ (inv_ne_zero h0)]
  rw [← hroots, ← hP1]
  exact coeff_one_eq_ofReal_sum_inv_norm hPray hP0

/-- The approximants' values at the origin converge to the limit's, hence are eventually
nonzero. -/
theorem tendsto_coeff_zero_of_negRayLimit {f : ℂ → ℂ} {p : ℕ → Polynomial ℂ}
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f Filter.atTop) (hf0 : f 0 = 1) :
    Filter.Tendsto (fun n => (p n).coeff 0) Filter.atTop (nhds (1 : ℂ)) := by
  have h := (tendstoLocallyUniformlyOn_univ.mpr hconv).tendsto_at (Set.mem_univ (0 : ℂ))
  rw [hf0] at h
  simpa [Polynomial.coeff_zero_eq_eval_zero] using h

/-- The normalized linear coefficients converge to the limit's derivative at the origin. -/
theorem tendsto_coeff_ratio_of_negRayLimit {f : ℂ → ℂ} {p : ℕ → Polynomial ℂ}
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f Filter.atTop) (hf0 : f 0 = 1) :
    Filter.Tendsto (fun n => (p n).coeff 1 / (p n).coeff 0) Filter.atTop (nhds (deriv f 0)) := by
  have hder : Filter.Tendsto (fun n => (p n).coeff 1) Filter.atTop (nhds (deriv f 0)) := by
    have h := (tendstoLocallyUniformlyOn_univ.mpr
      (Shields.tendstoLocallyUniformly_derivative hconv)).tendsto_at (Set.mem_univ (0 : ℂ))
    have heq : ∀ n, (Polynomial.derivative (p n)).eval 0 = (p n).coeff 1 := by
      intro n
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    simpa only [heq] using h
  have h := hder.div (tendsto_coeff_zero_of_negRayLimit hconv hf0) one_ne_zero
  rwa [div_one] at h

/-- The real parts converge too. -/
theorem tendsto_coeff_ratio_re_of_negRayLimit {f : ℂ → ℂ} {p : ℕ → Polynomial ℂ}
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f Filter.atTop) (hf0 : f 0 = 1) :
    Filter.Tendsto (fun n => ((p n).coeff 1 / (p n).coeff 0).re) Filter.atTop
      (nhds (deriv f 0).re) :=
  (Complex.continuous_re.tendsto _).comp (tendsto_coeff_ratio_of_negRayLimit hconv hf0)

/-- **The derivative at the origin is real.**  Every approximant's `pₙ'(0)/pₙ(0)` is the sum of the
reciprocal moduli of its roots, hence real, and the imaginary part passes to the limit. -/
theorem im_deriv_zero_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1) :
    (deriv f 0).im = 0 := by
  obtain ⟨p, hray, hconv⟩ := hf
  have him : Filter.Tendsto (fun n => ((p n).coeff 1 / (p n).coeff 0).im) Filter.atTop
      (nhds (deriv f 0).im) :=
    (Complex.continuous_im.tendsto _).comp (tendsto_coeff_ratio_of_negRayLimit hconv hf0)
  have hev : ∀ᶠ n in Filter.atTop, ((p n).coeff 1 / (p n).coeff 0).im = 0 := by
    filter_upwards [(tendsto_coeff_zero_of_negRayLimit hconv hf0).eventually_ne one_ne_zero]
      with n hn
    rw [coeff_ratio_eq_ofReal_sum_inv_norm (hray n) hn, Complex.ofReal_im]
  exact tendsto_nhds_unique (him.congr' hev) tendsto_const_nhds

/-- The derivative at the origin loses nothing to `Complex.re`. -/
theorem deriv_zero_eq_ofReal_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1) :
    deriv f 0 = (((deriv f 0).re : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im, im_deriv_zero_of_isNegRayLimit hf hf0]

/-- **The disc bound.**  Disjoint discs of radius `R` about a finite set of zeros of the limit, on
whose spheres the limit does not vanish, capture distinct zeros of the approximants, so the shifted
reciprocal moduli are bounded by the limit's logarithmic derivative at the origin. -/
theorem sum_inv_norm_add_le_deriv_of_negRayLimit {f : ℂ → ℂ} {p : ℕ → Polynomial ℂ}
    (hray : ∀ n, RootsInNegRay (p n))
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f Filter.atTop) (hf0 : f 0 = 1)
    {S : Finset ℂ} (hS : ∀ x ∈ S, f x = 0)
    {R : ℝ} (hR : 0 < R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * R ≤ dist x y)
    (hsph : ∀ x ∈ S, ∀ z ∈ Metric.sphere x R, f z ≠ 0) :
    ∑ x ∈ S, (‖x‖ + R)⁻¹ ≤ (deriv f 0).re := by
  have hfd : Differentiable ℂ f := IsNegRayLimit.differentiable ⟨p, hray, hconv⟩
  have hfa : AnalyticOnNhd ℂ f Set.univ := hfd.differentiableOn.analyticOnNhd isOpen_univ
  have hpa : ∀ n, AnalyticOnNhd ℂ (fun z => (p n).eval z) Set.univ := fun n =>
    (p n).differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hval := tendsto_coeff_zero_of_negRayLimit hconv hf0
  refine ge_of_tendsto (tendsto_coeff_ratio_re_of_negRayLimit hconv hf0) ?_
  -- Eventually the approximants are normalizable and Hurwitz supplies a zero in each disc.
  have hzeros : ∀ x ∈ S, ∀ᶠ n in Filter.atTop, ∃ z ∈ Metric.ball x R, (p n).eval z = 0 := by
    intro x hx
    refine Shields.eventually_exists_zero_of_tendstoUniformlyOn hR
      (hfa.mono (Set.subset_univ _)) (fun n => (hpa n).mono (Set.subset_univ _)) (hS x hx)
      (hsph x hx) ?_
    exact (tendstoLocallyUniformly_iff_forall_isCompact.mp hconv) _ (isCompact_sphere x R)
  have hne0 : ∀ᶠ n in Filter.atTop, (p n).coeff 0 ≠ 0 := hval.eventually_ne one_ne_zero
  filter_upwards [(Filter.eventually_all_finset _).mpr hzeros, hne0] with n hall hn0
  choose! y hy1 hy2 using hall
  -- The chosen zeros are distinct, because the discs are disjoint.
  have hyinj : ∀ x ∈ S, ∀ x' ∈ S, y x = y x' → x = x' := by
    intro x hx x' hx' hyy
    by_contra hxx
    have h1 : dist x (y x) < R := by
      rw [dist_comm]; exact Metric.mem_ball.mp (hy1 x hx)
    have h2 : dist (y x') x' < R := Metric.mem_ball.mp (hy1 x' hx')
    have := hsep x hx x' hx' hxx
    have hd : dist x x' ≤ dist x (y x) + dist (y x') x' := by
      rw [hyy]; exact dist_triangle _ _ _
    linarith
  -- Each chosen zero is nonzero and no farther from the origin than `‖x‖ + R`.
  have hy0 : ∀ x ∈ S, y x ≠ 0 := by
    intro x hx h
    have := hy2 x hx
    rw [h, ← Polynomial.coeff_zero_eq_eval_zero] at this
    exact hn0 this
  have hbound : ∀ x ∈ S, (‖x‖ + R)⁻¹ ≤ ‖y x‖⁻¹ := by
    intro x hx
    have hlt : ‖y x‖ < ‖x‖ + R := by
      have h := Metric.mem_ball.mp (hy1 x hx)
      rw [Complex.dist_eq] at h
      calc ‖y x‖ = ‖x + (y x - x)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖y x - x‖ := norm_add_le _ _
        _ < ‖x‖ + R := by linarith
    have hpos : (0 : ℝ) < ‖y x‖ := norm_pos_iff.mpr (hy0 x hx)
    exact inv_anti₀ hpos hlt.le
  calc ∑ x ∈ S, (‖x‖ + R)⁻¹
      ≤ ∑ x ∈ S, ‖y x‖⁻¹ := Finset.sum_le_sum hbound
    _ = ∑ t ∈ S.image y, ‖t‖⁻¹ :=
        (Finset.sum_image (f := fun t : ℂ => ‖t‖⁻¹) hyinj).symm
    _ ≤ ((p n).coeff 1 / (p n).coeff 0).re := by
        refine sum_inv_norm_le_coeff_ratio_of_rootsInNegRay (hray n) hn0 ?_
        intro t ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        exact hy2 x hx

/-- **The Schoenberg--Edrei bound from `IsNegRayLimit` alone.**  For a locally uniform limit of
polynomials with all zeros on the closed negative ray, normalized by `f(0) = 1`, every finite set of
zeros satisfies `∑ ‖xᵢ‖⁻¹ ≤ f'(0)`.  No Edrei representation and no summability hypothesis. -/
theorem sum_inv_norm_le_deriv_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1)
    {S : Finset ℂ} (hS : ∀ x ∈ S, f x = 0) :
    ∑ x ∈ S, ‖x‖⁻¹ ≤ (deriv f 0).re := by
  obtain ⟨p, hray, hconv⟩ := hf
  have hfd : Differentiable ℂ f := IsNegRayLimit.differentiable ⟨p, hray, hconv⟩
  have hfa : AnalyticOnNhd ℂ f Set.univ := hfd.differentiableOn.analyticOnNhd isOpen_univ
  -- The origin is not a zero, so every reciprocal modulus is finite.
  have hxne : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h
    have hz := hS x hx
    rw [h, hf0] at hz
    exact one_ne_zero hz
  have hxpos : ∀ x ∈ S, (0 : ℝ) < ‖x‖ := fun x hx => norm_pos_iff.mpr (hxne x hx)
  -- Each zero is isolated: the alternative is that `f` vanishes identically.
  have hiso : ∀ x ∈ S, ∃ δ > 0, ∀ z, dist z x < δ → z ≠ x → f z ≠ 0 := by
    intro x _
    rcases (hfa x (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with hzero | hisoz
    · exfalso
      have := hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ x) hzero (Set.mem_univ (0 : ℂ))
      rw [hf0] at this
      exact one_ne_zero this
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hisoz
      obtain ⟨δ, hδ, hδne⟩ := hisoz
      exact ⟨δ, hδ, fun z hz hzx => hδne hz (by simpa using hzx)⟩
  choose! δ hδpos hδne using hiso
  set C : ℝ := ∑ x ∈ S, (‖x‖⁻¹) ^ 2 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun x _ => by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- A radius small enough for every requirement at once.
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0), R < c := by
    intro c hc
    filter_upwards [_root_.Ioo_mem_nhdsGT hc] with R hR using hR.2
  have hgood : ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 < R ∧ R * C ≤ ε) ∧ (∀ x ∈ S, R < δ x) ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * R ≤ dist x y := by
    refine Filter.Eventually.and (Filter.Eventually.and self_mem_nhdsWithin ?_)
      (Filter.Eventually.and ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin, hsmall (ε / (C + 1)) (by positivity)] with R hR0 hRc
      have hR0' : (0 : ℝ) < R := hR0
      have hC1 : (0 : ℝ) < C + 1 := by linarith
      rw [lt_div_iff₀ hC1] at hRc
      nlinarith [hR0', hRc]
    · exact (Filter.eventually_all_finset _).mpr fun x hx => hsmall (δ x) (hδpos x hx)
    · refine (Filter.eventually_all_finset _).mpr fun x _ => ?_
      refine (Filter.eventually_all_finset _).mpr fun y _ => ?_
      by_cases hxy : x = y
      · exact Filter.Eventually.of_forall fun R hne => absurd hxy hne
      · have hd : (0 : ℝ) < dist x y / 2 := by
          have := dist_pos.mpr hxy
          linarith
        filter_upwards [hsmall (dist x y / 2) hd] with R hR _
        linarith
  obtain ⟨R, ⟨⟨hR0, hRC⟩, hRδ, hsep⟩⟩ := hgood.exists
  have hsph : ∀ x ∈ S, ∀ z ∈ Metric.sphere x R, f z ≠ 0 := by
    intro x hx z hz
    rw [Metric.mem_sphere] at hz
    refine hδne x hx z (by rw [hz]; exact hRδ x hx) ?_
    intro hzx
    rw [hzx, dist_self] at hz
    exact hR0.ne hz
  have hmain := sum_inv_norm_add_le_deriv_of_negRayLimit hray hconv hf0 hS hR0 hsep hsph
  -- The shift costs at most `R · ∑ ‖xᵢ‖⁻²`.
  have hshift : ∑ x ∈ S, ‖x‖⁻¹ ≤ (∑ x ∈ S, (‖x‖ + R)⁻¹) + R * C := by
    rw [hC, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have ha : (0 : ℝ) < ‖x‖ := hxpos x hx
    have hb : (0 : ℝ) < ‖x‖ + R := by linarith
    have ha' : (‖x‖ : ℝ) ≠ 0 := ha.ne'
    have hb' : (‖x‖ : ℝ) + R ≠ 0 := hb.ne'
    rw [← sub_nonneg]
    have hexp : (‖x‖ + R)⁻¹ + R * (‖x‖⁻¹) ^ 2 - ‖x‖⁻¹
        = R ^ 2 / (‖x‖ ^ 2 * (‖x‖ + R)) := by
      field_simp
      ring
    rw [hexp]
    positivity
  linarith

/-- **`PickInfinite`'s zero-side summability, discharged.**  An injective family of zeros of a
member of the negative-ray limit class has summable reciprocal moduli, with the sum bounded by
`f'(0)`. -/
theorem summable_inv_norm_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1)
    {ι : Type*} {x : ι → ℂ} (hinj : Function.Injective x) (hx : ∀ i, f (x i) = 0) :
    (Summable fun i => ‖x i‖⁻¹) ∧ ∑' i, ‖x i‖⁻¹ ≤ (deriv f 0).re := by
  have hfin : ∀ u : Finset ι, ∑ i ∈ u, ‖x i‖⁻¹ ≤ (deriv f 0).re := by
    intro u
    rw [← Finset.sum_image (f := fun t : ℂ => ‖t‖⁻¹) (s := u) (g := x)
      fun a _ b _ h => hinj h]
    refine sum_inv_norm_le_deriv_of_isNegRayLimit hf hf0 ?_
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact hx i
  have hsum : Summable fun i => ‖x i‖⁻¹ :=
    _root_.summable_of_sum_le (fun i => by positivity) hfin
  exact ⟨hsum, _root_.Real.tsum_le_of_sum_le (fun i => by positivity) hfin⟩

/-- **The bound in the symbol's own coefficients.**  For a normalized coefficient sequence whose
generating function is a negative-ray limit, every finite set of zeros satisfies `∑ ‖xᵢ‖⁻¹ ≤ d₁`. -/
theorem sum_inv_norm_le_coeff_one_of_isNegRayLimit {d : ℕ → ℝ} {f : ℂ → ℂ}
    (hd : IsCoeffOf d f) (h0 : d 0 = 1) (hf : IsNegRayLimit f)
    {S : Finset ℂ} (hS : ∀ x ∈ S, f x = 0) :
    ∑ x ∈ S, ‖x‖⁻¹ ≤ d 1 := by
  have hf0 : f 0 = 1 := by rw [hd.eval_zero, h0, Complex.ofReal_one]
  have hre : (deriv f 0).re = d 1 := by rw [hd.deriv_zero, Complex.ofReal_re]
  rw [← hre]
  exact sum_inv_norm_le_deriv_of_isNegRayLimit hf hf0 hS

/-- The summable form of the same bound. -/
theorem summable_inv_norm_le_coeff_one_of_isNegRayLimit {d : ℕ → ℝ} {f : ℂ → ℂ}
    (hd : IsCoeffOf d f) (h0 : d 0 = 1) (hf : IsNegRayLimit f)
    {ι : Type*} {x : ι → ℂ} (hinj : Function.Injective x) (hx : ∀ i, f (x i) = 0) :
    (Summable fun i => ‖x i‖⁻¹) ∧ ∑' i, ‖x i‖⁻¹ ≤ d 1 := by
  have hf0 : f 0 = 1 := by rw [hd.eval_zero, h0, Complex.ofReal_one]
  have hre : (deriv f 0).re = d 1 := by rw [hd.deriv_zero, Complex.ofReal_re]
  obtain ⟨hsum, hle⟩ := summable_inv_norm_of_isNegRayLimit hf hf0 hinj hx
  exact ⟨hsum, hre ▸ hle⟩

/-- **Summability of the zero side from finite Pólya-frequency approximants alone.**  No Edrei
representation, no summability hypothesis, and no appeal to Schoenberg--Edrei: a locally uniform
limit of finite Pólya-frequency symbols with `d₀ = 1` has `∑ ‖xᵢ‖⁻¹ ≤ d₁` over its zeros. -/
theorem summable_inv_norm_of_isFinitePFPolyLimit {d : ℕ → ℝ} {f : ℂ → ℂ}
    {q : ℕ → Polynomial ℝ} (hq : ∀ n, IsFinitePFPoly (q n))
    (hconv : TendstoLocallyUniformly
      (fun n z => ((q n).map (algebraMap ℝ ℂ)).eval z) f Filter.atTop)
    (hd : IsCoeffOf d f) (h0 : d 0 = 1)
    {ι : Type*} {x : ι → ℂ} (hinj : Function.Injective x) (hx : ∀ i, f (x i) = 0) :
    (Summable fun i => ‖x i‖⁻¹) ∧ ∑' i, ‖x i‖⁻¹ ≤ d 1 :=
  summable_inv_norm_le_coeff_one_of_isNegRayLimit hd h0
    (isNegRayLimit_of_isFinitePFPoly hq hconv) hinj hx

/-! ### Zeros counted with multiplicity

`PickInfinite` weighs each zero by its multiplicity, so the bound above --- one term per distinct
zero --- is not yet the summability hypothesis it takes.  Rouché supplies the bookkeeping: a disc
carrying a zero of `f` of order `m` carries exactly `m` zeros of every late approximant, counted the
same way, and the approximant's own linear coefficient already counts its zeros with
multiplicity. -/

/-- The ratio form of the coefficient identity. -/
theorem coeff_ratio_re_eq_sum_inv_norm {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 ≠ 0) :
    (q.coeff 1 / q.coeff 0).re = (q.roots.map fun r => ‖r‖⁻¹).sum := by
  set c : ℂ := q.coeff 0 with hc
  set P : Polynomial ℂ := Polynomial.C c⁻¹ * q with hP
  have hPray : RootsInNegRay P := by
    intro z hz
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with h | h
    · exact absurd h (inv_ne_zero h0)
    · exact hray z h
  have hP0 : P.coeff 0 = 1 := by
    rw [hP, Polynomial.coeff_C_mul, ← hc, inv_mul_cancel₀ h0]
  have hP1 : P.coeff 1 = q.coeff 1 / c := by
    rw [hP, Polynomial.coeff_C_mul, div_eq_inv_mul]
  have hroots : P.roots = q.roots := by
    rw [hP, Polynomial.roots_C_mul _ (inv_ne_zero h0)]
  rw [← hroots, ← hP1]
  exact coeff_one_re_eq_sum_inv_norm hPray hP0

/-- Enumerating a list by index reproduces its product. -/
theorem prod_range_getD {M : Type*} [CommMonoid M] (l : List ℂ) (g : ℂ → M) :
    ∏ j ∈ Finset.range l.length, g (l.getD j 0) = (l.map g).prod := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.prod_cons, ih]
    exact mul_comm _ _

/-- **A polynomial factors on a disc whose boundary circle avoids its zeros**, and the count is the
number of roots strictly inside, taken with multiplicity. -/
theorem exists_factoredOn_polynomial {q : Polynomial ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere c R, q.eval z ≠ 0) :
    ∃ a G, Shields.FactoredOn (fun z => q.eval z) c R
      (Multiset.card (q.roots.filter fun r => dist r c < R)) a G := by
  classical
  have hq0 : q ≠ 0 := by
    intro h
    refine hsph (c + R) ?_ (by simp [h])
    simp [abs_of_pos hR]
  set M := q.roots.filter (fun r => dist r c < R) with hM
  set N := q.roots.filter (fun r => ¬ dist r c < R) with hN
  set Q : Polynomial ℂ :=
    Polynomial.C q.leadingCoeff * (N.map fun r => Polynomial.X - Polynomial.C r).prod with hQ
  have hMlen : M.toList.length = Multiset.card M := Multiset.length_toList M
  have hQeval : ∀ z : ℂ, Q.eval z = q.leadingCoeff * (N.map fun r => z - r).prod := by
    intro z
    rw [hQ]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  refine ⟨fun j => M.toList.getD j 0, fun z => Q.eval z, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hjl : j < M.toList.length := by rw [hMlen]; exact hj
    have hmem : M.toList.getD j 0 ∈ M := by
      rw [← Multiset.mem_toList, List.getD_eq_getElem _ _ hjl]
      exact List.getElem_mem hjl
    rw [hM, Multiset.mem_filter] at hmem
    exact Metric.mem_ball.mpr hmem.2
  · exact (Q.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  · intro z hz hzero
    rw [hQeval z, mul_eq_zero] at hzero
    rcases hzero with h | h
    · exact Polynomial.leadingCoeff_ne_zero.mpr hq0 h
    · obtain ⟨t, ht⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
      have htN : t ∈ N := ht.1
      have hzt : z = t := sub_eq_zero.mp ht.2
      rw [hN, Multiset.mem_filter] at htN
      have hle : dist t c ≤ R := by rw [← hzt]; exact Metric.mem_closedBall.mp hz
      have hge : R ≤ dist t c := not_lt.mp htN.2
      exact hsph t (Metric.mem_sphere.mpr (le_antisymm hle hge))
        (Polynomial.isRoot_of_mem_roots htN.1)
  · intro z
    have hcard : q.roots.card = q.natDegree := Polynomial.splits_iff_card_roots.mp
      (IsAlgClosed.splits q)
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    have hMN : M + N = q.roots := Multiset.filter_add_not _ _
    have hprod : (∏ j ∈ Finset.range (Multiset.card M), (z - M.toList.getD j 0))
        = (M.map fun r => z - r).prod := by
      rw [← hMlen, prod_range_getD]
      conv_rhs => rw [← Multiset.coe_toList M]
      simp
    have hev : q.eval z
        = q.leadingCoeff * ((M.map fun r => z - r).prod * (N.map fun r => z - r).prod) := by
      conv_lhs => rw [← hfac]
      rw [← hMN]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [hprod, hQeval z, hev]
    ring

/-- **The factorization count is unique.**  Two factorizations of the same function on the same
closed disc display the same number of zeros. -/
theorem factoredOn_card_eq {F : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (Metric.closedBall c R))
    {n n' : ℕ} {a a' : ℕ → ℂ} {G G' : ℂ → ℂ}
    (h : Shields.FactoredOn F c R n a G) (h' : Shields.FactoredOn F c R n' a' G') : n = n' := by
  have hsph : ∀ z ∈ Metric.sphere c R, F z ≠ 0 := by
    intro z hz hzero
    obtain ⟨j, hj, hja⟩ := (h.eq_zero_iff (Metric.sphere_subset_closedBall hz)).mp hzero
    have hball := h.mem_ball j hj
    rw [hja, Metric.mem_ball, Metric.mem_sphere.mp hz] at hball
    exact lt_irrefl _ hball
  have h'' : Shields.FactoredOn (fun w => F w + (fun _ : ℂ => (0 : ℂ)) w) c R n' a' G' :=
    h'.congr fun z => by simp
  refine Shields.rouche hR hF analyticOnNhd_const ?_ h h''
  intro z hz
  simpa using norm_pos_iff.mpr (hsph z hz)

/-- **A polynomial's zeros in a disc, counted with multiplicity, match the limit's.**  This is the
counting form of Hurwitz's theorem, read off the two factorizations. -/
theorem card_filter_roots_eq_of_factoredOn {q : Polynomial ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    {n : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ} (h : Shields.FactoredOn (fun z => q.eval z) c R n a G) :
    Multiset.card (q.roots.filter fun r => dist r c < R) = n := by
  classical
  have hsph : ∀ z ∈ Metric.sphere c R, q.eval z ≠ 0 := by
    intro z hz hzero
    obtain ⟨j, hj, hja⟩ := (h.eq_zero_iff (Metric.sphere_subset_closedBall hz)).mp hzero
    have hball := h.mem_ball j hj
    rw [hja, Metric.mem_ball, Metric.mem_sphere.mp hz] at hball
    exact lt_irrefl _ hball
  obtain ⟨a', G', h'⟩ := exists_factoredOn_polynomial hR hsph
  exact factoredOn_card_eq hR
    ((q.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _))
    h' h

/-- Filtering a multiset over pairwise separated discs keeps the parts disjoint, so together they
are at most the whole. -/
theorem sum_filter_ball_le {S : Finset ℂ} (W : Multiset ℂ) {R : ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * R ≤ dist x y) :
    ∑ x ∈ S, W.filter (fun r => dist r x < R) ≤ W := by
  classical
  refine Multiset.le_iff_count.mpr fun w => ?_
  rw [Multiset.count_sum']
  by_cases hex : ∃ x ∈ S, dist w x < R
  · obtain ⟨x, hxS, hx⟩ := hex
    have hzero : ∀ b ∈ S, b ≠ x → Multiset.count w (W.filter fun r => dist r b < R) = 0 := by
      intro b hb hbx
      rw [Multiset.count_filter, ite_eq_right]
      intro hwb
      have hsp := hsep b hb x hxS hbx
      have htri : dist b x ≤ dist b w + dist w x := dist_triangle _ _ _
      rw [dist_comm b w] at htri
      linarith
    rw [Finset.sum_eq_single_of_mem x hxS hzero, Multiset.count_filter, ite_eq_left hx]
  · have hex' : ∀ x ∈ S, R ≤ dist w x := by
      intro x hx
      by_contra hlt
      exact hex ⟨x, hx, not_le.mp hlt⟩
    have hall : ∀ x ∈ S, Multiset.count w (W.filter fun r => dist r x < R) = 0 := by
      intro x hx
      rw [Multiset.count_filter, ite_eq_right (not_lt.mpr (hex' x hx))]
    rw [Finset.sum_congr rfl hall]
    simp

/-- Summing a nonnegative weight over a sub-multiset is at most summing it over the whole. -/
theorem sum_map_le_of_le {W W' : Multiset ℂ} (h : W ≤ W') {g : ℂ → ℝ} (hg : ∀ y, 0 ≤ g y) :
    (W.map g).sum ≤ (W'.map g).sum := by
  obtain ⟨K, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.map_add, Multiset.sum_add]
  have hK : 0 ≤ (K.map g).sum := by
    refine Multiset.sum_nonneg fun t ht => ?_
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp ht
    exact hg y
  linarith

/-- Weighting the parts of a finite family of multisets is weighting their sum. -/
theorem sum_map_sum_finset {ι : Type*} (S : Finset ι) (W : ι → Multiset ℂ) (g : ℂ → ℝ) :
    ∑ x ∈ S, ((W x).map g).sum = ((∑ x ∈ S, W x).map g).sum := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, Multiset.map_add, Multiset.sum_add]

/-- **The disc bound with multiplicity.**  Each zero of the limit is factored on its own disc of
radius `R`, with its order as the count; Hurwitz then gives every late approximant that many zeros
in the same disc, and the approximant's linear coefficient already counts its zeros with
multiplicity. -/
theorem sum_nsmul_inv_norm_add_le_deriv_of_negRayLimit {f : ℂ → ℂ} {p : ℕ → Polynomial ℂ}
    (hray : ∀ n, RootsInNegRay (p n))
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f Filter.atTop) (hf0 : f 0 = 1)
    {S : Finset ℂ} {m : ℂ → ℕ} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * R ≤ dist x y)
    (hfac : ∀ x ∈ S, ∃ G, Shields.FactoredOn f x R (m x) (fun _ => x) G) :
    ∑ x ∈ S, (m x : ℝ) * (‖x‖ + R)⁻¹ ≤ (deriv f 0).re := by
  classical
  have hfd : Differentiable ℂ f := IsNegRayLimit.differentiable ⟨p, hray, hconv⟩
  have hfa : AnalyticOnNhd ℂ f Set.univ := hfd.differentiableOn.analyticOnNhd isOpen_univ
  have hpa : ∀ n, AnalyticOnNhd ℂ (fun z => (p n).eval z) Set.univ := fun n =>
    (p n).differentiable.differentiableOn.analyticOnNhd isOpen_univ
  refine ge_of_tendsto (tendsto_coeff_ratio_re_of_negRayLimit hconv hf0) ?_
  -- Hurwitz transfers the count to every late approximant.
  have hcount : ∀ x ∈ S, ∀ᶠ n in Filter.atTop,
      Multiset.card ((p n).roots.filter fun r => dist r x < R) = m x := by
    intro x hx
    obtain ⟨G, hG⟩ := hfac x hx
    have hsphf : ∀ z ∈ Metric.sphere x R, f z ≠ 0 := by
      intro z hz hzero
      obtain ⟨j, _, hja⟩ := (hG.eq_zero_iff (Metric.sphere_subset_closedBall hz)).mp hzero
      have hxz : x = z := hja
      have hd : dist z x = R := Metric.mem_sphere.mp hz
      rw [← hxz, dist_self] at hd
      exact hR.ne hd
    have huc : TendstoUniformlyOn (fun n z => (p n).eval z) f Filter.atTop (Metric.sphere x R) :=
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hconv) _ (isCompact_sphere x R)
    have h := Shields.eventually_factoredOn_of_tendstoUniformlyOn hR
      (hfa.mono (Set.subset_univ _)) (fun n => (hpa n).mono (Set.subset_univ _)) hsphf huc hG
    filter_upwards [h] with n hn
    obtain ⟨a', G', hn'⟩ := hn
    exact card_filter_roots_eq_of_factoredOn hR hn'
  have hne0 : ∀ᶠ n in Filter.atTop, (p n).coeff 0 ≠ 0 :=
    (tendsto_coeff_zero_of_negRayLimit hconv hf0).eventually_ne one_ne_zero
  filter_upwards [(Filter.eventually_all_finset _).mpr hcount, hne0] with n hall hn0
  -- Every captured root is nonzero and no farther from the origin than `‖x‖ + R`.
  have hkey : ∀ x ∈ S, (m x : ℝ) * (‖x‖ + R)⁻¹
      ≤ (((p n).roots.filter fun r => dist r x < R).map fun r => ‖r‖⁻¹).sum := by
    intro x hx
    rw [← hall x hx]
    have hle : ∀ t ∈ ((p n).roots.filter fun r => dist r x < R).map fun r => ‖r‖⁻¹,
        (‖x‖ + R)⁻¹ ≤ t := by
      intro t ht
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht
      rw [Multiset.mem_filter] at hr
      have hrroot : (p n).eval r = 0 := Polynomial.isRoot_of_mem_roots hr.1
      have hr0 : r ≠ 0 := by
        intro h
        rw [h, ← Polynomial.coeff_zero_eq_eval_zero] at hrroot
        exact hn0 hrroot
      have hlt : ‖r‖ < ‖x‖ + R := by
        have h := hr.2
        rw [Complex.dist_eq] at h
        calc ‖r‖ = ‖x + (r - x)‖ := by ring_nf
          _ ≤ ‖x‖ + ‖r - x‖ := norm_add_le _ _
          _ < ‖x‖ + R := by linarith
      exact inv_anti₀ (norm_pos_iff.mpr hr0) hlt.le
    have hcard := Multiset.card_nsmul_le_sum hle
    rwa [Multiset.card_map, nsmul_eq_mul] at hcard
  calc ∑ x ∈ S, (m x : ℝ) * (‖x‖ + R)⁻¹
      ≤ ∑ x ∈ S, (((p n).roots.filter fun r => dist r x < R).map fun r => ‖r‖⁻¹).sum :=
        Finset.sum_le_sum hkey
    _ = ((∑ x ∈ S, (p n).roots.filter fun r => dist r x < R).map fun r => ‖r‖⁻¹).sum :=
        sum_map_sum_finset _ _ _
    _ ≤ ((p n).roots.map fun r => ‖r‖⁻¹).sum :=
        sum_map_le_of_le (sum_filter_ball_le _ hsep) fun y => by positivity
    _ = ((p n).coeff 1 / (p n).coeff 0).re := (coeff_ratio_re_eq_sum_inv_norm (hray n) hn0).symm

/-- `f` vanishes at `x` to order `m`, written as a factorization valid at every point of the plane:
`f z = (z - x)^m · G z` with `G` entire and `G x ≠ 0`.  This is the form the disc bound consumes,
and `hasZeroOfOrder_of_eventually` produces it from the local statement. -/
def HasZeroOfOrder (f : ℂ → ℂ) (x : ℂ) (m : ℕ) : Prop :=
  ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Set.univ ∧ G x ≠ 0 ∧ ∀ z, f z = (z - x) ^ m * G z

/-- **The local order of vanishing gives the global factorization**, for an entire function: the
cofactor `f z / (z - x)^m` extends analytically across `x`, where it agrees with the local one. -/
theorem hasZeroOfOrder_of_eventually {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x : ℂ} {m : ℕ}
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) (hgx : g x ≠ 0)
    (heq : ∀ᶠ z in nhds x, f z = (z - x) ^ m * g z) : HasZeroOfOrder f x m := by
  classical
  refine ⟨fun z => if z = x then g x else f z / (z - x) ^ m, ?_, by simp [hgx], ?_⟩
  · intro z _
    by_cases hzx : z = x
    · subst hzx
      refine hg.congr ?_
      filter_upwards [heq] with w hw
      by_cases hwx : w = z
      · rw [ite_eq_left hwx, hwx]
      · have hne : w - z ≠ 0 := sub_ne_zero.mpr hwx
        rw [ite_eq_right hwx, hw]
        field_simp
    · have hnum : AnalyticAt ℂ f z :=
        (hf.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
      have hden : AnalyticAt ℂ (fun w : ℂ => (w - x) ^ m) z :=
        (((differentiable_id.sub_const x).pow m).differentiableOn.analyticOnNhd
          isOpen_univ) z (Set.mem_univ z)
      refine (hnum.div hden (pow_ne_zero m (sub_ne_zero.mpr hzx))).congr ?_
      filter_upwards [eventually_ne_nhds hzx] with w hw
      rw [ite_eq_right hw]
      rfl
  · intro z
    change f z = (z - x) ^ m * (if z = x then g x else f z / (z - x) ^ m)
    by_cases hzx : z = x
    · rw [ite_eq_left hzx, hzx]
      simpa using heq.self_of_nhds
    · have hne : z - x ≠ 0 := sub_ne_zero.mpr hzx
      rw [ite_eq_right hzx]
      field_simp

/-- **Every point is a zero of some finite order**, for an entire function that is not identically
zero.  The order is `0` where `f` does not vanish, so this is a statement about all of `ℂ` rather
than about the zero set, and it is what turns the disc bound's order hypothesis into a conclusion.
The nonvanishing hypothesis cannot be dropped: the zero function vanishes to every order at every
point. -/
theorem exists_hasZeroOfOrder {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ} (hw : f w ≠ 0)
    (x : ℂ) : ∃ m, HasZeroOfOrder f x m := by
  have hanalytic : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hne : ¬ ∀ᶠ z in nhds x, f z = 0 := by
    intro hzero
    have hzero' : f =ᶠ[nhds x] 0 := by filter_upwards [hzero] with z hz using hz
    have := hanalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ x) hzero'
    exact hw (this (Set.mem_univ w))
  obtain ⟨m, g, hg, hgx, heq⟩ :=
    (hanalytic x (Set.mem_univ x)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  refine ⟨m, hasZeroOfOrder_of_eventually hf hg hgx ?_⟩
  filter_upwards [heq] with z hz using by simpa [smul_eq_mul] using hz

/-- **The Schoenberg--Edrei bound with multiplicity, from `IsNegRayLimit` alone.**  Every finite set
of zeros of a locally uniform limit of polynomials with all zeros on the closed negative ray,
normalized by `f(0) = 1`, satisfies `∑ mᵢ‖xᵢ‖⁻¹ ≤ f'(0)` with `mᵢ` the order of the zero. -/
theorem sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f)
    (hf0 : f 0 = 1) {S : Finset ℂ} {m : ℂ → ℕ} (hm : ∀ x ∈ S, HasZeroOfOrder f x (m x)) :
    ∑ x ∈ S, (m x : ℝ) * ‖x‖⁻¹ ≤ (deriv f 0).re := by
  obtain ⟨p, hray, hconv⟩ := hf
  choose! G hGa hGx hGeq using hm
  -- Each cofactor is nonvanishing on a disc about its own zero.
  have hiso : ∀ x ∈ S, ∃ δ > 0, ∀ z, dist z x < δ → G x z ≠ 0 := by
    intro x hx
    have hcont : ContinuousAt (G x) x := ((hGa x hx) x (Set.mem_univ x)).continuousAt
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne (hGx x hx))
    exact ⟨δ, hδ, fun z hz => hδ' hz⟩
  choose! δ hδpos hδne using hiso
  -- The origin is not a zero, so a zero of positive order has positive modulus.
  have hxne : ∀ x ∈ S, m x ≠ 0 → x ≠ 0 := by
    intro x hx hmx h0
    have hzero := hGeq x hx x
    rw [sub_self, zero_pow hmx, zero_mul] at hzero
    rw [h0, hf0] at hzero
    exact one_ne_zero hzero
  set C : ℝ := ∑ x ∈ S, (m x : ℝ) * (‖x‖⁻¹) ^ 2 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun x _ => by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0), R < c := by
    intro c hc
    filter_upwards [_root_.Ioo_mem_nhdsGT hc] with R hR using hR.2
  have hgood : ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 < R ∧ R * C ≤ ε) ∧ (∀ x ∈ S, R < δ x) ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * R ≤ dist x y := by
    refine Filter.Eventually.and (Filter.Eventually.and self_mem_nhdsWithin ?_)
      (Filter.Eventually.and ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin, hsmall (ε / (C + 1)) (by positivity)] with R hR0 hRc
      have hR0' : (0 : ℝ) < R := hR0
      have hC1 : (0 : ℝ) < C + 1 := by linarith
      rw [lt_div_iff₀ hC1] at hRc
      nlinarith [hR0', hRc]
    · exact (Filter.eventually_all_finset _).mpr fun x hx => hsmall (δ x) (hδpos x hx)
    · refine (Filter.eventually_all_finset _).mpr fun x _ => ?_
      refine (Filter.eventually_all_finset _).mpr fun y _ => ?_
      by_cases hxy : x = y
      · exact Filter.Eventually.of_forall fun R hne => absurd hxy hne
      · have hd : (0 : ℝ) < dist x y / 2 := by
          have := dist_pos.mpr hxy
          linarith
        filter_upwards [hsmall (dist x y / 2) hd] with R hR _
        linarith
  obtain ⟨R, ⟨⟨hR0, hRC⟩, hRδ, hsep⟩⟩ := hgood.exists
  have hfacR : ∀ x ∈ S, ∃ G', Shields.FactoredOn f x R (m x) (fun _ => x) G' := by
    intro x hx
    refine ⟨G x, fun j _ => Metric.mem_ball_self hR0, (hGa x hx).mono (Set.subset_univ _), ?_, ?_⟩
    · exact fun z hz =>
        hδne x hx z (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (hRδ x hx))
    · intro z
      rw [hGeq x hx z, Finset.prod_const, Finset.card_range]
  have hmain := sum_nsmul_inv_norm_add_le_deriv_of_negRayLimit hray hconv hf0 hR0 hsep hfacR
  -- The shift costs at most `R · ∑ mᵢ‖xᵢ‖⁻²`.
  have hshift : ∑ x ∈ S, (m x : ℝ) * ‖x‖⁻¹
      ≤ (∑ x ∈ S, (m x : ℝ) * (‖x‖ + R)⁻¹) + R * C := by
    rw [hC, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rcases Nat.eq_zero_or_pos (m x) with hm0 | hpos
    · simp [hm0]
    · have hxpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr (hxne x hx hpos.ne')
      have hb : (0 : ℝ) < ‖x‖ + R := by linarith
      have hbase : (‖x‖ : ℝ)⁻¹ ≤ (‖x‖ + R)⁻¹ + R * (‖x‖⁻¹) ^ 2 := by
        rw [← sub_nonneg]
        have hexp : (‖x‖ + R)⁻¹ + R * (‖x‖⁻¹) ^ 2 - ‖x‖⁻¹
            = R ^ 2 / (‖x‖ ^ 2 * (‖x‖ + R)) := by
          field_simp
          ring
        rw [hexp]
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) (m x))]
  linarith

/-- **`PickInfinite`'s zero-side summability, with multiplicity.**  An injective family of zeros of
a member of the negative-ray limit class, each weighted by its order, has summable reciprocal
moduli, with the sum bounded by `f'(0)`. -/
theorem summable_nsmul_inv_norm_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1)
    {ι : Type*} {x : ι → ℂ} (hinj : Function.Injective x) {m : ι → ℕ}
    (hm : ∀ i, HasZeroOfOrder f (x i) (m i)) :
    (Summable fun i => (m i : ℝ) * ‖x i‖⁻¹) ∧
      ∑' i, (m i : ℝ) * ‖x i‖⁻¹ ≤ (deriv f 0).re := by
  classical
  have hnn : ∀ i, (0 : ℝ) ≤ (m i : ℝ) * ‖x i‖⁻¹ := fun i => by positivity
  have hzero : (0 : ℝ) ≤ (deriv f 0).re := by
    have h := sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit hf hf0
      (S := (∅ : Finset ℂ)) (m := fun _ => 0) (by simp)
    simpa using h
  have hfin : ∀ u : Finset ι, ∑ i ∈ u, (m i : ℝ) * ‖x i‖⁻¹ ≤ (deriv f 0).re := by
    intro u
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [Finset.eq_empty_of_isEmpty u]
      simpa using hzero
    · have hm'x : ∀ i, m (Function.invFun x (x i)) = m i := fun i => by
        rw [Function.leftInverse_invFun hinj i]
      have hsum : ∑ i ∈ u, (m i : ℝ) * ‖x i‖⁻¹
          = ∑ t ∈ u.image x, ((m (Function.invFun x t) : ℝ)) * ‖t‖⁻¹ := by
        rw [Finset.sum_image fun a _ b _ h => hinj h]
        exact Finset.sum_congr rfl fun i _ => by rw [hm'x i]
      rw [hsum]
      refine sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit hf hf0 ?_
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      rw [hm'x i]
      exact hm i
  exact ⟨_root_.summable_of_sum_le hnn hfin, _root_.Real.tsum_le_of_sum_le hnn hfin⟩

/-- **The bound against the derivative itself, not its real part.**  `deriv f 0` is the cast of a
real number (`deriv_zero_eq_ofReal_of_isNegRayLimit`), so a caller holding `deriv f 0 = t` for a
real `t` gets the bound against `t` and discards nothing. -/
theorem sum_nsmul_inv_norm_le_of_deriv_eq_ofReal {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1)
    {t : ℝ} (ht : deriv f 0 = (t : ℂ))
    {S : Finset ℂ} {m : ℂ → ℕ} (hm : ∀ x ∈ S, HasZeroOfOrder f x (m x)) :
    ∑ x ∈ S, (m x : ℝ) * ‖x‖⁻¹ ≤ t := by
  have h := sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit hf hf0 hm
  rwa [ht, Complex.ofReal_re] at h

/-- The summable form of the same. -/
theorem summable_nsmul_inv_norm_le_of_deriv_eq_ofReal {f : ℂ → ℂ} (hf : IsNegRayLimit f)
    (hf0 : f 0 = 1) {t : ℝ} (ht : deriv f 0 = (t : ℂ))
    {ι : Type*} {x : ι → ℂ} (hinj : Function.Injective x) {m : ι → ℕ}
    (hm : ∀ i, HasZeroOfOrder f (x i) (m i)) :
    (Summable fun i => (m i : ℝ) * ‖x i‖⁻¹) ∧ ∑' i, (m i : ℝ) * ‖x i‖⁻¹ ≤ t := by
  have h := summable_nsmul_inv_norm_of_isNegRayLimit hf hf0 hinj hm
  rwa [ht, Complex.ofReal_re] at h

/-- **The bound with multiplicity in the symbol's own coefficients.** -/
theorem sum_nsmul_inv_norm_le_coeff_one_of_isNegRayLimit {d : ℕ → ℝ} {f : ℂ → ℂ}
    (hd : IsCoeffOf d f) (h0 : d 0 = 1) (hf : IsNegRayLimit f)
    {S : Finset ℂ} {m : ℂ → ℕ} (hm : ∀ x ∈ S, HasZeroOfOrder f x (m x)) :
    ∑ x ∈ S, (m x : ℝ) * ‖x‖⁻¹ ≤ d 1 := by
  have hf0 : f 0 = 1 := by rw [hd.eval_zero, h0, Complex.ofReal_one]
  have hre : (deriv f 0).re = d 1 := by rw [hd.deriv_zero, Complex.ofReal_re]
  rw [← hre]
  exact sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit hf hf0 hm

/-- The summable form of the same bound. -/
theorem summable_nsmul_inv_norm_le_coeff_one_of_isNegRayLimit {d : ℕ → ℝ} {f : ℂ → ℂ}
    (hd : IsCoeffOf d f) (h0 : d 0 = 1) (hf : IsNegRayLimit f)
    {ι : Type*} {x : ι → ℂ} (hinj : Function.Injective x) {m : ι → ℕ}
    (hm : ∀ i, HasZeroOfOrder f (x i) (m i)) :
    (Summable fun i => (m i : ℝ) * ‖x i‖⁻¹) ∧ ∑' i, (m i : ℝ) * ‖x i‖⁻¹ ≤ d 1 := by
  have hf0 : f 0 = 1 := by rw [hd.eval_zero, h0, Complex.ofReal_one]
  have hre : (deriv f 0).re = d 1 := by rw [hd.deriv_zero, Complex.ofReal_re]
  obtain ⟨hsum, hle⟩ := summable_nsmul_inv_norm_of_isNegRayLimit hf hf0 hinj hm
  exact ⟨hsum, hre ▸ hle⟩

/-- **`split_edreiRInf`'s hypothesis, in its own spelling.**  Real zeros listed injectively, each
weighted by its order, give `Summable (mᵢ / |xᵢ|)` --- the shape `PickInfinite` takes. -/
theorem summable_div_abs_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1)
    {x : ℕ → ℝ} (hinj : Function.Injective x) {m : ℕ → ℕ}
    (hm : ∀ i, HasZeroOfOrder f ((x i : ℝ) : ℂ) (m i)) :
    Summable fun i => (m i : ℝ) / |x i| := by
  have h := (summable_nsmul_inv_norm_of_isNegRayLimit hf hf0
    (x := fun i => ((x i : ℝ) : ℂ)) (fun a b hab => hinj (Complex.ofReal_injective hab)) hm).1
  refine h.congr fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]

/-- **The zero side of `PickInfinite`'s summability hypothesis, with the orders produced rather than
assumed.**  Given only that `f` is a locally uniform limit of polynomials with every root on the
closed negative ray and `f(0) = 1`, and an injective real sequence naming candidate zeros, the
orders exist and the weighted sum converges.  A point that is not a zero contributes order `0`, so
the statement does not need the `xᵢ` to be zeros at all. -/
theorem exists_summable_div_abs_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1)
    {x : ℕ → ℝ} (hinj : Function.Injective x) :
    ∃ m : ℕ → ℕ, (∀ i, HasZeroOfOrder f ((x i : ℝ) : ℂ) (m i)) ∧
      Summable fun i => (m i : ℝ) / |x i| := by
  have hne : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  choose m hm using fun i => exists_hasZeroOfOrder hf.differentiable hne ((x i : ℝ) : ℂ)
  exact ⟨m, hm, summable_div_abs_of_isNegRayLimit hf hf0 hinj hm⟩


/-! ### Axiom footprint

Each guard pins the actual axiom set of the result, so a later reproof that reaches for a stronger
principle fails the build rather than passing quietly. -/

/-- info: 'EdreiClass.recipSeq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recipSeq_one

/-- info: 'EdreiClass.rootProdCoeff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rootProdCoeff_one

/-- info: 'EdreiClass.splits_of_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms splits_of_im_eq_zero

/-- info: 'EdreiClass.eq_prod_one_add_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_prod_one_add_roots

/-- info: 'EdreiClass.exists_prod_one_add_of_isFinitePFPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_prod_one_add_of_isFinitePFPoly

/-- info: 'EdreiClass.sum_eq_coeff_one_of_isFinitePFPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_eq_coeff_one_of_isFinitePFPoly

/-- info: 'EdreiClass.sum_inv_roots_eq_coeff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_roots_eq_coeff_one

/-- info: 'EdreiClass.inv_abs_isRoot_le_coeff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inv_abs_isRoot_le_coeff_one

/-- info: 'EdreiClass.one_add_coeff_one_le_eval_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_add_coeff_one_le_eval_one

/-- info: 'EdreiClass.IsCoeffOf.deriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsCoeffOf.deriv_zero

/-- info: 'EdreiClass.IsCoeffOf.logDeriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsCoeffOf.logDeriv_zero

/-- info: 'EdreiClass.logDeriv_edreiForm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logDeriv_edreiForm_zero

/-- info: 'EdreiClass.sum_eq_coeff_one_of_edreiForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_eq_coeff_one_of_edreiForm

/-- info: 'EdreiClass.summable_of_multipliable_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_of_multipliable_one_add

/-- info: 'EdreiClass.summable_and_sum_eq_coeff_one_of_edreiForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_and_sum_eq_coeff_one_of_edreiForm

/-- info: 'EdreiClass.summable_inv_norm_of_edreiForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_inv_norm_of_edreiForm

/-- info: 'EdreiClass.tsum_le_coeff_one_of_edreiForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsum_le_coeff_one_of_edreiForm

/-- info: 'EdreiClass.coeff_one_eq_sum_neg_inv_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_one_eq_sum_neg_inv_roots

/-- info: 'EdreiClass.sum_inv_norm_le_coeff_one_of_rootsInNegRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_norm_le_coeff_one_of_rootsInNegRay

/-- info: 'EdreiClass.sum_inv_norm_le_coeff_ratio_of_rootsInNegRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_norm_le_coeff_ratio_of_rootsInNegRay

/-- info: 'EdreiClass.sum_inv_norm_add_le_deriv_of_negRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_norm_add_le_deriv_of_negRayLimit

/-- info: 'EdreiClass.sum_inv_norm_le_deriv_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_norm_le_deriv_of_isNegRayLimit

/-- info: 'EdreiClass.summable_inv_norm_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_inv_norm_of_isNegRayLimit

/-- info: 'EdreiClass.sum_inv_norm_le_coeff_one_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_norm_le_coeff_one_of_isNegRayLimit

/-- info: 'EdreiClass.summable_inv_norm_le_coeff_one_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_inv_norm_le_coeff_one_of_isNegRayLimit

/-- info: 'EdreiClass.summable_inv_norm_of_isFinitePFPolyLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_inv_norm_of_isFinitePFPolyLimit

/-- info: 'EdreiClass.coeff_ratio_re_eq_sum_inv_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_ratio_re_eq_sum_inv_norm

/-- info: 'EdreiClass.exists_factoredOn_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_factoredOn_polynomial

/-- info: 'EdreiClass.factoredOn_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factoredOn_card_eq

/-- info: 'EdreiClass.card_filter_roots_eq_of_factoredOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_filter_roots_eq_of_factoredOn

/-- info: 'EdreiClass.sum_filter_ball_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_filter_ball_le

/-- info: 'EdreiClass.sum_nsmul_inv_norm_add_le_deriv_of_negRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_nsmul_inv_norm_add_le_deriv_of_negRayLimit

/-- info: 'EdreiClass.hasZeroOfOrder_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasZeroOfOrder_of_eventually

/-- info: 'EdreiClass.sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit

/-- info: 'EdreiClass.summable_nsmul_inv_norm_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_nsmul_inv_norm_of_isNegRayLimit

/-- info: 'EdreiClass.sum_nsmul_inv_norm_le_coeff_one_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_nsmul_inv_norm_le_coeff_one_of_isNegRayLimit

/--
info: 'EdreiClass.summable_nsmul_inv_norm_le_coeff_one_of_isNegRayLimit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_nsmul_inv_norm_le_coeff_one_of_isNegRayLimit

/-- info: 'EdreiClass.summable_div_abs_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_div_abs_of_isNegRayLimit

/-- info: 'EdreiClass.exists_hasZeroOfOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_hasZeroOfOrder

/-- info: 'EdreiClass.exists_summable_div_abs_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_summable_div_abs_of_isNegRayLimit

/-- info: 'EdreiClass.sum_map_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_map_ofReal

/-- info: 'EdreiClass.coeff_one_eq_ofReal_sum_inv_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_one_eq_ofReal_sum_inv_norm

/-- info: 'EdreiClass.coeff_ratio_eq_ofReal_sum_inv_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_ratio_eq_ofReal_sum_inv_norm

/-- info: 'EdreiClass.tendsto_coeff_ratio_of_negRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_coeff_ratio_of_negRayLimit

/-- info: 'EdreiClass.im_deriv_zero_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms im_deriv_zero_of_isNegRayLimit

/-- info: 'EdreiClass.deriv_zero_eq_ofReal_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deriv_zero_eq_ofReal_of_isNegRayLimit

/-- info: 'EdreiClass.sum_nsmul_inv_norm_le_of_deriv_eq_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_nsmul_inv_norm_le_of_deriv_eq_ofReal

/-- info: 'EdreiClass.summable_nsmul_inv_norm_le_of_deriv_eq_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_nsmul_inv_norm_le_of_deriv_eq_ofReal

end EdreiClass
