/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.OsgoodPolydisc
import NewtonBoundary.AdaptedOrders
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# `lem:appNF-order-strata`: the orders along a monomial scaling, constructed

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
`lem:appNF-order-strata`, which supplies the first case of `eq:appNF-adapted-orders`.

`AdaptedStratum` *bundles* the orders `ρ_j` and their leading values `γ_j` as data, because the
paper's sentence "such strata exist and cover the parameter domain" was asserted rather than
proved.  Along a monomial scaling `u_{ℓ,n} = λ_ℓ n^{-μ_ℓ}` they are not data: they are
**computed** from the monomial expansion of the coefficient, and this file computes them.

The construction is the grouping of `eq:appNF-W` by weight.  With
`c(\mathbf u) = \sum_{\boldsymbol\kappa}a_{\boldsymbol\kappa}\mathbf u^{\boldsymbol\kappa}`,

* every weight level `\{\boldsymbol\kappa : \langle\boldsymbol\mu,\boldsymbol\kappa\rangle = w\}`
  is **finite**, because every `μ_ℓ > 0` caps each `κ_ℓ` at `w/μ_ℓ` — `paramWeight_le_finite`,
  the same per-coordinate argument as `FaceExpansionPi.monoWeight_support_finite`;
* so the levels below any bound hold finitely many indices, and a nonzero coefficient at some
  weight forces a **least** such weight — `exists_paramOrder`.  That least weight is `ρ`;
* `levelSum` is the leading function `A_ρ`, a finite sum, hence continuous in `λ`, so the generic
  stratum `\{A_ρ \ne 0\}` is open — `isOpen_levelSum_ne_zero`;
* `hasOrder_scaled` is the expansion `c(\mathbf u_n) = n^{-ρ}(A_ρ(λ) + o(1))`.

The expansion needs no finiteness at all: it is **Tannery's theorem**
(`tendsto_tsum_of_dominated_convergence`) against the Cauchy estimate.  Term by term
`n^{ρ-\langle\boldsymbol\mu,\boldsymbol\kappa\rangle}` is `1` on the level, tends to `0` above it,
and below it the coefficient vanishes by minimality; the same three cases bound every term by its
own `‖a_{\boldsymbol\kappa}λ^{\boldsymbol\kappa}‖`, which is summable.  Finiteness of the levels is
what produces `ρ` and makes `A_ρ` a polynomial, not what makes the series converge.

`exists_orders_of_monomialScaling` is the packaged form: the `ρ_j` and `γ_j` of
`eq:appNF-adapted-orders` as functions of `j`, with `HasOrder` for every `j`, path-flat
coefficients included — those get `γ_j = 0` at any `ρ_j`, since their scaled coefficient is
identically zero.

**Two respects in which this is weaker than `lem:appNF-order-strata` as the paper states it.**
The paper's expansion is uniform on every compact `K ⊂ ℂ^d`; `hasOrder_scaled` is **pointwise**
in `λ`, which is what `HasOrder` and hence `AdaptedStratum` are stated at, and the uniformity the
contour argument consumes is in `z` rather than in `λ`.  And the paper allows `λ` anywhere in
`ℂ^d`, since `λ_ℓn^{-μ_ℓ} → 0` puts the scaled point inside the polydisc for large `n`, whereas
`hlam : ∀ ℓ, ‖lam ℓ‖ < R` asks `λ` to lie in the polydisc already.  Lifting either would replace
Tannery's `n`-independent dominating bound by the paper's `(n_0/n)^{⟨μ,κ⟩}` estimate, which is a
different argument rather than a wider hypothesis.

Sorry-free.
-/

open Complex Metric Filter Topology Set

namespace NewtonBoundary

variable {d : ℕ}

/-! ### The weight and the monomial -/

/-- The parameter weight `⟨μ,κ⟩`, on a multi-index alone.  `NewtonFace.monoWeight` is this plus
the `x`-degree; here the `x`-degree is fixed and only the parameters are scaled. -/
noncomputable def paramWeight (μ : Fin d → ℝ) (κ : Fin d → ℕ) : ℝ := ∑ ℓ, μ ℓ * (κ ℓ : ℝ)

/-- The monomial `λ^κ`. -/
noncomputable def paramMono (lam : Fin d → ℂ) (κ : Fin d → ℕ) : ℂ := ∏ ℓ, lam ℓ ^ κ ℓ

@[simp] theorem paramWeight_zero (μ : Fin d → ℝ) : paramWeight μ (fun _ => 0) = 0 := by
  simp [paramWeight]

/-- **The weight levels are finite.**  Every `μ_ℓ` positive caps each `κ_ℓ` at `T/μ_ℓ`, one
coordinate at a time, so no minimum over the coordinates enters and `d = 0` is not a special
case. -/
theorem paramWeight_le_finite {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) (T : ℝ) :
    {κ : Fin d → ℕ | paramWeight μ κ ≤ T}.Finite := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet
    (Fintype.piFinset fun ℓ => Finset.range (⌈T / μ ℓ⌉₊ + 1))) ?_
  intro κ hκ
  refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun ℓ => Finset.mem_range.mpr ?_)
  have hnn : ∀ ℓ' : Fin d, 0 ≤ μ ℓ' * (κ ℓ' : ℝ) := fun ℓ' =>
    mul_nonneg (hμ ℓ').le (Nat.cast_nonneg _)
  have hterm : μ ℓ * (κ ℓ : ℝ) ≤ paramWeight μ κ :=
    Finset.single_le_sum (fun ℓ' _ => hnn ℓ') (Finset.mem_univ ℓ)
  have hle : (κ ℓ : ℝ) ≤ T / μ ℓ := by
    rw [le_div_iff₀ (hμ ℓ), mul_comm]
    exact le_trans hterm hκ
  have : (κ ℓ : ℝ) ≤ (⌈T / μ ℓ⌉₊ : ℝ) := le_trans hle (Nat.le_ceil _)
  have hcast : κ ℓ ≤ ⌈T / μ ℓ⌉₊ := by exact_mod_cast this
  omega

/-- A single level is finite. -/
theorem paramWeight_eq_finite {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) (w : ℝ) :
    {κ : Fin d → ℕ | paramWeight μ κ = w}.Finite :=
  (paramWeight_le_finite hμ w).subset fun _ hκ => le_of_eq hκ

/-! ### The order -/

/-- **The order exists.**  A nonzero coefficient at some weight forces a least weight carrying
one: the candidates below it are finitely many. -/
theorem exists_paramOrder {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {a : (Fin d → ℕ) → ℂ}
    {κ₀ : Fin d → ℕ} (hκ₀ : a κ₀ ≠ 0) :
    ∃ ρ : ℝ, (∃ κ, paramWeight μ κ = ρ ∧ a κ ≠ 0) ∧
      ∀ κ, a κ ≠ 0 → ρ ≤ paramWeight μ κ := by
  classical
  set T : ℝ := paramWeight μ κ₀ with hT
  have hfin : {κ : Fin d → ℕ | a κ ≠ 0 ∧ paramWeight μ κ ≤ T}.Finite :=
    (paramWeight_le_finite hμ T).subset fun _ hκ => hκ.2
  have hmem₀ : κ₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hκ₀, le_of_eq hT.symm⟩
  obtain ⟨κ', hκ', hmin⟩ := hfin.toFinset.exists_min_image (paramWeight μ) ⟨κ₀, hmem₀⟩
  obtain ⟨hane, hle'⟩ := hfin.mem_toFinset.mp hκ'
  refine ⟨paramWeight μ κ', ⟨κ', rfl, hane⟩, fun κ hκ => ?_⟩
  by_cases hcase : paramWeight μ κ ≤ T
  · exact hmin κ (hfin.mem_toFinset.mpr ⟨hκ, hcase⟩)
  · exact le_trans hle' (le_of_lt (lt_of_not_ge hcase))

/-! ### The leading function -/

/-- The leading function `A_w(λ)`: the weight-`w` level of the monomial expansion.  Written as a
`tsum` of an indicator so that the definition does not carry the positivity of `μ`; on a level it
is the finite sum `levelSum_eq_sum`. -/
noncomputable def levelSum (a : (Fin d → ℕ) → ℂ) (μ : Fin d → ℝ) (w : ℝ)
    (lam : Fin d → ℂ) : ℂ :=
  ∑' κ : Fin d → ℕ, if paramWeight μ κ = w then a κ * paramMono lam κ else 0

open scoped Classical in
/-- The leading function is a finite sum, hence a polynomial in `λ`. -/
theorem levelSum_eq_sum {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) (a : (Fin d → ℕ) → ℂ) (w : ℝ)
    (lam : Fin d → ℂ) :
    levelSum a μ w lam
      = ∑ κ ∈ (paramWeight_eq_finite hμ w).toFinset, a κ * paramMono lam κ := by
  rw [levelSum]
  refine tsum_eq_sum ?_ |>.trans (Finset.sum_congr rfl fun κ hκ => ?_)
  · intro κ hκ
    exact ite_eq_right fun h => hκ ((paramWeight_eq_finite hμ w).mem_toFinset.mpr h)
  · exact ite_eq_left ((paramWeight_eq_finite hμ w).mem_toFinset.mp hκ)

/-- **The generic stratum is open.**  The leading function is a finite sum of monomials, hence
continuous, so the set where it does not vanish is open.  That set is where the order is exactly
`ρ` with a nonzero leading value. -/
theorem isOpen_levelSum_ne_zero {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) (a : (Fin d → ℕ) → ℂ)
    (w : ℝ) : IsOpen {lam : Fin d → ℂ | levelSum a μ w lam ≠ 0} := by
  classical
  have hcont : Continuous fun lam : Fin d → ℂ => levelSum a μ w lam := by
    refine continuous_congr (fun lam => (levelSum_eq_sum hμ a w lam).symm) |>.mp ?_
    refine continuous_finsetSum _ fun κ _ => ?_
    exact continuous_const.mul (continuous_finsetProd _ fun ℓ _ =>
      (continuous_apply ℓ).pow _)
  exact isOpen_ne.preimage hcont

/-! ### The scaled monomial -/

private theorem prod_rpow_neg (μ : Fin d → ℝ) {n : ℝ} (hn : 0 < n) (κ : Fin d → ℕ) :
    ∏ ℓ, (n ^ (-μ ℓ)) ^ κ ℓ = n ^ (-paramWeight μ κ) := by
  have hneg : (-paramWeight μ κ) = ∑ ℓ, -(μ ℓ * (κ ℓ : ℝ)) := by
    rw [paramWeight]; simp
  rw [hneg, Real.rpow_sum_of_pos hn]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [← Real.rpow_natCast (n ^ (-μ ℓ)) (κ ℓ), ← Real.rpow_mul hn.le]
  congr 1
  ring

/-- The scaling acts on a parameter monomial by the single factor `n^{-⟨μ,κ⟩}`. -/
theorem prod_scaled_eq (μ : Fin d → ℝ) {n : ℝ} (hn : 0 < n) (lam : Fin d → ℂ)
    (κ : Fin d → ℕ) :
    ∏ ℓ, (lam ℓ * ((n ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ
      = paramMono lam κ * ((n ^ (-paramWeight μ κ) : ℝ) : ℂ) := by
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, ← prod_rpow_neg μ hn κ, Complex.ofReal_prod, paramMono]
  congr 1
  exact Finset.prod_congr rfl fun ℓ _ => (Complex.ofReal_pow _ _).symm

/-! ### Summability -/

/-- The monomial family is absolutely summable on the polydisc, from the Cauchy estimate. -/
theorem summable_paramMono {R M : ℝ} (hR : 0 < R) {a : (Fin d → ℕ) → ℂ}
    (ha : ∀ κ, ‖a κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ)) {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R) :
    Summable fun κ : Fin d → ℕ => ‖a κ * paramMono lam κ‖ := by
  have hq0 : ∀ ℓ, 0 ≤ ‖lam ℓ‖ / R := fun ℓ => by positivity
  have hq1 : ∀ ℓ, ‖lam ℓ‖ / R < 1 := fun ℓ => by rw [div_lt_one hR]; exact hlam ℓ
  have hM0 : 0 ≤ M := by
    have h := ha (fun _ => 0)
    have hz : (∑ ℓ : Fin d, (0 : ℕ)) = 0 := by simp
    rw [hz, pow_zero, div_one] at h
    exact le_trans (norm_nonneg _) h
  have hgeo : Summable fun κ : Fin d → ℕ => M * ∏ ℓ, (‖lam ℓ‖ / R) ^ κ ℓ :=
    (summable_pi_geometric d (fun ℓ => ‖lam ℓ‖ / R) hq0 hq1).mul_left M
  refine Summable.of_nonneg_of_le (fun κ => norm_nonneg _) (fun κ => ?_) hgeo
  have hval : ‖paramMono lam κ‖ = ∏ ℓ, ‖lam ℓ‖ ^ κ ℓ := by
    rw [paramMono, norm_prod]
    exact Finset.prod_congr rfl fun ℓ _ => norm_pow _ _
  have hsplit : ∏ ℓ, (‖lam ℓ‖ / R) ^ κ ℓ = (∏ ℓ, ‖lam ℓ‖ ^ κ ℓ) / R ^ (∑ ℓ, κ ℓ) := by
    have h1 : ∀ ℓ : Fin d, (‖lam ℓ‖ / R) ^ κ ℓ = ‖lam ℓ‖ ^ κ ℓ / R ^ κ ℓ :=
      fun ℓ => div_pow _ _ _
    rw [Finset.prod_congr rfl fun ℓ _ => h1 ℓ, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum]
  have hstep : ‖a κ * paramMono lam κ‖ ≤ (M / R ^ (∑ ℓ, κ ℓ)) * ∏ ℓ, ‖lam ℓ‖ ^ κ ℓ := by
    rw [norm_mul, hval]
    exact mul_le_mul_of_nonneg_right (ha κ)
      (Finset.prod_nonneg fun ℓ _ => pow_nonneg (norm_nonneg _) _)
  refine hstep.trans (le_of_eq ?_)
  have hRne : (R : ℝ) ≠ 0 := hR.ne'
  rw [hsplit]
  field_simp

/-! ### The expansion -/

/-- **`lem:appNF-order-strata`.**  Along the monomial scaling `u_{ℓ,n} = λ_ℓn^{-μ_ℓ}`, a
coefficient whose nonzero monomials all have weight at least `ρ` satisfies
`c(\mathbf u_n) = n^{-ρ}(A_ρ(λ) + o(1))`.

This is Tannery's theorem against the Cauchy estimate.  Term by term the scaling factor
`n^{ρ-⟨μ,κ⟩}` equals `1` on the level `⟨μ,κ⟩ = ρ`, tends to `0` above it, and below it the
coefficient vanishes by hypothesis; the same three cases bound each term by
`‖a_κλ^κ‖`, which `summable_paramMono` sums.  No finiteness of the levels is used here — that
enters only in producing `ρ` (`exists_paramOrder`) and in making `A_ρ` a polynomial
(`levelSum_eq_sum`). -/
theorem hasOrder_scaled {μ : Fin d → ℝ} {R M : ℝ} (hR : 0 < R) {a : (Fin d → ℕ) → ℂ}
    (ha : ∀ κ, ‖a κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ)) {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R)
    {ρ : ℝ} (hmin : ∀ κ, a κ ≠ 0 → ρ ≤ paramWeight μ κ) :
    HasOrder (fun n : ℕ => ∑' κ : Fin d → ℕ,
        a κ * ∏ ℓ, (lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ)
      ρ (levelSum a μ ρ lam) := by
  classical
  set F : ℕ → (Fin d → ℕ) → ℂ := fun n κ =>
    (a κ * paramMono lam κ) * ((((n : ℝ)) ^ (ρ - paramWeight μ κ) : ℝ) : ℂ) with hFdef
  set G : (Fin d → ℕ) → ℂ := fun κ =>
    if paramWeight μ κ = ρ then a κ * paramMono lam κ else 0 with hGdef
  have hbound : Summable fun κ : Fin d → ℕ => ‖a κ * paramMono lam κ‖ :=
    summable_paramMono hR ha hlam
  -- the pointwise limits, in the three cases
  have hab : ∀ κ : Fin d → ℕ, Tendsto (fun n => F n κ) atTop (𝓝 (G κ)) := by
    intro κ
    rcases lt_trichotomy (paramWeight μ κ) ρ with hlt | heq | hgt
    · have hz : a κ = 0 := by
        by_contra hne
        exact absurd (hmin κ hne) (not_le.mpr hlt)
      have hzero : ∀ n : ℕ, F n κ = 0 := by
        intro n; rw [hFdef]; simp [hz]
      have hG : G κ = 0 := by
        rw [hGdef]; exact ite_eq_right (by intro h; exact absurd h (ne_of_lt hlt))
      rw [hG]
      exact tendsto_const_nhds.congr fun n => (hzero n).symm
    · have hG : G κ = a κ * paramMono lam κ := by rw [hGdef]; exact ite_eq_left heq
      have hconst : ∀ n : ℕ, F n κ = a κ * paramMono lam κ := by
        intro n
        rw [hFdef]
        simp only []
        rw [heq, sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one]
      rw [hG]
      exact tendsto_const_nhds.congr fun n => (hconst n).symm
    · have hexp : ρ - paramWeight μ κ < 0 := by linarith
      have hG : G κ = 0 := by
        rw [hGdef]; exact ite_eq_right (by intro h; exact absurd h.symm (ne_of_lt hgt))
      rw [hG]
      have hdec : Tendsto (fun n : ℕ => (((n : ℝ)) ^ (ρ - paramWeight μ κ) : ℝ))
          atTop (𝓝 0) := by
        have h := tendsto_rpow_neg_atTop (y := paramWeight μ κ - ρ) (by linarith)
        have h2 : Tendsto (fun x : ℝ => x ^ (ρ - paramWeight μ κ)) atTop (𝓝 0) := by
          simpa [neg_sub] using h
        exact h2.comp tendsto_natCast_atTop_atTop
      have := (Complex.continuous_ofReal.tendsto 0).comp hdec
      simp only [Complex.ofReal_zero] at this
      have hmul := this.const_mul (a κ * paramMono lam κ)
      simpa [hFdef] using hmul
  -- the domination
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ κ, ‖F n κ‖ ≤ ‖a κ * paramMono lam κ‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn κ
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rcases lt_or_ge (paramWeight μ κ) ρ with hlt | hge
    · have hz : a κ = 0 := by
        by_contra hne
        exact absurd (hmin κ hne) (not_le.mpr hlt)
      rw [hFdef]
      simp [hz]
    · have hexp : ρ - paramWeight μ κ ≤ 0 := by linarith
      have hle1 : (((n : ℝ)) ^ (ρ - paramWeight μ κ) : ℝ) ≤ 1 := by
        calc (((n : ℝ)) ^ (ρ - paramWeight μ κ) : ℝ) ≤ ((n : ℝ)) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 hexp
          _ = 1 := Real.rpow_zero _
      have hnn : (0 : ℝ) ≤ (((n : ℝ)) ^ (ρ - paramWeight μ κ) : ℝ) :=
        Real.rpow_nonneg (by linarith) _
      rw [hFdef]
      simp only []
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      calc ‖a κ * paramMono lam κ‖ * (((n : ℝ)) ^ (ρ - paramWeight μ κ) : ℝ)
          ≤ ‖a κ * paramMono lam κ‖ * 1 :=
            mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
        _ = ‖a κ * paramMono lam κ‖ := mul_one _
  have htan := tendsto_tsum_of_dominated_convergence hbound hab hdom
  -- and the left side is the scaled coefficient
  rw [HasOrder]
  refine Tendsto.congr' ?_ htan
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ κ : Fin d → ℕ, F n κ
      = nPow n ρ * (a κ * ∏ ℓ, (lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ) := by
    intro κ
    rw [prod_scaled_eq μ hnR lam κ, hFdef, nPow]
    have hsplit : (((n : ℝ)) ^ (ρ - paramWeight μ κ) : ℝ)
        = ((n : ℝ)) ^ ρ * ((n : ℝ)) ^ (-paramWeight μ κ) := by
      rw [← Real.rpow_add hnR]
      congr 1
    simp only []
    rw [hsplit]
    push_cast
    ring
  rw [tsum_congr hterm, tsum_mul_left]

/-! ### The packaged orders -/

/-- **`AdaptedStratum`'s `rho`, `gam` and `ord_c`, constructed.**  For a monomial scaling the
orders and leading values of `eq:appNF-adapted-orders` are not data: each `j` gets its order from
`exists_paramOrder` when some monomial of `c_j` survives, and a path-flat `c_j` gets `γ_j = 0` at
any order, because its scaled coefficient is identically zero. -/
theorem exists_orders_of_monomialScaling {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {R M : ℝ}
    (hR : 0 < R) {a : ℕ → (Fin d → ℕ) → ℂ}
    (ha : ∀ (j : ℕ) (κ : Fin d → ℕ), ‖a j κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ))
    {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R) :
    ∃ (rho : ℕ → ℝ) (gam : ℕ → ℂ), ∀ j : ℕ,
      HasOrder (fun n : ℕ => ∑' κ : Fin d → ℕ,
          a j κ * ∏ ℓ, (lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ)
        (rho j) (gam j) := by
  classical
  have hstep : ∀ j : ℕ, ∃ (ρ : ℝ) (γ : ℂ),
      HasOrder (fun n : ℕ => ∑' κ : Fin d → ℕ,
          a j κ * ∏ ℓ, (lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ) ρ γ := by
    intro j
    by_cases hne : ∃ κ, a j κ ≠ 0
    · obtain ⟨κ₀, hκ₀⟩ := hne
      obtain ⟨ρ, _, hmin⟩ := exists_paramOrder hμ hκ₀
      exact ⟨ρ, levelSum (a j) μ ρ lam, hasOrder_scaled hR (ha j) hlam hmin⟩
    · have hzero : ∀ κ, a j κ = 0 := by
        intro κ
        by_contra h
        exact hne ⟨κ, h⟩
      refine ⟨0, 0, ?_⟩
      rw [HasOrder]
      have : ∀ n : ℕ, nPow n 0 * (∑' κ : Fin d → ℕ,
          a j κ * ∏ ℓ, (lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ) = 0 := by
        intro n
        simp [hzero]
      exact tendsto_const_nhds.congr fun n => (this n).symm
  choose rho gam hord using hstep
  exact ⟨rho, gam, hord⟩

/-! ### The order as a definition -/

/-- The order of a coefficient family along a monomial scaling: the least weight carrying a
nonzero monomial.  `exists_paramOrder` says the infimum is attained, so this is a minimum; for an
identically zero family the set is empty and the value is `0`, which is harmless because the
scaled coefficient then vanishes identically. -/
noncomputable def paramOrder (μ : Fin d → ℝ) (a : (Fin d → ℕ) → ℂ) : ℝ :=
  sInf {w : ℝ | ∃ κ, paramWeight μ κ = w ∧ a κ ≠ 0}

theorem paramWeight_nonneg {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) (κ : Fin d → ℕ) :
    0 ≤ paramWeight μ κ :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg (hμ ℓ).le (Nat.cast_nonneg _)

/-- The order is a lower bound for the weights of the surviving monomials.  This is the one
hypothesis `hasOrder_scaled` needs, and it holds for the identically zero family too. -/
theorem paramOrder_le {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {a : (Fin d → ℕ) → ℂ}
    {κ : Fin d → ℕ} (hκ : a κ ≠ 0) : paramOrder μ a ≤ paramWeight μ κ := by
  refine csInf_le ⟨0, fun w hw => ?_⟩ ⟨κ, rfl, hκ⟩
  obtain ⟨κ', hκ', -⟩ := hw
  rw [← hκ']
  exact paramWeight_nonneg hμ κ'

/-- The order is attained: it is the weight of an actual surviving monomial. -/
theorem exists_eq_paramOrder {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {a : (Fin d → ℕ) → ℂ}
    {κ₀ : Fin d → ℕ} (hκ₀ : a κ₀ ≠ 0) :
    ∃ κ, paramWeight μ κ = paramOrder μ a ∧ a κ ≠ 0 := by
  obtain ⟨ρ, ⟨κ, hκw, hκa⟩, hmin⟩ := exists_paramOrder hμ hκ₀
  have hleast : IsLeast {w : ℝ | ∃ κ, paramWeight μ κ = w ∧ a κ ≠ 0} ρ := by
    refine ⟨⟨κ, hκw, hκa⟩, fun w hw => ?_⟩
    obtain ⟨κ', hκ'w, hκ'a⟩ := hw
    rw [← hκ'w]
    exact hmin κ' hκ'a
  rw [paramOrder, hleast.csInf_eq]
  exact ⟨κ, hκw, hκa⟩

/-- **The expansion at the constructed order.**  `hasOrder_scaled` with `ρ` no longer a parameter:
the order and the leading value are `paramOrder` and `levelSum`, computed from the coefficients. -/
theorem hasOrder_paramOrder {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {R M : ℝ} (hR : 0 < R)
    {a : (Fin d → ℕ) → ℂ} (ha : ∀ κ, ‖a κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ))
    {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R) :
    HasOrder (fun n : ℕ => ∑' κ : Fin d → ℕ,
        a κ * ∏ ℓ, (lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ)
      (paramOrder μ a) (levelSum a μ (paramOrder μ a) lam) :=
  hasOrder_scaled hR ha hlam fun _κ hκ => paramOrder_le hμ hκ

/-! ### The scaled coefficient -/

/-- The coefficient evaluated along the scaling, `c_j(\mathbf u_n)` of
`eq:appNF-adapted-coefficients`. -/
noncomputable def scaledCoeff (μ : Fin d → ℝ) (lam : Fin d → ℂ) (a : (Fin d → ℕ) → ℂ)
    (n : ℕ) : ℂ :=
  ∑' κ : Fin d → ℕ, a κ * ∏ ℓ, (lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ

/-- `hasOrder_paramOrder` on `scaledCoeff`: the order and leading value of the scaled coefficient
are computed from its monomial coefficients, with no hypothesis beyond the Cauchy estimate. -/
theorem hasOrder_scaledCoeff {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {R M : ℝ} (hR : 0 < R)
    {a : (Fin d → ℕ) → ℂ} (ha : ∀ κ, ‖a κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ))
    {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R) :
    HasOrder (scaledCoeff μ lam a) (paramOrder μ a) (levelSum a μ (paramOrder μ a) lam) :=
  hasOrder_paramOrder hμ hR ha hlam

end NewtonBoundary
