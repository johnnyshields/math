/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MonomialOrder

/-!
# The order recomputed on a cancellation stratum

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
the restriction step of `eq:appNF-adapted-orders`: "A smaller stratum enters only when one
deliberately restricts to a proper irreducible analytic subfamily on which some leading function
vanishes *identically*, and there the orders are recomputed for the restricted family."

`MonomialOrder` computes the order of a coefficient along a monomial scaling as the least weight
carrying a nonzero *monomial*, `paramOrder`.  On the whole parameter space that agrees with the
paper's least weight whose *level* does not vanish identically, because distinct monomials are
linearly independent.  On a proper subset the two part company, and that gap is the whole content
of the recursion: `λ₁-λ₂` is a nonzero level which vanishes identically on `\{λ₁=λ₂\}`, so on that
stratum the order is read further up.  `paramOrder_lt_paramOrderOn_example` is exactly that
family, with the two orders `1` and `2`.

`paramOrderOn` is the order relative to a set and `hasOrder_scaledCoeff_on` is the expansion at
it.  Neither needs the set to be a variety, irreducible, or even closed: the analysis is the same
Tannery argument as on the whole space, and what changes is only which weight is minimal.  The
proof splits the family at `ρ` and observes that the low part, a *finite* sum, groups by weight
into levels that vanish at every point of the stratum — so along the scaling the low part
contributes nothing pointwise, not merely to leading order.

The recursion's *termination* is `MonomialTermination`, and it does not go through the orders at
all.  `paramOrder_le_paramOrderOn` gives the monotonicity, and monotone orders terminate nothing on
their own — a family can go on being canceled forever.  What stops the recursion is that the
leading functions are polynomials, so the strata are algebraic; the chain condition ends it, and
for irreducible strata the Krull dimension of the coordinate ring bounds it by `d`.

Sorry-free.
-/

open Complex Filter Topology

namespace NewtonBoundary

variable {d : ℕ}

/-! ### A level with no surviving monomial vanishes -/

/-- A weight carrying no nonzero monomial has an identically zero level.  This is the direction of
the linear independence of monomials that holds with no hypothesis on `λ`, and it is what confines
the relative order to the ambient weight set. -/
theorem levelSum_eq_zero_of_coeff {μ : Fin d → ℝ} {a : (Fin d → ℕ) → ℂ} {w : ℝ}
    (hw : ∀ κ, paramWeight μ κ = w → a κ = 0) (lam : Fin d → ℂ) :
    levelSum a μ w lam = 0 := by
  have hterm : ∀ κ : Fin d → ℕ,
      (if paramWeight μ κ = w then a κ * paramMono lam κ else 0) = 0 := by
    intro κ
    split_ifs with h
    · rw [hw κ h, zero_mul]
    · rfl
  rw [levelSum, tsum_congr hterm, tsum_zero]

/-- A nonzero level exhibits a surviving monomial at its own weight. -/
theorem exists_coeff_ne_zero_of_levelSum {μ : Fin d → ℝ} {a : (Fin d → ℕ) → ℂ} {w : ℝ}
    {lam : Fin d → ℂ} (h : levelSum a μ w lam ≠ 0) :
    ∃ κ, paramWeight μ κ = w ∧ a κ ≠ 0 := by
  by_contra hcon
  refine h (levelSum_eq_zero_of_coeff (fun κ hκ => ?_) lam)
  by_contra hane
  exact hcon ⟨κ, hκ, hane⟩

/-- The level of a finitely supported family, as a sum over the support. -/
theorem levelSum_eq_sum_of_support {μ : Fin d → ℝ} {a : (Fin d → ℕ) → ℂ}
    {s : Finset (Fin d → ℕ)} (hs : ∀ κ ∉ s, a κ = 0) (w : ℝ) (lam : Fin d → ℂ) :
    levelSum a μ w lam
      = ∑ κ ∈ s.filter (fun κ => paramWeight μ κ = w), a κ * paramMono lam κ := by
  rw [levelSum, tsum_eq_sum (s := s) ?_, Finset.sum_filter]
  intro κ hκ
  rw [hs κ hκ, zero_mul, ite_self]

/-! ### Splitting a coefficient family at a weight -/

/-- The part of a coefficient family carried by weights strictly below `ρ`. -/
noncomputable def lowPart (μ : Fin d → ℝ) (ρ : ℝ) (a : (Fin d → ℕ) → ℂ) :
    (Fin d → ℕ) → ℂ := fun κ => if paramWeight μ κ < ρ then a κ else 0

/-- The part of a coefficient family carried by weights at least `ρ`. -/
noncomputable def highPart (μ : Fin d → ℝ) (ρ : ℝ) (a : (Fin d → ℕ) → ℂ) :
    (Fin d → ℕ) → ℂ := fun κ => if paramWeight μ κ < ρ then 0 else a κ

theorem lowPart_add_highPart (μ : Fin d → ℝ) (ρ : ℝ) (a : (Fin d → ℕ) → ℂ) (κ : Fin d → ℕ) :
    lowPart μ ρ a κ + highPart μ ρ a κ = a κ := by
  rw [lowPart, highPart]
  split_ifs <;> simp

theorem norm_lowPart_le (μ : Fin d → ℝ) (ρ : ℝ) (a : (Fin d → ℕ) → ℂ) (κ : Fin d → ℕ) :
    ‖lowPart μ ρ a κ‖ ≤ ‖a κ‖ := by
  rw [lowPart]
  split_ifs
  · exact le_rfl
  · simp

theorem norm_highPart_le (μ : Fin d → ℝ) (ρ : ℝ) (a : (Fin d → ℕ) → ℂ) (κ : Fin d → ℕ) :
    ‖highPart μ ρ a κ‖ ≤ ‖a κ‖ := by
  rw [highPart]
  split_ifs
  · simp
  · exact le_rfl

/-- The high part obeys the minimality `hasOrder_scaled` asks for, by construction. -/
theorem highPart_min {μ : Fin d → ℝ} {ρ : ℝ} {a : (Fin d → ℕ) → ℂ} {κ : Fin d → ℕ}
    (h : highPart μ ρ a κ ≠ 0) : ρ ≤ paramWeight μ κ := by
  rw [highPart] at h
  by_contra hlt
  exact h (ite_eq_left (lt_of_not_ge hlt))

/-- Splitting at `ρ` does not move the level *at* `ρ`: the low part carries nothing there. -/
theorem levelSum_highPart_self (μ : Fin d → ℝ) (ρ : ℝ) (a : (Fin d → ℕ) → ℂ)
    (lam : Fin d → ℂ) : levelSum (highPart μ ρ a) μ ρ lam = levelSum a μ ρ lam := by
  rw [levelSum, levelSum]
  refine tsum_congr fun κ => ?_
  split_ifs with h
  · rw [highPart, ite_eq_right (by rw [h]; exact lt_irrefl ρ)]
  · rfl

/-! ### Summability along the scaling -/

/-- The scaled monomial family is summable at every `n ≥ 1`: the scaling only shrinks the
parameters, so the polydisc bound of `summable_paramMono` still applies. -/
theorem summable_scaledMono {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {R M : ℝ} (hR : 0 < R)
    {a : (Fin d → ℕ) → ℂ} (ha : ∀ κ, ‖a κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ))
    {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun κ : Fin d → ℕ =>
      a κ * ∏ ℓ, (lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hscale : ∀ ℓ, ‖lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)‖ < R := by
    intro ℓ
    have hle : (((n : ℝ)) ^ (-μ ℓ) : ℝ) ≤ 1 := by
      calc (((n : ℝ)) ^ (-μ ℓ) : ℝ) ≤ ((n : ℝ)) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hμ ℓ])
        _ = 1 := Real.rpow_zero _
    have hnn : (0 : ℝ) ≤ (((n : ℝ)) ^ (-μ ℓ) : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ‖lam ℓ‖ * (((n : ℝ)) ^ (-μ ℓ) : ℝ) ≤ ‖lam ℓ‖ * 1 :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖lam ℓ‖ := mul_one _
      _ < R := hlam ℓ
  exact (summable_paramMono hR ha hscale).of_norm.congr fun κ => by rw [paramMono]

/-! ### The low part contributes nothing on the stratum -/

/-- **The restriction step, analytically.**  If every level below `ρ` vanishes at `λ`, then along
the scaling the sub-`ρ` part of the coefficient is not merely negligible — it is *zero* at every
`n`.  The sum is finite, because only finitely many weights lie below `ρ`, and grouping it by
weight turns it into a sum of levels. -/
theorem scaledCoeff_lowPart_eq_zero {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ)
    {a : (Fin d → ℕ) → ℂ} {lam : Fin d → ℂ} {ρ : ℝ}
    (hlow : ∀ w < ρ, levelSum a μ w lam = 0) {n : ℕ} (hn : 0 < n) :
    scaledCoeff μ lam (lowPart μ ρ a) n = 0 := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set F : Finset (Fin d → ℕ) := (paramWeight_le_finite hμ ρ).toFinset with hF
  have hterm : ∀ κ : Fin d → ℕ,
      lowPart μ ρ a κ * ∏ ℓ, (lam ℓ * ((((n : ℝ)) ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ
        = lowPart μ ρ a κ * paramMono lam κ * ((((n : ℝ)) ^ (-paramWeight μ κ) : ℝ) : ℂ) := by
    intro κ
    rw [prod_scaled_eq μ hn' lam κ, mul_assoc]
  rw [scaledCoeff, tsum_congr hterm]
  have hsupp : ∀ κ ∉ F, lowPart μ ρ a κ * paramMono lam κ
      * ((((n : ℝ)) ^ (-paramWeight μ κ) : ℝ) : ℂ) = 0 := by
    intro κ hκ
    have hgt : ¬ paramWeight μ κ ≤ ρ := by
      rw [hF] at hκ
      exact fun h => hκ ((paramWeight_le_finite hμ ρ).mem_toFinset.mpr h)
    rw [lowPart, ite_eq_right (fun h => hgt h.le)]
    simp
  rw [tsum_eq_sum hsupp,
    ← Finset.sum_fiberwise_of_maps_to (g := paramWeight μ) (t := F.image (paramWeight μ))
      (fun κ hκ => Finset.mem_image_of_mem _ hκ)]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hw : w < ρ
  · have hfiber : F.filter (fun κ => paramWeight μ κ = w)
        = (paramWeight_eq_finite hμ w).toFinset := by
      ext κ
      simp only [Finset.mem_filter, hF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hw.le, h⟩⟩
    rw [hfiber]
    have hcongr : ∀ κ ∈ (paramWeight_eq_finite hμ w).toFinset,
        lowPart μ ρ a κ * paramMono lam κ * ((((n : ℝ)) ^ (-paramWeight μ κ) : ℝ) : ℂ)
          = (a κ * paramMono lam κ) * ((((n : ℝ)) ^ (-w) : ℝ) : ℂ) := by
      intro κ hκ
      have hκw : paramWeight μ κ = w := (paramWeight_eq_finite hμ w).mem_toFinset.mp hκ
      rw [lowPart, ite_eq_left (by rw [hκw]; exact hw), hκw]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← levelSum_eq_sum hμ a w lam,
      hlow w hw, zero_mul]
  · refine Finset.sum_eq_zero fun κ hκ => ?_
    have hκw : paramWeight μ κ = w := (Finset.mem_filter.mp hκ).2
    rw [lowPart, ite_eq_right (by rw [hκw]; exact hw)]
    simp

/-! ### The expansion at a level-minimal weight -/

/-- **`lem:appNF-order-strata` with the minimality taken on levels rather than on coefficients.**
The hypothesis is that every level below `ρ` vanishes *at the point* `λ`, which on a cancellation
stratum is weaker than the vanishing of the coefficients themselves. -/
theorem hasOrder_scaledCoeff_of_levels_below {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {R M : ℝ}
    (hR : 0 < R) {a : (Fin d → ℕ) → ℂ} (ha : ∀ κ, ‖a κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ))
    {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R) {ρ : ℝ}
    (hlow : ∀ w < ρ, levelSum a μ w lam = 0) :
    HasOrder (scaledCoeff μ lam a) ρ (levelSum a μ ρ lam) := by
  have halow : ∀ κ, ‖lowPart μ ρ a κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ) :=
    fun κ => (norm_lowPart_le μ ρ a κ).trans (ha κ)
  have hahigh : ∀ κ, ‖highPart μ ρ a κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ) :=
    fun κ => (norm_highPart_le μ ρ a κ).trans (ha κ)
  have hhigh : HasOrder (scaledCoeff μ lam (highPart μ ρ a)) ρ (levelSum a μ ρ lam) := by
    have h := hasOrder_scaled hR hahigh hlam (fun κ hκ => highPart_min hκ)
    rwa [levelSum_highPart_self] at h
  have hEq : ∀ n : ℕ, 1 ≤ n →
      scaledCoeff μ lam (highPart μ ρ a) n = scaledCoeff μ lam a n := by
    intro n hn
    have hslow := summable_scaledMono hμ hR halow hlam hn
    have hshigh := summable_scaledMono hμ hR hahigh hlam hn
    have hsplit : scaledCoeff μ lam a n
        = scaledCoeff μ lam (lowPart μ ρ a) n + scaledCoeff μ lam (highPart μ ρ a) n := by
      rw [scaledCoeff, scaledCoeff, scaledCoeff, ← hslow.tsum_add hshigh]
      exact tsum_congr fun κ => by rw [← lowPart_add_highPart μ ρ a κ, add_mul]
    rw [hsplit, scaledCoeff_lowPart_eq_zero hμ hlow (by omega : 0 < n), zero_add]
  refine hhigh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hEq n hn]

/-! ### The order relative to a stratum -/

/-- **The order of a coefficient family relative to a set of parameters.**  The least weight whose
level does not vanish identically on `S`.  On `S = univ` this is `paramOrder`; on a proper stratum
it can be larger, which is the point. -/
noncomputable def paramOrderOn (μ : Fin d → ℝ) (a : (Fin d → ℕ) → ℂ)
    (S : Set (Fin d → ℂ)) : ℝ :=
  sInf {w : ℝ | ∃ lam ∈ S, levelSum a μ w lam ≠ 0}

/-- **The relative order is attained.**  The candidate weights below any one of them are finitely
many, by `paramWeight_le_finite`, so the infimum is a minimum. -/
theorem isLeast_paramOrderOn {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {a : (Fin d → ℕ) → ℂ}
    {S : Set (Fin d → ℂ)} {w₀ : ℝ} (hw₀ : ∃ lam ∈ S, levelSum a μ w₀ lam ≠ 0) :
    IsLeast {w : ℝ | ∃ lam ∈ S, levelSum a μ w lam ≠ 0} (paramOrderOn μ a S) := by
  classical
  set W : Set ℝ := {w : ℝ | ∃ lam ∈ S, levelSum a μ w lam ≠ 0} with hWdef
  have hsub : ∀ w ∈ W, ∃ κ, paramWeight μ κ = w ∧ a κ ≠ 0 := by
    rintro w ⟨lam, -, hne⟩
    exact exists_coeff_ne_zero_of_levelSum hne
  have hfin : {κ : Fin d → ℕ | paramWeight μ κ ≤ w₀}.Finite := paramWeight_le_finite hμ w₀
  set V : Finset ℝ := (hfin.toFinset.image (paramWeight μ)).filter (fun w => w ∈ W) with hVdef
  have hmemV : ∀ w, w ∈ V ↔ (w ∈ W ∧ w ≤ w₀) := by
    intro w
    rw [hVdef, Finset.mem_filter]
    constructor
    · rintro ⟨himg, hwW⟩
      obtain ⟨κ, hκ, hκw⟩ := Finset.mem_image.mp himg
      exact ⟨hwW, by rw [← hκw]; exact hfin.mem_toFinset.mp hκ⟩
    · rintro ⟨hwW, hle⟩
      obtain ⟨κ, hκw, -⟩ := hsub w hwW
      exact ⟨Finset.mem_image.mpr
        ⟨κ, hfin.mem_toFinset.mpr (show paramWeight μ κ ≤ w₀ by rw [hκw]; exact hle), hκw⟩, hwW⟩
  have hne₀ : w₀ ∈ V := (hmemV w₀).mpr ⟨hw₀, le_rfl⟩
  obtain ⟨ρ, hρV, hρmin⟩ := V.exists_min_image id ⟨w₀, hne₀⟩
  obtain ⟨hρW, hρle⟩ := (hmemV ρ).mp hρV
  have hleast : IsLeast W ρ := by
    refine ⟨hρW, fun w hw => ?_⟩
    by_cases hle : w ≤ w₀
    · exact hρmin w ((hmemV w).mpr ⟨hw, hle⟩)
    · exact le_trans hρle (le_of_lt (lt_of_not_ge hle))
  rw [paramOrderOn, ← hWdef, hleast.csInf_eq]
  exact hleast

/-- The recomputed leading function does not vanish identically on the stratum: this is the
paper's "`γ_j` analytic on `Σ` and not identically zero there". -/
theorem exists_levelSum_paramOrderOn_ne_zero {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ)
    {a : (Fin d → ℕ) → ℂ} {S : Set (Fin d → ℂ)} {w₀ : ℝ}
    (hw₀ : ∃ lam ∈ S, levelSum a μ w₀ lam ≠ 0) :
    ∃ lam ∈ S, levelSum a μ (paramOrderOn μ a S) lam ≠ 0 :=
  (isLeast_paramOrderOn hμ hw₀).1

/-- **The expansion on the stratum.**  At every point of `S` the coefficient carries the relative
order, with the recomputed level as its leading value. -/
theorem hasOrder_scaledCoeff_on {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {R M : ℝ} (hR : 0 < R)
    {a : (Fin d → ℕ) → ℂ} (ha : ∀ κ, ‖a κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ))
    {S : Set (Fin d → ℂ)} {lam : Fin d → ℂ} (hlamS : lam ∈ S) (hlam : ∀ ℓ, ‖lam ℓ‖ < R)
    {w₀ : ℝ} (hw₀ : ∃ lam' ∈ S, levelSum a μ w₀ lam' ≠ 0) :
    HasOrder (scaledCoeff μ lam a) (paramOrderOn μ a S)
      (levelSum a μ (paramOrderOn μ a S) lam) := by
  refine hasOrder_scaledCoeff_of_levels_below hμ hR ha hlam fun w hw => ?_
  by_contra hne
  exact absurd ((isLeast_paramOrderOn hμ hw₀).2 ⟨lam, hlamS, hne⟩) (not_le.mpr hw)

/-- **Restricting can only raise the order.**  The monotonicity that orders the recursion. -/
theorem paramOrder_le_paramOrderOn {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {a : (Fin d → ℕ) → ℂ}
    {S : Set (Fin d → ℂ)} {w₀ : ℝ} (hw₀ : ∃ lam ∈ S, levelSum a μ w₀ lam ≠ 0) :
    paramOrder μ a ≤ paramOrderOn μ a S := by
  obtain ⟨lam, -, hne⟩ := (isLeast_paramOrderOn hμ hw₀).1
  obtain ⟨κ, hκw, hκa⟩ := exists_coeff_ne_zero_of_levelSum hne
  exact hκw ▸ paramOrder_le hμ hκa

/-- **No recursion is needed off the cancellation locus.**  Where the ambient leading function
survives somewhere on `S`, the relative order is the ambient one. -/
theorem paramOrderOn_eq_paramOrder {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {a : (Fin d → ℕ) → ℂ}
    {S : Set (Fin d → ℂ)}
    (hgen : ∃ lam ∈ S, levelSum a μ (paramOrder μ a) lam ≠ 0) :
    paramOrderOn μ a S = paramOrder μ a :=
  le_antisymm ((isLeast_paramOrderOn hμ hgen).2 hgen) (paramOrder_le_paramOrderOn hμ hgen)

/-- The relatively generic part of a stratum is open in the ambient space, being where a
polynomial does not vanish, and by `exists_levelSum_paramOrderOn_ne_zero` it meets `S`. -/
theorem isOpen_generic_paramOrderOn {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) (a : (Fin d → ℕ) → ℂ)
    (S : Set (Fin d → ℂ)) :
    IsOpen {lam : Fin d → ℂ | levelSum a μ (paramOrderOn μ a S) lam ≠ 0} :=
  isOpen_levelSum_ne_zero hμ a _

/-! ### The two orders are genuinely different

The family `u₁ - u₂ + u₁²` at equal weights.  Its least weight is `1`, carrying the level
`λ₁ - λ₂`, which is not the zero polynomial but vanishes identically on `\{λ₁ = λ₂\}`; there the
order is `2` and the leading function is `λ₁²`.  Without this the relative order could be the
ambient one always, and the recursion of `eq:appNF-adapted-orders` would be empty. -/

/-- The support of the example: the multi-indices of `u₁`, `u₂` and `u₁²`. -/
def exSupport : Finset (Fin 2 → ℕ) := {![1, 0], ![0, 1], ![2, 0]}

/-- The coefficients of `u₁ - u₂ + u₁²`. -/
noncomputable def exCoeff : (Fin 2 → ℕ) → ℂ :=
  fun κ => if κ = ![1, 0] then 1 else if κ = ![0, 1] then -1 else if κ = ![2, 0] then 1 else 0

/-- Equal weights `μ = (1,1)`. -/
def exWeight : Fin 2 → ℝ := fun _ => 1

/-- The cancellation stratum `\{λ₁ = λ₂\}`, on which the weight-`1` level vanishes. -/
def exStratum : Set (Fin 2 → ℂ) := {lam | lam 0 = lam 1}

theorem exWeight_pos : ∀ ℓ, 0 < exWeight ℓ := fun _ => one_pos

theorem paramWeight_exWeight (κ : Fin 2 → ℕ) :
    paramWeight exWeight κ = (κ 0 : ℝ) + (κ 1 : ℝ) := by
  simp [paramWeight, exWeight, Fin.sum_univ_two]

theorem exCoeff_eq_zero_of_not_mem {κ : Fin 2 → ℕ} (hκ : κ ∉ exSupport) : exCoeff κ = 0 := by
  simp only [exSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hκ
  rw [exCoeff, ite_eq_right hκ.1, ite_eq_right hκ.2.1, ite_eq_right hκ.2.2]

theorem exSum (f : (Fin 2 → ℕ) → ℂ) :
    ∑ κ ∈ exSupport, f κ = f ![1, 0] + f ![0, 1] + f ![2, 0] := by
  rw [exSupport, show ({![1, 0], ![0, 1], ![2, 0]} : Finset (Fin 2 → ℕ))
      = insert ![1, 0] (insert ![0, 1] {![2, 0]}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- The level of the example at every weight: `λ₁ - λ₂` at `1`, `λ₁²` at `2`, and nothing else. -/
theorem levelSum_exCoeff (w : ℝ) (lam : Fin 2 → ℂ) :
    levelSum exCoeff exWeight w lam
      = (if (1 : ℝ) = w then lam 0 - lam 1 else 0) + (if (2 : ℝ) = w then lam 0 ^ 2 else 0) := by
  rw [levelSum_eq_sum_of_support (s := exSupport) (fun _ hκ => exCoeff_eq_zero_of_not_mem hκ),
    Finset.sum_filter, exSum]
  have h1 : paramWeight exWeight ![1, 0] = 1 := by rw [paramWeight_exWeight]; norm_num
  have h2 : paramWeight exWeight ![0, 1] = 1 := by rw [paramWeight_exWeight]; norm_num
  have h3 : paramWeight exWeight ![2, 0] = 2 := by rw [paramWeight_exWeight]; norm_num
  have hm1 : paramMono lam ![1, 0] = lam 0 := by
    simp [paramMono, Fin.prod_univ_two]
  have hm2 : paramMono lam ![0, 1] = lam 1 := by
    simp [paramMono, Fin.prod_univ_two]
  have hm3 : paramMono lam ![2, 0] = lam 0 ^ 2 := by
    simp [paramMono, Fin.prod_univ_two]
  have hc1 : exCoeff ![1, 0] = 1 := by rw [exCoeff, ite_eq_left rfl]
  have hc2 : exCoeff ![0, 1] = -1 := by
    rw [exCoeff, ite_eq_right (by decide), ite_eq_left rfl]
  have hc3 : exCoeff ![2, 0] = 1 := by
    rw [exCoeff, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  rw [h1, h2, h3, hm1, hm2, hm3, hc1, hc2, hc3]
  split_ifs <;> ring

/-- The ambient order of the example is `1`. -/
theorem paramOrder_exCoeff : paramOrder exWeight exCoeff = 1 := by
  have hleast : IsLeast {w : ℝ | ∃ κ, paramWeight exWeight κ = w ∧ exCoeff κ ≠ 0} 1 := by
    constructor
    · refine ⟨![1, 0], by rw [paramWeight_exWeight]; norm_num, ?_⟩
      rw [exCoeff, ite_eq_left rfl]
      exact one_ne_zero
    · rintro w ⟨κ, hκw, hκa⟩
      have hmem : κ ∈ exSupport := by
        by_contra hc
        exact hκa (exCoeff_eq_zero_of_not_mem hc)
      simp only [exSupport, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h <;> subst h <;>
        rw [← hκw, paramWeight_exWeight] <;> norm_num
  rw [paramOrder, hleast.csInf_eq]

/-- The order on the cancellation stratum is `2`: the weight-`1` level vanishes there. -/
theorem paramOrderOn_exCoeff : paramOrderOn exWeight exCoeff exStratum = 2 := by
  have hleast : IsLeast {w : ℝ | ∃ lam ∈ exStratum, levelSum exCoeff exWeight w lam ≠ 0} 2 := by
    constructor
    · refine ⟨![1, 1], by simp [exStratum], ?_⟩
      rw [levelSum_exCoeff]
      norm_num
    · rintro w ⟨lam, hlam, hne⟩
      by_contra hlt
      refine hne ?_
      rw [levelSum_exCoeff, ite_eq_right (fun h => hlt (le_of_eq h)), add_zero]
      by_cases hw : (1 : ℝ) = w
      · rw [ite_eq_left hw, sub_eq_zero]
        exact hlam
      · rw [ite_eq_right hw]
  rw [paramOrderOn, hleast.csInf_eq]

/-- **Non-vacuity.**  Restricting to a cancellation stratum strictly raises the order. -/
theorem paramOrder_lt_paramOrderOn_example :
    paramOrder exWeight exCoeff < paramOrderOn exWeight exCoeff exStratum := by
  rw [paramOrder_exCoeff, paramOrderOn_exCoeff]
  norm_num

end NewtonBoundary
