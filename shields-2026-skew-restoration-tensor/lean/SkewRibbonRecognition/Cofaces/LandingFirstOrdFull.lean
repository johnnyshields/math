-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingFirstOrdFull.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingFirstOrdFull.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingFirstOrdFull.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingFirstOrd

/-!
# All entries of the first response of an ordinary landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:row-value`): the entries of
`landingF₁` for an ordinary landing, read off the extended row record `Λ` and the residual `Θ`.

* `coeff_one_lambdaSeries`: `[u¹] Λ_b` is `[u¹] Λ_{b mod r}`, `[u⁰] Λ_{b mod r}`, or `0`, according
  as `⌊b / r⌋` is `0`, `1`, or larger (and `0` for `b < 0`).
* `landingF₁_inl_eq`, `landingF₁_inr_eq`: the numerator and denominator entries of `landingF₁`.
* `landingF₁_inl_native`: at a native row `b ≠ s`, `F₁ = [u¹] L_b`; `landingF₁_inl_wave`: at
  `r + b`, `F₁ = [u⁰] L_b`, nonzero at a marked row (`landingF₁_inl_wave_ne_zero`).
* `landingF₁_inl_contact`, `landingF₁_inl_absent`, `landingF₁_inl_neg`, `landingF₁_inl_high`: the
  entries that vanish.
* `coeff_one_thetaSeries`: the first-order coefficient of `Θ_d` through `L₀` and `L₁`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

section Lambda

variable {K : Type*} [Field K] {k : ℕ} (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)

theorem lambdaBase_of_contact : lambdaBase h r s B₀ C₀ s = -1 := by simp [lambdaBase]

theorem lambdaBase_of_row {b : ℤ} (hbs : b ≠ s) {β : Fin k} (hβ : B₀ β = b)
    (hB : Function.Injective B₀) :
    lambdaBase h r s B₀ C₀ b = Comparison.leftRecord h r s B₀ C₀ β := by
  classical
  unfold lambdaBase rowRecordAt
  have hex : ∃ b', B₀ b' = b := ⟨β, hβ⟩
  rw [if_neg hbs, dif_pos hex, hB (hex.choose_spec.trans hβ.symm)]

theorem lambdaBase_of_absent {b : ℤ} (hbs : b ≠ s) (hb : ∀ β, B₀ β ≠ b) :
    lambdaBase h r s B₀ C₀ b = 0 := by
  classical
  unfold lambdaBase rowRecordAt
  rw [if_neg hbs, dif_neg (fun ⟨β, hβ⟩ => hb β hβ)]

/-- **The coefficients of `Λ` up to order one.** -/
theorem coeff_one_lambdaSeries (hr : 0 < r) (b : ℤ) :
    PowerSeries.coeff 1 (lambdaSeries h r s B₀ C₀ b) =
      if b < 0 then 0 else if b / (r : ℤ) = 0 then
        PowerSeries.coeff 1 (lambdaBase h r s B₀ C₀ (b % (r : ℤ)))
      else if b / (r : ℤ) = 1 then PowerSeries.coeff 0 (lambdaBase h r s B₀ C₀ (b % (r : ℤ)))
      else 0 := by
  unfold lambdaSeries
  by_cases hb : b < 0
  · simp [hb]
  · rw [if_neg hb, if_neg hb, PowerSeries.coeff_X_pow_mul']
    have hq : 0 ≤ b / (r : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    by_cases h0 : b / (r : ℤ) = 0
    · rw [h0]; simp
    · by_cases h1 : b / (r : ℤ) = 1
      · rw [if_neg h0, if_pos h1, h1]; simp
      · rw [if_neg h0, if_neg h1, if_neg]
        omega

end Lambda

section Entries

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)

omit hc hW hph in
/-- The numerator entries of `landingF₁` of an ordinary landing are the first coefficients of
`Λ_{p - δ}`. -/
theorem landingF₁_inl_eq (hc : L.μ.case = .a) (a b : ℕ) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) :
    landingF₁ L a b σ (.inl p) =
      PowerSeries.coeff 1 (lambdaSeries (landingBaseAlphabet L a b) L.μ.period.toNat a
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L b) (landingRows L).card) (p.val - L.δ)) := by
  unfold landingF₁
  dsimp only
  rw [if_neg (not_isMixed_of_a hc)]
  rfl

omit hc hW hph in
/-- The denominator entries of `landingF₁` of an ordinary landing are the first coefficients of
`Θ_{g - δ}`. -/
theorem landingF₁_inr_eq (hc : L.μ.case = .a) (a b : ℕ) (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width) :
    landingF₁ L a b σ (.inr g) =
      PowerSeries.coeff 1 (thetaSeries (landingBaseAlphabet L a b) L.μ.period.toNat a
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L b) (landingRows L).card) (g.val - L.δ)) := by
  unfold landingF₁
  dsimp only
  rw [if_neg (not_isMixed_of_a hc)]
  rfl

include hc hW hph

omit hc hW hph in
/-- **The first-order coefficient of the residual `Θ_d`.** -/
theorem coeff_one_thetaSeries {K : Type*} [Field K] {k : ℕ} (h : ℤ → K) (r : ℕ) (s : ℤ)
    (B₀ C₀ : Fin k → ℤ) (d : ℤ) :
    PowerSeries.coeff 1 (thetaSeries h r s B₀ C₀ d) =
      h ((r : ℤ) + (s - d)) - ∑ β, (PowerSeries.coeff 1 (Comparison.leftRecord h r s B₀ C₀ β) * h (B₀ β - d) +
        PowerSeries.coeff 0 (Comparison.leftRecord h r s B₀ C₀ β) * h ((r : ℤ) + (B₀ β - d))) := by
  have hmul : ∀ F G : PowerSeries K, PowerSeries.coeff 1 (F * G) =
      PowerSeries.coeff 1 F * PowerSeries.coeff 0 G +
        PowerSeries.coeff 0 F * PowerSeries.coeff 1 G := by
    intro F G
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    ring
  have hr1 : ∀ e : ℤ, PowerSeries.coeff 1 (respSeries h r e) = h ((r : ℤ) + e) := fun e => by
    simp [respSeries]
  have hr0 : ∀ e : ℤ, PowerSeries.coeff 0 (respSeries h r e) = h e := fun e => by
    simp [respSeries]
  unfold thetaSeries
  rw [map_sub, map_sum, hr1]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hmul, hr1, hr0]

omit hc hW hph in
theorem landingRows_bounds (x : ℤ) (hx : x ∈ landingRows L) : 0 < x ∧ x < L.μ.period := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  rw [landingRows_eq L] at hx
  unfold nativeRows at hx
  obtain ⟨hxX, hxr⟩ := Finset.mem_filter.1 hx
  exact ⟨by have := ((mem_betaX_iff_Xw hJ x).1 hxX).1; omega, hxr⟩

omit hc hW hph in
theorem period_toNat_pos (L : LandingData) : 0 < L.μ.period.toNat ∧
    ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := by
  obtain ⟨hr1, -⟩ := period_span L.legal
  omega

omit hW hph in
/-- **A negative index gives `0`.** -/
theorem landingF₁_inl_neg (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (a b : ℕ) (hp : p.val - L.δ < 0) : landingF₁ L a b σ (.inl p) = 0 := by
  rw [landingF₁_inl_eq hc, coeff_one_lambdaSeries _ _ _ _ _ (period_toNat_pos L).1, if_pos hp]

omit hW hph in
/-- **From the second period on, the first response vanishes.** -/
theorem landingF₁_inl_high (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (a b : ℕ) (hp : 2 * L.μ.period ≤ p.val - L.δ) : landingF₁ L a b σ (.inl p) = 0 := by
  obtain ⟨hr0, hrz⟩ := period_toNat_pos L
  rw [landingF₁_inl_eq hc, coeff_one_lambdaSeries _ _ _ _ _ hr0, if_neg (by omega), if_neg,
    if_neg]
  · have : 2 ≤ (p.val - L.δ) / (L.μ.period.toNat : ℤ) := by
      rw [hrz]; exact (Int.le_ediv_iff_mul_le (by omega)).2 (by omega)
    omega
  · have : 2 ≤ (p.val - L.δ) / (L.μ.period.toNat : ℤ) := by
      rw [hrz]; exact (Int.le_ediv_iff_mul_le (by omega)).2 (by omega)
    omega

/-- **At a native row `b ≠ s`, the first response is `[u¹] L_b`.** -/
theorem landingF₁_inl_native (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (hbm : p.val - L.δ ∈ landingRows L) (hbs : p.val - L.δ ≠ s) (β : Fin (landingRows L).card)
    (hβ : listOf (landingRows L) (landingRows L).card β = p.val - L.δ) :
    landingF₁ L s.toNat t.toNat σ (.inl p) =
      PowerSeries.coeff 1 (Comparison.leftRecord (landingBaseAlphabet L s.toNat t.toNat)
        L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) β) := by
  obtain ⟨hr0, hrz⟩ := period_toNat_pos L
  obtain ⟨hb0, hbr⟩ := landingRows_bounds _ hbm
  have hsz : ((s.toNat : ℕ) : ℤ) = s := by
    obtain ⟨hs1, -⟩ := ordWords L.legal hW hc hph; omega
  rw [landingF₁_inl_eq hc, coeff_one_lambdaSeries _ _ _ _ _ hr0, hsz, if_neg (by omega), hrz,
    Int.ediv_eq_zero_of_lt (by omega) hbr, if_pos rfl, Int.emod_eq_of_lt (by omega) hbr,
    lambdaBase_of_row _ _ _ _ _ hbs hβ (listOf_injective _ rfl)]

/-- **At `r + b` for a native row `b ≠ s`, the first response is `[u⁰] L_b`.** -/
theorem landingF₁_inl_wave (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (hbm : p.val - L.δ - L.μ.period ∈ landingRows L) (hbs : p.val - L.δ - L.μ.period ≠ s)
    (β : Fin (landingRows L).card)
    (hβ : listOf (landingRows L) (landingRows L).card β = p.val - L.δ - L.μ.period) :
    landingF₁ L s.toNat t.toNat σ (.inl p) =
      PowerSeries.coeff 0 (Comparison.leftRecord (landingBaseAlphabet L s.toNat t.toNat)
        L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) β) := by
  obtain ⟨hr0, hrz⟩ := period_toNat_pos L
  obtain ⟨hb0, hbr⟩ := landingRows_bounds _ hbm
  have hsz : ((s.toNat : ℕ) : ℤ) = s := by
    obtain ⟨hs1, -⟩ := ordWords L.legal hW hc hph; omega
  have hdm := (Int.ediv_emod_unique (a := p.val - L.δ) (b := (L.μ.period.toNat : ℤ)) (q := 1)
    (r := p.val - L.δ - L.μ.period) (by omega)).2 ⟨by omega, by omega, by omega⟩
  have hq := hdm.1
  have hm := hdm.2
  rw [landingF₁_inl_eq hc, coeff_one_lambdaSeries _ _ _ _ _ hr0, hsz, if_neg (by omega), hq,
    if_neg (by omega), if_pos rfl, hm,
    lambdaBase_of_row _ _ _ _ _ hbs hβ (listOf_injective _ rfl)]

/-- **At a marked row, the wave entry of the first response is nonzero.** -/
theorem landingF₁_inl_wave_ne_zero (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (hbm : p.val - L.δ - L.μ.period ∈ landingRows L)
    (hbs : p.val - L.δ - L.μ.period ≠ s) (β : Fin (landingRows L).card)
    (hβ : listOf (landingRows L) (landingRows L).card β = p.val - L.δ - L.μ.period)
    (hcut : listOf (landingRows L) (landingRows L).card β ∈ cutBp L.μ) :
    landingF₁ L s.toNat t.toNat σ (.inl p) ≠ 0 := by
  rw [landingF₁_inl_wave hc hW hph σ p hbm hbs β hβ]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact ordinary_high_row_ne_zero hc hph hW hcut

/-- **At the contact row `s` the first response is `0`; at `r + s` it is `-1`.** -/
theorem landingF₁_inl_contact (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (hp : p.val - L.δ = s) : landingF₁ L s.toNat t.toNat σ (.inl p) = 0 := by
  obtain ⟨hr0, hrz⟩ := period_toNat_pos L
  obtain ⟨hs1, hsv, -, -, hv1, hvr, -⟩ := ordWords L.legal hW hc hph
  have hsz : ((s.toNat : ℕ) : ℤ) = s := by omega
  rw [landingF₁_inl_eq hc, coeff_one_lambdaSeries _ _ _ _ _ hr0, hsz, if_neg (by omega), hrz,
    Int.ediv_eq_zero_of_lt (by omega) (by omega), if_pos rfl,
    Int.emod_eq_of_lt (by omega) (by omega), hp, lambdaBase_of_contact]
  simp

theorem landingF₁_inl_contact_wave (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (hp : p.val - L.δ = L.μ.period + s) :
    landingF₁ L s.toNat t.toNat σ (.inl p) = -1 := by
  obtain ⟨hr0, hrz⟩ := period_toNat_pos L
  obtain ⟨hs1, hsv, -, -, hv1, hvr, -⟩ := ordWords L.legal hW hc hph
  have hsz : ((s.toNat : ℕ) : ℤ) = s := by omega
  have e : p.val - L.δ = s + 1 * (L.μ.period.toNat : ℤ) := by rw [hp, hrz]; ring
  have hq : (p.val - L.δ) / (L.μ.period.toNat : ℤ) = 1 := by
    rw [e, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp
  have hm : (p.val - L.δ) % (L.μ.period.toNat : ℤ) = s := by
    rw [e, Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [landingF₁_inl_eq hc, coeff_one_lambdaSeries _ _ _ _ _ hr0, hsz, if_neg (by omega), hq,
    if_neg (by omega), if_pos rfl, hm, lambdaBase_of_contact]
  simp

/-- **A native index that is not a row gives `0`.** -/
theorem landingF₁_inl_absent (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (hb0 : 0 ≤ p.val - L.δ) (hbr : p.val - L.δ < L.μ.period) (hbs : p.val - L.δ ≠ s)
    (hbm : p.val - L.δ ∉ landingRows L) : landingF₁ L s.toNat t.toNat σ (.inl p) = 0 := by
  obtain ⟨hr0, hrz⟩ := period_toNat_pos L
  have hsz : ((s.toNat : ℕ) : ℤ) = s := by
    obtain ⟨hs1, -⟩ := ordWords L.legal hW hc hph; omega
  have habs : ∀ β, listOf (landingRows L) (landingRows L).card β ≠ p.val - L.δ := fun β hβ =>
    hbm ((mem_image_listOf _ rfl _).1 (hβ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ β)))
  rw [landingF₁_inl_eq hc, coeff_one_lambdaSeries _ _ _ _ _ hr0, hsz, if_neg (by omega), hrz,
    Int.ediv_eq_zero_of_lt hb0 hbr, if_pos rfl, Int.emod_eq_of_lt hb0 hbr,
    lambdaBase_of_absent _ _ _ _ _ hbs habs]
  simp

end Entries

end SkewRibbonRecognition
