-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedValueRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedValueRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedValueRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingLeftRow5
import SkewRibbonRecognition.Cofaces.MixedF1Eval

/-!
# The mixed response value is minus the row `λ` read at the column

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): at a point of the wave-free mixed chart
whose alphabet is the coherent letters on `[0, N_J]`, the value of the first response at the
denominator coordinate `g` is `-∑_{x ∈ X_J} λ_x h_{x - d}`, `d = g - δ`, for `0 < d`.

* `mixedTheta_coeff_one`: the coefficient of `u¹` of `Θ_d`.
* `pointAlphabet_eq_cohH`: the point alphabet is `cohH` up to `N_J`.
* `mixedPointValue_eq_row`: the value.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

theorem mixedTheta_coeff_one {K : Type*} [Field K] (h : ℤ → K) (r : ℕ) {k : ℕ}
    (ρ κ : Fin k → ℤ) (σ : Fin k) (d : ℤ) :
    PowerSeries.coeff 1 (mixedTheta h r ρ κ σ d) =
      ∑ b, (PowerSeries.coeff 1 (mixedEll h r ρ κ σ b) * h (ρ b - d) +
        PowerSeries.coeff 0 (mixedEll h r ρ κ σ b) * h ((r : ℤ) + ρ b - d)) := by
  unfold mixedTheta
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [respSeries]
  ring_nf

/-- **The point alphabet is the coherent alphabet up to `N_J`.** -/
theorem pointAlphabet_eq_cohH {L : LandingData} {s t : ℤ} (c : LandingCoords L → CohField)
    (hal : ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n)
    (n : ℤ) (hn : n ≤ (span L.μ.E : ℤ)) : pointAlphabet c s.toNat t.toNat n = cohH n := by
  unfold pointAlphabet
  by_cases h0 : n < 0
  · rw [if_pos h0, cohH_neg n h0]
  · rw [if_neg h0]
    have := hal n.toNat (by omega)
    rw [this, Int.toNat_of_nonneg (by omega)]

/-- **The canonical listings of a mixed landing.** -/
theorem landing_listing_facts {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) :
    Function.Injective (listOf (landingRows L) (landingRows L).card) ∧
      Function.Injective (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) ∧
      (∀ y, y ∈ nativeRows L.μ ↔
        ∃ i, listOf (landingRows L) (landingRows L).card i = y) ∧
      (∀ y, y ∈ nativeCols L.μ t ↔
        ∃ j, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card j = y) := by
  have hcard : (landingColsMix L s.toNat t.toNat).card = (landingRows L).card := by
    rw [landingColsMix_eq hc hph, landingRows_eq L]
    exact (native_counts L.legal hc hph).1
  have lρ : listOf (landingRows L) (landingRows L).card =
      fun i => (landingRows L).orderEmbOfFin rfl i := by
    unfold listOf; rw [dite_eq_left rfl]
  have lκ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card =
      fun i => (landingColsMix L s.toNat t.toNat).orderEmbOfFin hcard i := by
    unfold listOf; rw [dite_eq_left hcard]
  rw [lρ, lκ]
  refine ⟨(Finset.orderEmbOfFin _ _).injective, (Finset.orderEmbOfFin _ _).injective,
    fun y => ?_, fun y => ?_⟩
  · rw [← landingRows_eq L]
    constructor
    · intro hy
      have : y ∈ Set.range ((landingRows L).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i
  · rw [← landingColsMix_eq hc hph]
    constructor
    · intro hy
      have : y ∈ Set.range ((landingColsMix L s.toNat t.toNat).orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i

/-- **The value of the mixed response is minus the row read at the column.** -/
theorem mixedPointValue_eq_row {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) (c : LandingCoords L → CohField)
    (hal : ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n)
    {σ : Fin (landingRows L).card}
    (hσ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s)
    (g : OutsideG L.μ.E L.μ.width) (hd : 0 < (g.val : ℤ) - L.δ) :
    mixedPointValue c s.toNat t.toNat σ g =
      -∑ x ∈ betaX L.μ.E, ellResp (pointAlphabet c s.toNat t.toNat) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ x *
          cohH (x - ((g.val : ℤ) - L.δ)) := by
  obtain ⟨hρi, hκi, hρ, hκ⟩ := landing_listing_facts hc hph
  set h := pointAlphabet c s.toNat t.toNat with hhdef
  have hh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = cohH n := fun n hn =>
    pointAlphabet_eq_cohH c hal n hn
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  unfold mixedPointValue mixedFG
  rw [← hhdef, map_neg, mixedTheta_coeff_one]
  rw [sum_betaX_leftRow hc hph _ _ hρi hκi hρ hκ h hh hσ (fun x => cohH (x - ((g.val : ℤ) - L.δ)))]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph _ _ hρi hκi hρ hκ h hh hσ
  set ρ' := listOf (landingRows L) (landingRows L).card with hρ'
  simp only [outsidePosG]
  rw [hh _ (by have := (hb1 b).2; omega), hrz]
  by_cases hv : ρ' b ≤ (L.μ.width : ℤ)
  · rw [hh _ (by omega)]
  · have hz : PowerSeries.coeff 0 (mixedEll h L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ b) = 0 := by
      rw [mixedEll_coeff_zero _ _ _ _ _ _ (jtG_h_det_ne_zero hc hph _ _ hρi hκi hρ hκ h hh hσ)]
      exact jtG_h_inv_private_zero hc hph _ _ hρi hκi hρ hκ h hh hσ (by omega)
    rw [hz, zero_mul, zero_mul]

end SkewRibbonRecognition
