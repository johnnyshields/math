/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedActiveClock
import SkewRibbonRecognition.Children.MixedNativeCurrent
import SkewRibbonRecognition.Children.MixedNativeHeads

/-!
# The signed mixed native gates at the actual current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native` and `ph:first-response`.

Both signed gates follow from the current and the two actual opposite coface values.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

/-- An active pair has both shifted targets below the period, without the weight line. -/
theorem mixed_unwrapped_targets_of_current
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0) :
    a.val - L.δ < L.μ.period ∧ b.val - L.δ < L.μ.period := by
  have hph := hasPhases_of_isPhases hc hp
  have hf := active_hent hc hph σ hσ a b hne
  have hf' : partialField (inFine L (.inr a)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr b)) ≠ 0 := by
    rw [fine_skew_of_landing_skew hb hcur hc hp σ hσ b a]
    exact neg_ne_zero.mpr hf
  exact ⟨lt_of_not_ge fun h => hf (mixed_wrapped_first_entry_zero hc hph σ hσ a (.inr b) h),
    lt_of_not_ge fun h => hf' (mixed_wrapped_first_entry_zero hc hph σ hσ b (.inr a) h)⟩

/-- The negative-shift private gate does not use a weight line or coface equation. -/
theorem mixed_native_negative_of_current
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width) (hδ : L.δ < 0)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0) :
    PrivateMixed L.μ L.δ a.val b.val := by
  obtain ⟨ha, hb'⟩ := mixed_unwrapped_targets_of_current hb hcur hc hp σ hσ a b hne
  have hva := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have hvb := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
  exact ⟨hva, hvb, by omega, by omega, by omega, by omega, ha, hb'⟩

set_option maxHeartbeats 12800000 in
/-- The two unamplified coface values at an active pair of the actual current. -/
theorem mixed_CF0_of_current
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0) :
    MixedCF0 L.μ s t a.val b.val := by
  have hph := hasPhases_of_isPhases hc hph0
  have hline := (mixed_active_line_of_current hb hcur hc hph0 σ hσ a b hne).1
  obtain ⟨har, hbr⟩ := mixed_unwrapped_targets_of_current hb hcur hc hph0 σ hσ a b hne
  have hsk := mixedSkewGG_of_current hb hcur hc hph0 σ (by simpa using hσ) b a
  simp only [Int.toNat_natCast] at hsk
  have hne' : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr b) (.inr a) ≠ 0 := by
    rw [hsk]; exact neg_ne_zero.mpr hne
  obtain ⟨q, hq, hA, hfa⟩ := mixed_intercept_exclusion_of_current hb hcur hc hph0 σ hσ a b hne
  obtain ⟨q', _, hA', hfb⟩ := mixed_intercept_exclusion_of_current hb hcur hc hph0 σ hσ b a hne'
  have hskf := fine_skew_of_landing_skew hb hcur hc hph0 σ hσ b a
  rw [hA', hA] at hskf
  have hq' : q' = -q := by exact_mod_cast hskf
  obtain ⟨z, _, hout, hgt, hr, hG, hag⟩ := mixed_finePoint_with_coframes hc hph
  simp only [Int.toNat_natCast] at hG hag
  obtain ⟨hBi, hCi, hBs, hCs⟩ := LamPort.landing_listing_facts hc hph
  simp only [Int.toNat_natCast] at hBi hCi hBs hCs
  have hag' (m : ℤ) (hm : m < span L.μ.E) : pointAlphabet z s t m = hΛ m := by
    by_cases h0 : 0 ≤ m
    · exact hag m h0 hm
    · simp [pointAlphabet, show m < 0 by omega, hΛ_of_neg (show m < 0 by omega)]
  have hD := BandPort.jtG_h_det_ne_zero hc hph _ _ hBi hCi hBs hCs _ hag' hσ
  have ha := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have hb' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
  have hδ : L.δ = (L.μ.width : ℤ)-L.w := rfl
  refine mixedCF0_of_zero_return_reads hc hph σ hσ a b hline (by omega) har (by omega)
    hbr q hq z (hr 1) hG hag hout hgt
    (mixed_point_affine_of_neutral hc hph σ hσ a b q hfa z hr hG hD) ?_
  simpa [hq'] using mixed_point_affine_of_neutral hc hph σ hσ b a q' hfb z hr hG hD

/-- The positive-shift genuine-head alternative in the complete native-word lemma. -/
theorem mixed_native_positive_of_current
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width) (hδ : 0 < L.δ)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0) :
    ∃ Sa Sb : Diagram, IsConnectedSkew Sa ∧ IsConnectedSkew Sb ∧
      (∀ x ≤ span Sa, closedX Sa x = closedX L.μ.E x) ∧
      (∀ x ≤ span Sb, closedX Sb x = closedX L.μ.E x) ∧
      b.val ≤ (span Sa : ℤ) ∧ (span L.μ.E : ℤ) - (a.val - L.δ) ≤ span Sa ∧
      a.val ≤ (span Sb : ℤ) ∧ (span L.μ.E : ℤ) - (b.val - L.δ) ≤ span Sb ∧
      (((span Sa : ℤ) > L.μ.period ∨ (span Sb : ℤ) > L.μ.period) ∨
        ((span Sa : ℤ) < L.μ.period ∧ (span Sb : ℤ) < L.μ.period ∧
          PrivateMixed L.μ L.δ a.val b.val)) :=
  mixed_heads_of_CF0 L.legal hc (hasPhases_of_isPhases hc hp) hδ
    (mixed_active_line_of_current hb hcur hc hp σ hσ a b hne).1
    (mixed_CF0_of_current hb hcur hc hp σ hσ a b hne)

end SkewRibbonRecognition
