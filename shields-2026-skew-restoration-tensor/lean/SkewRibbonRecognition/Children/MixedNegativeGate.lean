-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedNegativeGate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedNegativeGate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedNegativeGate.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedResidualsOff
import SkewRibbonRecognition.Comparison.SplRowRecord

/-!
# Mixed active pairs at negative shift

For `ph:mixed-native`, a denominator target past the first period reads a shifted
zeroth response in the fine coordinate field. Its outside derivative vanishes
there, before applying the landing map. At negative shift, the genuine aliases
also exclude high inputs, so the pair is private.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison PowerSeries
attribute [local instance] Classical.propDecidable

namespace Comparison

private theorem mixedTheta_add_period {K : Type*} [CommRing K] {k : ℕ} (h : ℤ → K)
    (hneg : ∀ m < 0, h m = 0) (r : ℕ) (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (β : ℤ)
    (hB : ∀ b, B₀ b < r) (hβ : 0 ≤ β) :
    mixedTheta h r B₀ C₀ σ ((r : ℤ) + β) = X * mixedTheta h r B₀ C₀ σ β := by
  simp only [mixedTheta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show B₀ b - ((r : ℤ) + β) = (B₀ b - β) - r by ring,
    respSeries_sub_period h r (B₀ b - β) (hneg _ (by have := hB b; omega))]
  ring

variable {L : LandingData} {s t : ℕ}

noncomputable local instance (priority := 2000) oreAlgMixedNegativeGate {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

theorem mixed_wrapped_first_entry_zero (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a : OutsideG L.μ.E L.μ.width) (j : OutIn L) (ha : L.μ.period ≤ a.val - L.δ) :
    partialField (inFine L j) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr a)) = 0 := by
  obtain ⟨hr1, _⟩ := period_span L.legal
  obtain ⟨_, _, hl, hD, hlo, hσB⟩ := mixed_private_hyps hc hph σ hσ
  let r := L.μ.period.toNat
  let B₀ := listOf (landingRows L) (landingRows L).card
  let C₀ := listOf (landingColsMix L s t) (landingRows L).card
  let β := a.val - L.δ - r
  let H := fineH L t
  let d := partialField (inFine L j)
  have ha0 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have hBl (x : Fin (landingRows L).card) : B₀ x < (r : ℤ) := hl.hB x
  have hCl (x : Fin (landingRows L).card) : 0 ≤ C₀ x := hl.hC x
  have hr : (r : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hβ : 0 ≤ β := by dsimp [β]; omega
  have haPos : ((inPos L (Sum.inr a) : ℕ) : ℤ) - L.δ = (r : ℤ) + β := by
    simp only [inPos, Sum.elim_inr]; dsimp [β]; omega
  have hmark := der_coeffZ_zero_mixedKindF d r (fun _ hm => alphabet_neg H hm)
    (Int.natCast_nonneg L.μ.width) (partialField_alphabet_outside j) hlo hCl hD σ hσB
    false L.δ (β + L.δ) (fun _ => by omega)
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeffZ_natCast] at hmark
  simp only [mixedKindF, Bool.false_eq_true, ite_false, mixedFG, add_sub_cancel_right, map_neg,
    neg_eq_zero] at hmark
  change d (coeffZ 1 (mixedKindF false (alphabet H) r B₀ C₀ σ L.δ (inPos L (.inr a)))) = 0
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, coeffZ_natCast]
  simp only [mixedKindF, Bool.false_eq_true, ite_false, mixedFG, map_neg]
  rw [haPos, mixedTheta_add_period (alphabet H) (fun m hm => alphabet_neg H hm) r B₀ C₀ σ β hBl hβ]
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, hmark, neg_zero]

end Comparison

/-- The private gate off the prescribed fiber, without the weight line or a coface equation. -/
theorem privateAtActiveNegOff : PrivateAtActiveNegOff := by
  intro n F H χ ψ L s t j k hb hmf hc hw hδ hph0 hAct
  have hcur := currentEq_of_branch hb hmf
  obtain ⟨σ, hσ, a, b, ha, hb', hne0⟩ := hAct
  have hs : 0 ≤ s := by have := hph0.1; omega
  have ht := hph0.2.2.1
  lift s to ℕ using hs
  lift t to ℕ using ht
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have hph : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph0⟩
  simp only [Int.toNat_natCast] at hσ hne0
  have hfine : partialField (inFine L (Sum.inr b)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr a)) ≠ 0 := by
    intro h0
    apply hne0
    rw [firstMatrix_mixed_fine hc hph σ hσ (Sum.inr a) (Sum.inr b), h0, map_zero]
  have hsk := fine_skew_of_landing_skew hb hcur hc hph0 σ hσ b a
  have hrev : partialField (inFine L (Sum.inr a)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr b)) ≠ 0 := by
    rw [hsk]; exact neg_ne_zero.mpr hfine
  have haj : a.val - L.δ < L.μ.period := lt_of_not_ge fun h =>
    hfine (mixed_wrapped_first_entry_zero hc hph σ hσ a (.inr b) h)
  have hbk : b.val - L.δ < L.μ.period := lt_of_not_ge fun h =>
    hrev (mixed_wrapped_first_entry_zero hc hph σ hσ b (.inr a) h)
  have hva := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have hvb := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
  subst ha hb'
  exact ⟨hva, hvb, by omega, by omega, by omega, by omega, haj, hbk⟩

end SkewRibbonRecognition
