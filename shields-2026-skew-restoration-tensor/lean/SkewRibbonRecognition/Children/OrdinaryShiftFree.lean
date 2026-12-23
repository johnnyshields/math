-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryShiftFree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryShiftFree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryShiftFree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OppositeDualityReduction
import SkewRibbonRecognition.Comparison.LandingFirstRespShape
import SkewRibbonRecognition.Cofaces.KindFMap
import SkewRibbonRecognition.Cofaces.ActiveRelationBranchH

/-!
# The ordinary first response before returned substitution

Formalizes `ph:gradient` and `ph:transpose`: order zero has zero
outside derivative, so it does not contribute to the first matrix.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {L : LandingData} {s t M : ℕ}

theorem neutralResponse_eq_fineMap (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M) (o : OutIn L) :
    landingF₁N L s t σ o = fineMap L (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 1 o) := by
  have halph : chartAlphabet (landingNeutralP L) (landingBaseG L s t) =
      fun m => fineMap L (alphabet (fineH L t) m) := by
    rw [chartAlphabet_eq_alphabet]
    change alphabet ((landingNeutralP L : PowerSeries _) * landingBaseGinv (L := L) s t) = _
    rw [← map_fineH L s t d.hmix]
    exact funext (alphabet_map (fineMap L) (fineH L t))
  let B₀ := listOf (landingRows L) (landingRows L).card
  let C₀ := listOf (landingColsOrd L t) (landingRows L).card
  have hB b : B₀ b < (L.μ.period.toNat : ℤ) := d.lists.hB b
  have hC c : 0 ≤ C₀ c := d.lists.hC c
  have hs := d.lists.hs
  have hh := coeffZ_kindF_map (fineMap L) (alphabet (fineH L t)) L.μ.period.toNat s L.δ B₀ C₀
    (fun b c => by have := hB b; have := hC c; omega)
    (fun c => by have := hC c; omega) d.hD (inKind L o) (inPos L o)
    (fun h => ⟨by have := d.hin o h; omega, fun b => by have := hB b; have := d.hin o h; omega⟩) 1
  unfold landingF₁N
  rw [halph]
  change _ = fineMap L (coeffZ ((1 : ℕ) : ℤ) (kindF (inKind L o) (alphabet (fineH L t))
    L.μ.period.toNat s L.δ B₀ C₀ (inPos L o)))
  rw [← hh]
  rcases o with p | g
  · have hp := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
    simp [firstResponse, outsidePosP, kindF, inKind, inPos, coeffZ,
      Int.toNat_of_nonneg (by omega : 0 ≤ p.val), B₀, C₀]
  · have hg := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
    simp [firstResponse, outsidePosG, kindF, inKind, inPos, coeffZ,
      Int.toNat_of_nonneg (by omega : 0 ≤ g.val), B₀, C₀]

/-- The returned correction to order one has zero outside derivative. -/
theorem shiftFreeEntries_of_wholeData (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M) : ShiftFreeEntries L s t σ := by
  have h (i j : OutIn L) :
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j =
        firstMatrix (landingPC L) (landingGC L) (landingF₁N L s t σ) i j := by
    rw [firstMatrix_eq_fineMap (Nat.zero_le _) σ d]
    unfold firstMatrix
    rw [outsideDer_eq, neutralResponse_eq_fineMap σ d i, partialField_inCoord_fineMap]
    rfl
  exact ⟨fun p p' => h (.inl p) (.inl p'), fun g g' => h (.inr g) (.inr g')⟩

/-- At an actual ordinary landing, the first matrix can be read before returned substitution. -/
theorem shiftFreeEntries_of_landing {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card) :
    ShiftFreeEntries L s t σ := by
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hc hph
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  exact shiftFreeEntries_of_wholeData σ (wholeData_ordinary_landing Hb.o hc hph μ hμ hfirst
    (landingWaveCurrents_of_first Hb μ hfirst))

end SkewRibbonRecognition.Comparison
