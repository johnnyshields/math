-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplFineSkew.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplFineSkew.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplFineSkew.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedSkewProof

/-!
# The fine first-response entries are antisymmetric on the `G` block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`A^T = -A`): the landing
first matrix is the image under `fineMap` of the fine entries `∂_j F₁(i)`
(`firstMatrix_mixed_fine`), `MixedSkewGG` gives its antisymmetry on the `G` block, and `fineMap` is
a field homomorphism, hence injective, so the fine entries are antisymmetric
(`fine_skew_of_landing_skew`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem fine_skew_of_landing_skew (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (g g' : OutsideG L.μ.E L.μ.width) :
    partialField (inFine L (Sum.inr g')) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g)) =
      -partialField (inFine L (Sum.inr g)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g')) := by
  have hskew := mixedSkewGG_of_current hb hcur hc hph0
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have hph : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph0⟩
  have hsk := hskew σ (by simpa using hσ) g g'
  simp only [Int.toNat_natCast] at hsk
  rw [firstMatrix_mixed_fine hc hph σ hσ, firstMatrix_mixed_fine hc hph σ hσ] at hsk
  have := (fineMap L).injective (hsk.trans (map_neg (fineMap L) _).symm)
  exact this

end SkewRibbonRecognition
