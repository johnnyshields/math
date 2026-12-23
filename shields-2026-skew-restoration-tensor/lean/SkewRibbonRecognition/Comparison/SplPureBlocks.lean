-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplPureBlocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplPureBlocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplPureBlocks.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplTerminal
import SkewRibbonRecognition.Completion.LineDeckNoCur
import SkewRibbonRecognition.Completion.LineDeckPPZero

/-!
# The `PP` and `GG` blocks of the fine first matrix at an ordinary landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  The blocks `A_GG` and `A_PP`
of the first matrix vanish at an ordinary landing (`landingGG_zero_first`,
`landingPP_zero_of_H`); the first matrix is `fineMap` of the fine one
(`firstMatrix_eq_fineMap`), and `fineMap` is injective, so the fine blocks vanish.  This supplies
the two pure `PG` hypotheses of `purePG_of_constResidue`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t r v Q β τ : ℕ}

/-- **The fine `GG` block vanishes at an ordinary landing.** -/
theorem fineA_GG_zero_ordinary
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M) :
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inr g) (.inr g') = 0 := by
  intro g g'
  have h := landingGG_zero_first Hb σ g g'
  rw [firstMatrix_eq_fineMap hw σ d] at h
  exact fineMap_injective (L := L) (h.trans (map_zero _).symm)

/-- **The fine `PP` block vanishes at an ordinary landing** when some `H_a` is nonzero. -/
theorem fineA_PP_zero_ordinary {B₀ C₀ : Fin (landingRows L).card → ℕ}
    (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hden : ∀ a, 1 ≤ a → a ≤ L.M → ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a)
    (hH : LandingHNonzero L s) :
    ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0 := by
  intro p p'
  have h := landingPP_zero_of_H Hb hr hw σ hB hC d hk hden hH p p'
  rw [firstMatrix_eq_fineMap hw σ d] at h
  exact fineMap_injective (L := L) (h.trans (map_zero _).symm)

end SkewRibbonRecognition.Comparison
