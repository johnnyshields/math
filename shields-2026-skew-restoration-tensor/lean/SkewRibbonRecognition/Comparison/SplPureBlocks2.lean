-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplPureBlocks2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplPureBlocks2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplPureBlocks2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplPureBlocks

/-!
# The `PP` and `GG` blocks of the fine first matrix, without a row index

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  The ordinary first response
does not depend on the row index `σ : Fin (landingRows L).card` that `landingPP_zero_of_H` and
`landingGG_zero_first` carry, and `landingRows L` is empty at some ordinary marks.  Here both
blocks vanish directly from `unfurled_blocks_empty` and `partialField_wholeResp_one`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t r v Q β τ : ℕ}

/-- **The fine `PP` and `GG` blocks vanish at an ordinary landing**, with no row index. -/
theorem fineA_PPGG_zero_ordinary
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hH : LandingHNonzero L s) :
    (∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0) ∧
    (∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inr g) (.inr g') = 0) := by
  classical
  have nl := natListFacts Hb.hc Hb.hph
  have hr : r = L.μ.period.toNat := by have := Hb.hr; omega
  have hBf : (fun b => (natRows L b : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hCf : (fun c => (natCols L t c : ℤ)) = listOf (landingColsOrd L t) (landingRows L).card :=
    funext nl.hC
  have hden : ∀ a, 1 ≤ a → a ≤ L.M → ∀ g, DenWaveCurrent L s t r v (natRows L) (natCols L t)
      Q g a := fun a _ ha g => denWaveCurrent_of_empty L Hb g a ha
  constructor
  · obtain ⟨a, ha1, haM, hHa⟩ := hH
    obtain ⟨-, -, hPP⟩ := unfurled_blocks_empty (L := L) Hb hr a ha1 haM (hden _ ha1 haM)
      (by rw [hBf, hCf]; exact d) (by rw [hBf, hCf]; exact hk)
    rw [hBf, hCf] at hPP
    intro p p'
    have h0 := (mul_eq_zero.mp (hPP p p')).resolve_left hHa
    rw [partialField_wholeResp_one d] at h0
    exact fineMap_injective (L := L) (h0.trans (map_zero _).symm)
  · obtain ⟨a, ha2, haM, hJ⟩ := LineTail.exists_allJ_ne_zero L s
    have ha1 : 1 ≤ a.toNat := by omega
    have haM' : a.toNat ≤ L.M := by omega
    have haz : ((a.toNat : ℕ) : ℤ) = a := by omega
    obtain ⟨hGG, -, -⟩ := unfurled_blocks_empty (L := L) Hb hr a.toNat ha1 haM'
      (hden _ ha1 haM') (by rw [hBf, hCf]; exact d) (by rw [hBf, hCf]; exact hk)
    rw [hBf, hCf] at hGG
    intro g g'
    have := hGG g g'
    rw [haz] at this
    have h0 := (mul_eq_zero.mp this).resolve_left hJ
    rw [partialField_wholeResp_one d] at h0
    exact fineMap_injective (L := L) (h0.trans (map_zero _).symm)

end SkewRibbonRecognition.Comparison
