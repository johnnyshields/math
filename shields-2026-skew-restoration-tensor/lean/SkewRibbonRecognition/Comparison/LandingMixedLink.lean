-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixedLink.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixedLink.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixedLink.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ResponseCoface
import SkewRibbonRecognition.Comparison.ActualFlags

/-!
# The mixed shape of the first response from the finite block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`) and
`ph:first-response` (mixed part): at a mixed landing the numerator responses of the finite block
vanish, `F_{n,P} = 0`, and the `G` responses satisfy `F_{1,G} = A_{GG} x_G + b_1` with `b_1`
independent of every outside coordinate.

* `ellResp_eq_landingF₁_inl`: for an available numerator row `p`, the one-period response
  `ellResp` of the wave-free alphabet at `p - δ` is the numerator entry of `landingF₁`; the
  wrapped branch of `ellResp` never occurs at an available input (`wrap_excluded`).
* `MixedFiniteBlock`: the first-order content of `ph:mixed-finite` on the actual chart.
* `mixedShape_of_block`: `MixedShape` from `MixedFiniteBlock`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {L : LandingData}

/-- Every entry of the native row listing is a native row. -/
theorem listOf_landingRows_mem (b : Fin (landingRows L).card) :
    listOf (landingRows L) (landingRows L).card b ∈ landingRows L := by
  unfold listOf
  rw [dite_eq_left rfl]
  exact Finset.orderEmbOfFin_mem _ _ b

/-- **The one-period response at an available numerator row is the numerator entry of the first
response.**  At a landing whose source satisfies the mate implications, the wrapped branch of
`ellResp` never occurs at `p - δ`, so `ellResp` and `mixedFP` read the same coefficient. -/
theorem ellResp_eq_landingF₁_inl (hM : Mates L.E L.w L.Q) (hmix : L.μ.case.IsMixed) {s t : ℕ}
    (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width) :
    ellResp (landingBaseAlphabet L s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ (p.val - L.δ)
      = landingF₁ L s t σ (.inl p) := by
  classical
  have hr : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
    Int.toNat_of_nonneg (by have := (period_span L.legal).1; omega)
  unfold landingF₁
  rw [ite_eq_left hmix]
  simp only [firstResponse, Sum.elim_inl, outsidePosP]
  unfold ellResp mixedFP
  by_cases hx : ∃ i, listOf (landingRows L) (landingRows L).card i = p.val - L.δ
  · rw [dite_eq_left hx, dite_eq_left hx]
  · rw [dite_eq_right hx, dite_eq_right hx]
    have hnb : ¬ ∃ b, listOf (landingRows L) (landingRows L).card b
        = p.val - L.δ - ((L.μ.period.toNat : ℕ) : ℤ) := by
      rintro ⟨b, hb⟩
      apply landingRows_wrap L hM p.2 (listOf_landingRows_mem b)
      rw [hb, hr]; ring
    rw [dite_eq_right hnb, map_zero]

/-- **`ph:mixed-finite`, first order, on the actual chart.**  At the contact column `σ`: the
numerator entries of the first response vanish at every available row, and the `G` entries
satisfy `F_{1,G} - A_{GG} x_G` independent of every outside coordinate. -/
def MixedFiniteBlock (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  (∀ p : OutsideP L.μ.E L.μ.width, landingF₁ L s t σ (.inl p) = 0) ∧
    ∀ (g : OutsideG L.μ.E L.μ.width) k, outsideDer (landingPC L) (landingGC L) k
      (landingF₁ L s t σ (.inr g) - ∑ g' : OutsideG L.μ.E L.μ.width,
        firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') *
          outsideCoord (landingPC L) (landingGC L) (.inr g')) = 0

/-- **`MixedShape` from the first-order mixed finite block.** -/
theorem mixedShape_of_block (hM : Mates L.E L.w L.Q) (hmix : L.μ.case.IsMixed) {s t : ℕ}
    {σ : Fin (landingRows L).card} (hb : MixedFiniteBlock L s t σ) :
    SkewRibbonRecognition.MixedShape L s t σ := by
  refine ⟨fun i h1 h2 h3 h4 => ?_, hb.2⟩
  have hp : i ∈ availableRows L.μ.E L.μ.width := by
    unfold availableRows
    rw [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨h1, h2⟩, h3⟩
  have := ellResp_eq_landingF₁_inl (s := s) (t := t) hM hmix σ ⟨i, hp⟩
  rw [hb.1 ⟨i, hp⟩] at this
  exact this

end SkewRibbonRecognition.Comparison
