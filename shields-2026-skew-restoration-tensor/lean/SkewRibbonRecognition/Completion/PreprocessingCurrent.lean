-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PreprocessingCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PreprocessingCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PreprocessingCurrent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CurrentEqBranch
import SkewRibbonRecognition.Completion.LandingAssembly

/-!
# `rt:preprocessing` with the raised current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` and `ph:activation`
(`ph:current`).

At equal periods, either the prescribed fiber holds or there is a landing `L` in a branch context
(`BranchCtx n F H χ ψ L`) whose raised currents agree, `CurrentEq L`.  The branch context is
assembled from the output of `preprocessing_with_data`, ribbon inheritance, and the area bound
`|L.E| = |χ.ω.E| < |F| = n`; `CurrentEq L` is `currentEq_of_branch`.

* `preprocessing_current`: the statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonPeriod SkewRibbonRecognition.Comparison

theorem preprocessing_current {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) :
    MainFiber H χ ∨ ∃ L : LandingData, BranchCtx n F H χ ψ L ∧ CurrentEq L := by
  classical
  by_cases hmf : MainFiber H χ
  · exact Or.inl hmf
  right
  rcases preprocessing_with_data h hp rtWide rtBoundary rtLineFiner_proved with hf | 
    ⟨L, t, t', η₂, hη, hE, hU, hw, hl, -, -, -, -⟩
  · exact absurd hf hmf
  have hχ := h.properF
  have hcard : L.E.card < n := by
    have := (strict_area hχ).1
    obtain ⟨s, hs⟩ := h.minF.2.1
    have e : χ.ω.E.card < n := by rw [← h.area, hs, SkewGluing.card_translate]; exact this
    rw [hE, SkewGluing.card_translate] at e
    exact e
  have hLands : LandsOn χ ψ L := by
    have hU' : L.U = translate (-t') η₂.E := by
      rw [hU, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    have hE' : L.E = translate (-t) χ.ω.E := by
      rw [hE, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    rcases hη with rfl | rfl
    · exact ⟨false, ⟨-t, hE'⟩, ⟨-t', hU'⟩, hw.symm⟩
    · exact ⟨true, ⟨-t, hE'⟩, ⟨-t', hU'⟩, hw.symm⟩
  have hb : BranchCtx n F H χ ψ L :=
    ⟨h, hp, ribbonInheritance n F H χ ψ h hp, hl, hLands, hcard⟩
  exact ⟨L, hb, currentEq_of_branch hb hmf⟩

end SkewRibbonRecognition
