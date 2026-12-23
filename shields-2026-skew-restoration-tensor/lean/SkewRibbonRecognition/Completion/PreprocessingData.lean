-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PreprocessingData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PreprocessingData.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PreprocessingData.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.Preprocessing
import SkewRibbonRecognition.Completion.AssemblyProved

/-!
# `rt:preprocessing` with the domino data of its proof

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("with the same actual
full upper mark and the same actual domino selector on `E, U`"): in the landing branch the original
outer is a domino and the opposite domino does not have smaller area.  Both facts are used inside
the proof of `preprocessing`; they are repeated here from the same two probes, outside the
`MainFiber` branch, so that they appear in the conclusion.

* `preprocessing_with_data`: `preprocessing_transfer` together with `χ.D.card = 2` and
  `¬ (χ.ω.compose (oppositeDomino χ.D)).card < F.card`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

theorem preprocessing_with_data {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) :
    MainFiber H χ ∨ ∃ (L : Comparison.LandingData) (t t' : ℤ × ℤ) (η₂ : MarkedInner),
      (η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) ∧ χ.ω.E = translate t L.E ∧ η₂.E = translate t' L.U ∧
      L.w = χ.ω.width ∧ ¬ LineInner L.μ ∧
      (χ.ω.translate (-(sw L.E) - t)).E = SkewGluing.normalize L.E ∧
      (MarkedInner.mk (SkewGluing.normalize L.U) (χ.ω.translate (-(sw L.E) - t)).W χ.ω.v
        χ.ω.case).IsLegal ∧
      χ.D.card = 2 ∧ ¬ (χ.ω.compose (oppositeDomino χ.D)).card < F.card := by
  classical
  by_cases hmf : MainFiber H χ
  · exact Or.inl hmf
  right
  rcases preprocessing_transfer h hp hW hB hL with hf | ⟨L, t, t', η₂, hη, hE, hU, hw, hl, h1, h2⟩
  · exact absurd hf hmf
  have hχ := h.properF
  have hD2 : χ.D.card = 2 := by
    by_contra hne
    exact hmf (dominoProbeLarge n F H χ ψ h hp (by have := hχ.2.1; omega))
  have harea : ¬ (χ.ω.compose (oppositeDomino χ.D)).card < F.card :=
    fun hlt => hmf (dominoProbeSmall n F H χ ψ h hp hD2 hlt)
  exact ⟨L, t, t', η₂, hη, hE, hU, hw, hl, h1, h2, hD2, harea⟩

end SkewRibbonRecognition
