-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/BoundaryWidth.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/BoundaryWidth.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/BoundaryWidth.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.Preprocessing
import SkewRibbonRecognition.Completion.Branches

/-!
# The upper width equal to the finer period

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The upper width equal to the finer period"
(`app:boundary`, `rt:boundary`).

`no_mixed_of_width_period` is the first assertion of `rt:boundary`: a composite through a legal
mixed finer carries no legal mark of width `r` (`shields-2026-skew-gluing.tex#cor:gluing-mark-transfer`,
`u = q`).
`RtBoundaryOrdinary` is the second assertion, the positive ordinary finer, and
`rtBoundary_of_ordinary` assembles `RtBoundary` from it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **`rt:boundary`, mixed finer.**  A mixed finer cannot carry an upper mark of width `r`. -/
theorem no_mixed_of_width_period {μ ω : MarkedInner} {V : Diagram}
    (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hω : ω.IsLegal) (hE : ω.E = μ.compose V)
    (hw : ω.width = μ.period) : ¬ μ.case.IsMixed := by
  intro hmix
  have hl : μ.IsLegalNonempty := ⟨hχ.2.2.2, nonempty_of_mixed hχ.2.2.2 hmix⟩
  refine hl.no_mark_of_width_period hmix hχ.1 0 (W := ω.W) (vη := ω.v) (cs := ω.case) hw ?_
  rw [translate_zero, ← hE]
  exact hω

/-- **`rt:boundary`, positive ordinary finer.**  Under the notation of `rt:wide`, with `w = r` and
`r ∤ Q`, a positive ordinary finer is either a literal line or has a proper chart on `E` with
strictly better score. -/
def RtBoundaryOrdinary : Prop :=
  ∀ (μ ω : MarkedInner) (V : Diagram), (⟨V, μ⟩ : Chart).IsProperLegal → ω.IsLegal →
    ω.E = μ.compose V → ω.width = μ.period → ¬ μ.period ∣ ω.period → ¬ μ.case.IsMixed →
    μ.W ≠ ∅ → LineInner μ ∨ ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
      ψ.score < (⟨V, μ⟩ : Chart).score

/-- **`rt:boundary`**, from its positive ordinary case. -/
theorem rtBoundary_of_ordinary (h : RtBoundaryOrdinary) : RtBoundary := by
  intro μ ω V hχ hω hE hw hnd
  have hmix := no_mixed_of_width_period hχ hω hE hw
  exact ⟨hmix, h μ ω V hχ hω hE hw hnd hmix⟩

end SkewRibbonRecognition
