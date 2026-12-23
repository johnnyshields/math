-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/Defs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/Defs.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/Defs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Defs
import SkewRibbonPeriod.Reduction.IntegerExit
import SkewMarkedFactor.MixedReadout

/-!
# The original charts of the recognition theorem

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction" (`sec:reduction`) and the hypotheses of `thm:recognition` (`eq:original-charts`).

`OriginalCharts n F H χ ψ` is the data of `eq:original-charts`: proper source-minimal charts
`F = D ∘_ω E` and `H = C ∘_η U` of area `n`, with `s_F = s_H`, the larger period on the
first chart, `D` a ribbon, no member of the Schur class carrying a proper line-inner chart, and the
smaller-area package `JointBelow n`.  Hypotheses I to IV are the legality of the marks inside
`IsProperLegal`.  A ribbon is a connected diagram with as many cells as occupied diagonals.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewRibbonPeriod

/-- The data of `eq:original-charts` in `thm:recognition`. -/
structure OriginalCharts (n : ℕ) (F H : Diagram) (χ ψ : Chart) : Prop where
  joint : JointBelow n
  area : F.card = n
  schur : cellSchur F = cellSchur H
  minF : χ.IsSourceMinimal F
  minH : ψ.IsSourceMinimal H
  ribbon : IsRibbon χ.D
  noLine : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G
  periods : ψ.period ≤ χ.period

/-- The charts of an original pair are proper and legal. -/
theorem OriginalCharts.properF {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) : χ.IsProperLegal := h.minF.1

theorem OriginalCharts.properH {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) : ψ.IsProperLegal := h.minH.1

end SkewRibbonRecognition
