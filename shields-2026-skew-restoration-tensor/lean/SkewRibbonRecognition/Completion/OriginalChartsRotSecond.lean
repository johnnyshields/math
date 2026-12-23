-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OriginalChartsRotSecond.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OriginalChartsRotSecond.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OriginalChartsRotSecond.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ReadoutDominoEq
import SkewRibbonRecognition.Completion.WholeRotation

/-!
# Rotating only the second original chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing`: the second source of
the landing is `ψ.ω.E` or its rotation (`η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate`).  Rotating the second chart
alone gives original charts of `F` and `rotate H`: every field of `OriginalCharts` is invariant
under rotating `H` and `ψ` together.

* `originalCharts_rotate_second`.
* `ordinary_twoCopy_pair_rot`: `ordinary_twoCopy_pair` for the rotated second chart.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

theorem originalCharts_rotate_second {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) :
    OriginalCharts n F (SkewGluing.rotate H) χ ψ.rotate where
  joint := h.joint
  area := h.area
  schur := by rw [cellSchur_rotate, h.schur]
  minF := h.minF
  minH := Chart.isSourceMinimal_rotate h.minH
  ribbon := h.ribbon
  noLine := h.noLine
  periods := by
    have := h.periods
    change ψ.ω.rotate.period ≤ χ.period
    rw [MarkedInner.period_rotate]; exact this

theorem ordinary_twoCopy_pair_rot {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hDdom : IsDomino χ.D)
    (hoχ : χ.ω.IsOrdinary) (hoψ : ψ.ω.rotate.IsOrdinary) :
    ∃ DH : Diagram, IsDomino DH ∧
      cellSchur (Comparison.twoCopy χ.ω) = cellSchur (ψ.ω.rotate.compose DH) := by
  obtain ⟨DH, hDH, -, hs⟩ := ordinary_twoCopy_pair (originalCharts_rotate_second h)
    (by change χ.period = ψ.ω.rotate.period; rw [MarkedInner.period_rotate]; exact hp)
    hDdom hoχ hoψ
  exact ⟨DH, hDH, hs⟩

end SkewRibbonRecognition
