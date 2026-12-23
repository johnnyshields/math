-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineRowSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineRowSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineRowSplit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineFinerFlags

/-!
# The row companion, split into its geometric and its scalar half

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, `g = 1`).

`LineRowCompanion` is the conjunction of two assertions of different character:

* `LineRowMarks`, the geometry of the first paragraph of the proof: both actual upper marks are
  literal rows `Row_w` of case (a).  Its flag-level input, that no row flag of the source lies in
  the open low window and no column flag in the open high window, is `lineFlags_window`;
* `LineRowSchur`, the scalar passage of `rt:line-companion`: given the two row marks, equality of
  the original whole parents gives equality of the row companions.

`lineRowCompanion_of_split` reassembles `LineRowCompanion` from the two halves.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The geometric half: at gcd one with a row finer, both upper marks are row marks of case (a). -/
def LineRowMarks : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → Int.gcd μ.period χ.period = 1 →
    IsRowDiagram μ.E →
    IsRowMark χ.ω ∧ χ.ω.case = .a ∧ IsRowMark η₂ ∧ η₂.case = .a

/-- The scalar half: given the two row marks of case (a), the row companions have equal Schur
functions. -/
def LineRowSchur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (η₂ μ : MarkedInner) (V V' : Diagram),
    LineFinerSetting n F H χ ψ η₂ μ V V' → Int.gcd μ.period χ.period = 1 →
    IsRowDiagram μ.E →
    IsRowMark χ.ω → χ.ω.case = .a → IsRowMark η₂ → η₂.case = .a →
      cellSchur (twoCopy χ.ω) = cellSchur (twoCopy η₂)

theorem lineRowCompanion_of_split (hM : LineRowMarks) (hS : LineRowSchur) : LineRowCompanion := by
  intro n F H χ ψ η₂ μ V V' hset hg hrow
  obtain ⟨h1, h2, h3, h4⟩ := hM n F H χ ψ η₂ μ V V' hset hg hrow
  exact ⟨h1, h2, h3, h4, hS n F H χ ψ η₂ μ V V' hset hg hrow h1 h2 h3 h4⟩

theorem lineRowCompanion_iff_split : LineRowCompanion ↔ LineRowMarks ∧ LineRowSchur := by
  refine ⟨fun h => ⟨fun n F H χ ψ η₂ μ V V' hs hg hr => ?_,
    fun n F H χ ψ η₂ μ V V' hs hg hr _ _ _ _ => ?_⟩, fun ⟨hM, hS⟩ =>
    lineRowCompanion_of_split hM hS⟩
  · obtain ⟨a, b, c, d, -⟩ := h n F H χ ψ η₂ μ V V' hs hg hr
    exact ⟨a, b, c, d⟩
  · exact (h n F H χ ψ η₂ μ V V' hs hg hr).2.2.2.2

end SkewRibbonRecognition
