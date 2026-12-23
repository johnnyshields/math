-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/RibbonOfClass.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/RibbonOfClass.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/RibbonOfClass.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonNatives
import SkewGluing.CellSchur

/-!
# The Schur class of a ribbon consists of ribbons

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents ...").

`interior_eq_empty_of_connectedClass`: a connected skew diagram with the Schur function of a
ribbon is a ribbon.  Area is the degree of the Schur function and the span is the number of rows
plus the number of columns minus one, both Schur invariants of connected diagrams; a skew
diagram has empty interior exactly when its area equals its span.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem interior_eq_empty_of_connectedClass {F H : Diagram} (hF : IsConnectedSkew F)
    (hFi : interior F = ∅) (hH : connectedClass (cellSchur F) H) : interior H = ∅ := by
  obtain ⟨hHc, hs⟩ := hH
  have h1 := (interior_eq_empty_iff_card_eq_span hF.1).mp hFi
  have h2 := SkewGluing.card_eq_of_cellSchur_eq hF hHc.1 hs
  have h3 := span_eq_of_cellSchur_eq hHc hF hs
  exact (interior_eq_empty_iff_card_eq_span hHc.1).mpr (by rw [h2, h3]; exact h1)

end SkewRibbonPeriod
