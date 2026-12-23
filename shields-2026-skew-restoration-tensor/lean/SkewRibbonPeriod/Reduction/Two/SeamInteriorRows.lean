-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/SeamInteriorRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/SeamInteriorRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/SeamInteriorRows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.Main
import SkewRibbonPeriod.Reduction.Two.SeamWindowMem

/-!
# Rows of the interior of the union of two copies of a legal mark

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, `lem:hat-dual`).

On a marked diagonal of a legal case-(a) mark, the cells `x` with `x` and `x + e` both in
`E ∪ (E + v)` are the rows of the full hat, and those with `x` and `x + e` both in
`E ∪ (E + v - e)` are the rows of the mark `W`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Coincident.Hat

variable {ω : MarkedInner}

/-- Horizontal step: the interior of `E ∪ (E + v)` on a marked diagonal is the full hat. -/
theorem rows_union_hat (h : ω.IsLegalNonempty) (hc : ω.case = .a) {a r : ℤ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ ω.widthZ - 1) :
    ((ω.cell a r ∈ ω.E ∨ ω.cell a r + ω.v ∈ ω.E) ∧
        (ω.cell a (r + 1) ∈ ω.E ∨ ω.cell a (r + 1) + ω.v ∈ ω.E)) ↔
      ω.cell a r ∈ hatMarkWindow ω := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨b1, b2, b3, b4⟩ := offsets_a h hc ha0 ha1
  simp only [dLo, dHi] at b1 b2 b3 b4
  have l1 := h.lo_le_hi (a := a) ha0 (by omega)
  have l2 := h.lo_le_hi (a := a + ω.period) (by omega) (by omega)
  rw [mem_hatMarkWindow h hc, cell_add_v, cell_add_v, h.mem_E, h.mem_E, h.mem_E, h.mem_E]
  omega

/-- Vertical step: the interior of `E ∪ (E + v - e)` on a marked diagonal is the mark. -/
theorem rows_union_W (h : ω.IsLegalNonempty) (hc : ω.case = .a) {a r : ℤ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ ω.widthZ - 1) :
    ((ω.cell a r ∈ ω.E ∨ ω.cell a r + (ω.v - eCell) ∈ ω.E) ∧
        (ω.cell a (r + 1) ∈ ω.E ∨ ω.cell a (r + 1) + (ω.v - eCell) ∈ ω.E)) ↔
      ω.cell a r ∈ ω.W := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨b1, b2, b3, b4⟩ := offsets_a h hc ha0 ha1
  simp only [dLo, dHi] at b1 b2 b3 b4
  have l1 := h.lo_le_hi (a := a) ha0 (by omega)
  have l2 := h.lo_le_hi (a := a + ω.period) (by omega) (by omega)
  have e : ∀ r', ω.cell a r' + (ω.v - eCell) = ω.cell (a + ω.period) (r' + ω.rowShift - 1) := by
    intro r'; rw [← add_sub_assoc, cell_add_v, cell_sub_e]
  rw [h.mem_W, e, e, h.mem_E, h.mem_E, h.mem_E, h.mem_E]
  omega

end SkewRibbonPeriod
