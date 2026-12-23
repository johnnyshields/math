-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Hat/Inverse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/Inverse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Hat/Inverse.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.Legal

/-!
# The inverse construction of the dual data

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:hat-dual`): "the inverse case-(b) construction uses `v_a = v_b + e` and
returns the old mark as the new hat".

The full hat of the dual data is exactly the original mark, and the original displacement is the
dual displacement plus `e`, so the original data are recovered from the dual data.

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner}

theorem cell_add_dual_v (ω : MarkedInner) (a r : ℤ) :
    ω.cell a r + (dual ω).v = ω.cell (a + ω.period) (r + (ω.rowShift - 1)) := by
  have := cell_add_v (dual ω) a r
  rw [dual_period, dual_rowShift] at this
  exact this

/-- **`lem:hat-dual`, inverse.**  The full hat of the dual data is the original mark. -/
theorem hat_dual_eq (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    hatMarkWindow (dual ω) = ω.W := by
  ext x
  obtain ⟨a, r, rfl⟩ := ω.exists_cell x
  rw [h.mem_W]
  unfold hatMarkWindow windowCells
  simp only [Finset.mem_union, Finset.mem_filter, mem_translate, cell_add_e, sub_neg_eq_add,
    cell_add_dual_v, dual_E, h.mem_E, mem_dual_W h hc]
  have hq := h.width_lt_period
  have hw := h.width_pos
  by_cases ha : 0 ≤ a ∧ a ≤ ω.widthZ - 1
  · obtain ⟨b1, b2, b3, b4⟩ := offsets_a h hc ha.1 ha.2
    obtain ⟨r0, c1, c2, c3, c4⟩ := h.W_row ha.1 ha.2
    have := hat_nonempty_rows h hc hf ha.1 ha.2
    have := h.lo_le_hi (a := a) ha.1 (by omega)
    simp only [dLo, dHi] at b1 b2 b3 b4
    omega
  · constructor
    · intro hh; omega
    · intro hh; omega

/-- The dual of the dual displacement is the original displacement. -/
theorem dual_v_add_e (ω : MarkedInner) : (dual ω).v + eCell = ω.v := by
  simp [dual]

/-- **`lem:hat-dual`, inverse construction.**  The original data are recovered from the dual data
as the inner `E`, the full hat of the dual as the mark, and the displacement `v_b + e`. -/
theorem dual_inverse (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    (dual ω).E = ω.E ∧ hatMarkWindow (dual ω) = ω.W ∧ (dual ω).v + eCell = ω.v :=
  ⟨rfl, hat_dual_eq h hc hf, dual_v_add_e ω⟩

end SkewRibbonPeriod.Coincident.Hat
