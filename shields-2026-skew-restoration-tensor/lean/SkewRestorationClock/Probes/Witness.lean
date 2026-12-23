/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Witness.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.Assembly

/-!
# A charted pair with a line inner

Non-vacuity of `LemProbesLine` and of the charted-pair setting of `lem:probes`: a proper legal
chart whose inner is a row, paired with itself, is a charted pair with a line inner, and its inner
comparison is settled.
-/

namespace SkewRestorationClock

open SkewGluing

/-- The chart with outer the row domino and inner the row mark of pitch `2`, width `0`. -/
def rowWitness : Chart :=
  ⟨rowCells 0 2, rowMark ⟨2, 0, le_rfl, by norm_num⟩⟩

theorem rowWitness_chartedPair : ChartedPair 2 rowWitness rowWitness := by
  have hl := rowMark_isLegal (⟨2, 0, le_rfl, by norm_num⟩ : RowShift)
  have hp : IsProperLegalOfPitch rowWitness 2 := by
    refine ⟨⟨isConnectedSkew_rowCells (by norm_num), ?_, ?_, hl⟩, ?_⟩
    · exact (SkewMarkedFactor.card_rowCells 2).ge
    · exact (SkewMarkedFactor.card_rowCells 2).ge
    · rfl
  exact ⟨hp, hp, rfl⟩

theorem rowWitness_lineInner : LineInner rowWitness.ω := by
  refine Or.inl ⟨0, fun x hx => ?_⟩
  obtain ⟨a, b⟩ := x
  exact (mem_rowCells.mp hx).1

/-- The settled conclusion of `LemProbesLine` on the witness. -/
theorem rowWitness_settled : InnerSettled rowWitness rowWitness :=
  lemProbesLine 2 _ _ rowWitness_chartedPair rowWitness_lineInner

end SkewRestorationClock
