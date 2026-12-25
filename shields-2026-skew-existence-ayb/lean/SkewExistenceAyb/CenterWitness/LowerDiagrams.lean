/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CenterWitness.Diagrams

/-!
# The diagrams of the instance of the lower comparison of `lem:center-reading`

The empty mark `chi` of pitch `4`, its composite `om` of pitch `8` with the two-cell row, and the
composite outer `outerT` with `om ∘ A = chi ∘ outerT`.
-/

namespace SkewExistenceAyb.CenterWitness.Lower

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.CellsSec

set_option maxRecDepth 20000

/-- A marked inner of pitch `4` with the empty mark. -/
def chi : MarkedInner where
  E := {(0, 1), (1, 1), (2, 0), (2, 1)}
  W := ∅
  v := (-2, 2)
  case := .a

/-- The composite of the two-cell row with `chi`, of pitch `8`. -/
def om : MarkedInner where
  E := {(-2, 3), (-1, 3), (0, 1), (0, 2), (0, 3), (1, 1), (2, 0), (2, 1)}
  W := ∅
  v := (-4, 4)
  case := .a

theorem chi_legal : chi.IsLegal := by
  have wf : chi.IsWellFormed := by decide +kernel
  exact ⟨wf, MarkedInner.isMaximal_of_empty rfl, by decide +kernel, by decide +kernel,
    MarkedInner.noHatAdjacency_of_empty rfl⟩

theorem om_legal : om.IsLegal := by
  have wf : om.IsWellFormed := by decide +kernel
  exact ⟨wf, MarkedInner.isMaximal_of_empty rfl, by decide +kernel, by decide +kernel,
    MarkedInner.noHatAdjacency_of_empty rfl⟩

theorem chi_period : chi.period = ((4 : ℕ) : ℤ) := by decide +kernel
theorem chi_width : chi.width = 0 := by decide +kernel
theorem chi_card : 2 ≤ chi.E.card := by decide +kernel
theorem om_period : om.period = ((8 : ℕ) : ℤ) := by decide +kernel
theorem om_width : om.width = 0 := by decide +kernel
theorem om_card : 2 ≤ om.E.card := by decide +kernel

theorem om_compose_aux : om.compose auxOuter = chi.compose outerT := by decide +kernel
theorem om_rotate_compose_aux : om.rotate.compose auxOuter
    = SkewGluing.translate (2, -2) (chi.rotate.compose outerT) := by decide +kernel
theorem om_compose_cell : om.compose cell = om.E := by decide +kernel
theorem om_rotate_compose_cell : om.rotate.compose cell = om.rotate.E := by decide +kernel

end SkewExistenceAyb.CenterWitness.Lower
