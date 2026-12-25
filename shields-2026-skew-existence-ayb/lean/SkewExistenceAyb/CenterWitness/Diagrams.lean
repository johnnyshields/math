/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.CenterCuts

/-!
# The diagrams of an instance of the data of `lem:center-reading`

The inner `chi` of pitch `6` and width `1`, its composite `om` of pitch `12` with the two-cell
row, and the composite outer `outerT` with `om ∘ A = chi ∘ outerT`.
-/

namespace SkewExistenceAyb.CenterWitness

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.CellsSec

set_option maxRecDepth 20000

/-- A marked inner of pitch `6` and width `1`. -/
def chi : MarkedInner where
  E := {(0, 1), (1, 1), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1), (5, 0)}
  W := {(5, 0)}
  v := (-5, 1)
  case := .b

/-- The empty mark of the two-cell row. -/
def beta : MarkedInner where
  E := {(0, 0), (0, 1)}
  W := ∅
  v := (0, 2)
  case := .a

/-- The composite of the two-cell row with `chi`, of pitch `12` and width `1`. -/
def om : MarkedInner where
  E := {(-5, 2), (-4, 2), (-3, 2), (-2, 1), (-2, 2), (-1, 1), (-1, 2), (0, 1), (1, 1), (2, 1),
    (3, 0), (3, 1), (4, 0), (4, 1), (5, 0)}
  W := {(5, 0)}
  v := (-10, 2)
  case := .b

/-- The one-cell outer. -/
def cell : Diagram := {(0, 0)}

/-- The outer `beta ∘ (+ + a − a −)` of `chi`. -/
def outerT : Diagram := beta.compose auxOuter

theorem chi_legal : chi.IsLegal := by decide +kernel
theorem chi_period : chi.period = ((6 : ℕ) : ℤ) := by decide +kernel
theorem chi_width : chi.width = 1 := by decide +kernel
theorem chi_card : 2 ≤ chi.E.card := by decide +kernel
theorem beta_legal : beta.IsLegal := by decide +kernel
/-- No larger mark of `om` lies on the content of its lower copy, so none is maximal over it. -/
theorem om_maximal : om.IsMaximal := by
  intro W' hW' hlt _ hc
  exfalso
  refine hlt.2 fun x hx => ?_
  have only : ∀ x ∈ om.E, content x ∈ contents om.W → x ∈ om.W := by decide +kernel
  exact only x (Finset.mem_powerset.1 hW' hx) (hc ▸ Finset.mem_image_of_mem content hx)

theorem om_legal : om.IsLegal := by
  have wf : om.IsWellFormed := by decide +kernel
  have narrow : om.IsNarrow := by decide +kernel
  exact ⟨wf, om_maximal, narrow, by decide +kernel,
    (MarkedInner.noHatAdjacency_iff_window wf narrow).2 (by decide +kernel)⟩

theorem om_period : om.period = ((12 : ℕ) : ℤ) := by decide +kernel
theorem om_width : om.width = 1 := by decide +kernel
theorem om_card : 2 ≤ om.E.card := by decide +kernel

theorem outerT_connected : IsConnectedSkew outerT :=
  beta_legal.isConnectedSkew_compose auxOuter_connected

theorem span_outerT : span outerT = 10 := by decide +kernel

theorem cell_connected : IsConnectedSkew cell := isConnectedSkew_singleton (0, 0)

theorem om_compose_aux : om.compose auxOuter = chi.compose outerT := by decide +kernel
theorem om_rotate_compose_aux : om.rotate.compose auxOuter
    = SkewGluing.translate (5, -1) (chi.rotate.compose outerT) := by decide +kernel
theorem om_compose_cell : om.compose cell = om.E := by decide +kernel
theorem om_rotate_compose_cell : om.rotate.compose cell = om.rotate.E := by decide +kernel

end SkewExistenceAyb.CenterWitness
