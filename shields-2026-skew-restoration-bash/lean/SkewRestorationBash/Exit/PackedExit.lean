/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PackedStep
import SkewRestorationBash.Exit.MultipleStepData
import SkewRestorationBash.Exit.ComponentsCompute

/-!
# The packed exit on the concrete chart

The interior of `H = packedH` has exactly two components (spans `4` and `7`, starting at contents
`12` and `3`), so a child ends at grid `j` exactly for `j = 3` and `j = 5`
(`packed_childEnds`).  The sweep asks its step only where `j + 1 < span D = 6`, so only `j = 3`, for
the mark and for its half-turn, and both are inhabited (`packed_step`, `packed_step_rotate`).
`packed_exit_of_hJ_minimal` is therefore `multiple_packed_exit_of_steps` on the concrete chart with
the inductive package `hJ` and source minimality as its only remaining binders.
-/

namespace SkewRestorationBash

open SkewGluing
open CornerGluing (diagramInterior)

def packedH_A : Diagram := {(-7, 7), (-7, 8), (-6, 6), (-6, 7)}
def packedH_B : Diagram := {(-4, 4), (-4, 5), (-3, 2), (-3, 3), (-3, 4), (-2, 1), (-2, 2)}

theorem packedH_interior : SkewRibbonPeriod.interior packedH = packedH_A ∪ packedH_B := by
  rw [packedH_eq]; unfold packedH_A packedH_B SkewRibbonPeriod.interior; decide +kernel

example : minContent packedH = 0 := by rw [packedH_eq]; decide +kernel
example : minContent packedH_B = 3 := by decide +kernel
example : minContent packedH_A = 12 := by decide +kernel
example : span packedH_B = 7 := by decide +kernel
example : span packedH_A = 4 := by decide +kernel

theorem packedH_components :
    SkewGluing.edgeComponents (SkewRibbonPeriod.interior packedH) = {packedH_A, packedH_B} :=
  edgeComponents_eq_of_parts (a := (-7, 8)) (b := (-4, 4))
    (la := [(-7, 7), (-6, 7), (-6, 6)])
    (lb := [(-3, 4), (-4, 5), (-3, 3), (-3, 2), (-2, 2), (-2, 1)])
    (by unfold packedH_A; decide +kernel) (by unfold packedH_B; decide +kernel)
    packedH_interior (by decide) (by decide) (by rw [packedH_interior]; decide +kernel)
    (by rw [packedH_interior]; decide +kernel)

theorem packedH_minContent : minContent packedH = 0 := by rw [packedH_eq]; decide +kernel
theorem packedH_A_minContent : minContent packedH_A = 12 := by decide +kernel
theorem packedH_B_minContent : minContent packedH_B = 3 := by decide +kernel
theorem packedH_A_span : span packedH_A = 4 := by decide +kernel
theorem packedH_B_span : span packedH_B = 7 := by decide +kernel
theorem packedH_AB_ne : packedH_A ≠ packedH_B := by decide +kernel

theorem packed_childEnds (j : ℕ) : ChildEnds packedChart packedH j ↔ j = 3 ∨ j = 5 := by
  have hp : packedChart.ω.period.toNat = 3 := packedMark_period_toNat
  have hw : packedChart.ω.width = 1 := packedMark_width_eq
  unfold ChildEnds
  rw [packedH_components, hp, hw]
  constructor
  · rintro ⟨Y, hY, -, a, t', ha, hs, hj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl
    · rw [packedH_A_minContent, packedH_minContent] at ha
      rw [packedH_A_span] at hs
      right; omega
    · rw [packedH_B_minContent, packedH_minContent] at ha
      rw [packedH_B_span] at hs
      left; omega
  · rintro (rfl | rfl)
    · refine ⟨packedH_B, by simp, by rw [packedH_B_span]; norm_num, 1, 2, ?_, ?_, rfl⟩
      · rw [packedH_B_minContent, packedH_minContent]; norm_num
      · rw [packedH_B_span]
    · refine ⟨packedH_A, by simp, by rw [packedH_A_span]; norm_num, 4, 1, ?_, ?_, rfl⟩
      · rw [packedH_A_minContent, packedH_minContent]; norm_num
      · rw [packedH_A_span]

/-- **The packed exit on the concrete chart, with `hJ` and source minimality as the only binders.**
Every step the sweep asks for exists: the only gap with a child ending and `j + 1 < span D` is
`j = 3`, and both readings have their `GapStepData` there. -/
theorem packed_exit_of_hJ_minimal (hJ : SkewAreaInduction.JointPackage 29)
    (hχ : packedChart.IsSourceMinimal packedH) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf packedH := by
  refine multiple_packed_exit_of_steps hJ hχ (by simpa using packedH_card) packedH_connected rfl
    packedD_topology packedD_packed packedMark_not_line (by
      change 0 < packedMark.width; rw [packedMark_width_eq]; norm_num) ?_
  intro ω hωm j hj1 hj2 hce hprev
  have hj : j = 3 := by
    rcases (packed_childEnds j).mp hce with h | h
    · exact h
    · have : span packedChart.D = 6 := packedD_span
      omega
  subst hj
  rcases hωm with rfl | rfl
  · exact packed_step
  · exact packed_step_rotate

end SkewRestorationBash
