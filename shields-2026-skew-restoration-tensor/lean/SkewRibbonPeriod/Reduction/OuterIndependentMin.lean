-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/OuterIndependentMin.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/OuterIndependentMin.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/OuterIndependentMin.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.IntegerExit
import SkewRibbonPeriod.OuterIndependent

/-!
# `lem:oim`, source-minimality clause, as consumed by the reduction

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:oim`).

`outerIndependentMinimality` discharges `OuterIndependentMinimality`: a source-minimal chart of a
translate of its parent is source-minimal at the parent itself, and
`Chart.IsSourceMinimal.outer_independent` changes the outer.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`lem:oim`, source-minimality clause.** -/
theorem outerIndependentMinimality : OuterIndependentMinimality := by
  intro χ F hχ hr hc A hA hA2
  obtain ⟨t, ht⟩ := hχ.2.1
  have hpar : χ.IsSourceMinimal χ.parent := by
    rw [ht] at hχ
    exact (Chart.isSourceMinimal_translate_iff χ χ.parent t).mp hχ
  have hnl : ¬ LineInner χ.ω := by
    rintro (h | h)
    · exact hr h
    · exact hc h
  exact hpar.outer_independent hnl hA hA2

end SkewRibbonPeriod
