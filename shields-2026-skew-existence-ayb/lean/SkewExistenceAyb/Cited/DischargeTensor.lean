/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.Statements
import SkewRestorationTensor.RestorationProved

/-!
# The statements cited from `skew-restoration-tensor`

`MinimalChartDivisorFreeStatement` is `free_of_sourceMinimal`.  `FiberCountStatement` is
`fiber_ncard_proved`.
-/

namespace SkewExistenceAyb.Cited

open SkewGluing SkewExistenceAyb.Classification

/-- A source-minimal chart has a divisor-free inner. -/
theorem minimalChartDivisorFree : MinimalChartDivisorFreeStatement := by
  intro χ F p hmin hp g hd hg hgp
  exact SkewRestorationTensor.free_of_sourceMinimal (F := F) hmin hp g hd hg hgp

/-- The cardinality of the prescribed fiber. -/
theorem fiberCount : FiberCountStatement := by
  intro χ p hχ hp free
  exact SkewRestorationTensor.fiber_ncard_proved hχ hp free

end SkewExistenceAyb.Cited

#print axioms SkewExistenceAyb.Cited.minimalChartDivisorFree
#print axioms SkewExistenceAyb.Cited.fiberCount
