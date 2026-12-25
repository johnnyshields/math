/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cited.Discharge
import SkewExistenceAyb.Grids.IncrementProof

/-!
# The increment assertion of the primitive graph

`lem:primitive-graph`, the increment assertion, with the cited statements discharged.
-/

namespace SkewExistenceAyb.Cited

/-- **`lem:primitive-graph`**, constant increments force a constant list. -/
theorem primitiveIncrementProved (N : ℕ) : SkewExistenceAyb.Grids.IncrementStatement N :=
  SkewExistenceAyb.Grids.increment pitch fixedInnerMark faithfulComposition N

end SkewExistenceAyb.Cited
