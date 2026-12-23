/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PackedExit
import SkewRestorationBash.Exit.PackedSourceMinimal

/-!
# The packed exit with the inductive package as its only binder

`packed_exit_of_hJ_minimal` with source minimality discharged by `packedChart_isSourceMinimal`.  The
conclusion is trivial on this chart, since `packedH` is the source itself and `packedChart` is
already a proper legal chart of it; the statement shows that the hypothesis set of the exit is
satisfiable, not a new result.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **The packed exit, with `hJ` the only binder.**  The conclusion holds on this chart without
`hJ`, since `packedChart` itself is a proper legal chart of `packedH`; the point is that every
other hypothesis of the exit is met by a concrete source-minimal chart. -/
theorem packed_exit_of_hJ (hJ : SkewAreaInduction.JointPackage 29) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf packedH :=
  packed_exit_of_hJ_minimal hJ packedChart_isSourceMinimal

end SkewRestorationBash
