-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/EmptyRealization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/EmptyRealization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/EmptyRealization.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.TransportAssemble
import SkewRibbonPeriod.Aligned.LiftSection.PaperTransportWindows

/-!
# The empty-mark branch of the noncell realization

Formalizes `shields-2026-skew-ribbon-period.tex`, noncell realization (`prop:noncell-realization`).

The end windows of `lem:conormal-caps` against a transport (`paper_endWindowsT`) feed the
transported section assembly, giving the empty-mark branch unconditionally.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- **The empty-mark branch of `prop:noncell-realization`.** -/
theorem emptyNoncellRealization : EmptyNoncellRealization :=
  emptyNoncellRealization_of_transport paper_endWindowsT

end SkewRibbonPeriod
