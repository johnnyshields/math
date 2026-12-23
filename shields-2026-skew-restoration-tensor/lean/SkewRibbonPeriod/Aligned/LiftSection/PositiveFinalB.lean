-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveFinalB.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveFinalB.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveFinalB.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveFinal
import SkewRibbonPeriod.Aligned.LiftSection.PositiveNoncellRealizationB

/-!
# The positive branch with the case-(b) reduction proved

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`).

`positiveNoncellRealization_final` carried the reduction of the case-(b) coincident fine mark to
case (a) as a hypothesis; `positiveNoncellRealization_of_A` proves it, so `PositiveCaseBReduction`
holds.  What remains are the phase of the residue quotient, the positive end windows and the
calibration.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- **The case-(b) reduction**, proved by antitransposing the whole comparison. -/
theorem positiveCaseBReduction : PositiveCaseBReduction :=
  positiveNoncellRealization_of_A

/-- **The positive-mark branch**, from the phase identification, the end windows and the
calibration. -/
theorem positiveNoncellRealization_final' (hφ : PhaseIsMarkPhase) (hW : PositiveEndWindows)
    (hC : PositiveCalibrationStatementU) : PositiveNoncellRealization :=
  positiveNoncellRealization_final hφ hW hC positiveCaseBReduction

/-- **The core lift**, from the phase identification, the end windows and the calibration. -/
theorem noncellCoreLift_final' (hφ : PhaseIsMarkPhase) (hW : PositiveEndWindows)
    (hC : PositiveCalibrationStatementU) : NoncellCoreLift :=
  noncellCoreLift_final hφ hW hC positiveCaseBReduction

end SkewRibbonPeriod
