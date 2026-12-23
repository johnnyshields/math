/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveCalibration

/-!
# Axiom footprint guard for the positive calibration types

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.not_isETypeMark_and_isHTypeMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_isETypeMark_and_isHTypeMark

end SkewRibbonPeriod
