/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveDetProper

/-!
# Axiom footprint guard for the proper corner of the row probes

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.evalSeries_eq_of_isBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evalSeries_eq_of_isBelow

/-- info: 'SkewRibbonPeriod.pderiv_compositionMap_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pderiv_compositionMap_X

/-- info: 'SkewRibbonPeriod.pderiv_compositionMap_X_isBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pderiv_compositionMap_X_isBelow

/-- info: 'SkewRibbonPeriod.evalSeries_rawSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evalSeries_rawSeries

/-- info: 'SkewRibbonPeriod.coeff_positiveSectionH_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_positiveSectionH_low

/-- info: 'SkewRibbonPeriod.positiveProperDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveProperDet

end SkewRibbonPeriod
