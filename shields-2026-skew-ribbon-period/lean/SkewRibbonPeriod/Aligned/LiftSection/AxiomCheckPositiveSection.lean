/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveSectionAssemble

/-!
# Axiom footprint guard for the positive section

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.coeff_positiveSectionG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_positiveSectionG

/-- info: 'SkewRibbonPeriod.positive_source_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive_source_vanishing

/-- info: 'SkewRibbonPeriod.positive_noncell_realization_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive_noncell_realization_of_section

/-- info: 'SkewRibbonPeriod.positiveNoncellRealization_of_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveNoncellRealization_of_types

/-- info: 'SkewRibbonPeriod.positiveSourceSectionH_of_calibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveSourceSectionH_of_calibration

/-- info: 'SkewRibbonPeriod.positiveNoncellRealizationH_of_calibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveNoncellRealizationH_of_calibration

/-- info: 'SkewRibbonPeriod.positiveNoncellRealization_of_calibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveNoncellRealization_of_calibration

end SkewRibbonPeriod
