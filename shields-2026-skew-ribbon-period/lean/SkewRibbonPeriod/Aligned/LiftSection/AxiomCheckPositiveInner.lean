/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerPhase
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerCalibration

/-!
# Axiom guard: the ordinary-(a) positive branch from the fine inner

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.nativeSquare_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeSquare_of_legal

/-- info: 'SkewRibbonPeriod.words_at_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms words_at_phase

/-- info: 'SkewRibbonPeriod.phase_mem_betaY_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms phase_mem_betaY_inner

/-- info: 'SkewRibbonPeriod.phase_not_mem_betaX_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms phase_not_mem_betaX_inner

/-- info: 'SkewRibbonPeriod.PositiveNative.of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PositiveNative.of_windows

/-- info: 'SkewRibbonPeriod.positive_noncell_realization_of_sectionA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive_noncell_realization_of_sectionA

/-- info: 'SkewRibbonPeriod.positiveSourceSectionA_of_calibrationU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveSourceSectionA_of_calibrationU

/--
info: 'SkewRibbonPeriod.positiveNoncellRealizationA_of_calibrationU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positiveNoncellRealizationA_of_calibrationU

/-- info: 'SkewRibbonPeriod.positive_contact_of_fine_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive_contact_of_fine_mark

end SkewRibbonPeriod
