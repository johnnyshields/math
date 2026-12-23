/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.SectionAssemble

/-!
# Axiom footprint of the empty source section

Guards the declarations of the source-section assembly: each depends only on the standard axioms.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.source_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms source_vanishing
/-- info: 'SkewRibbonPeriod.exists_section_coframe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_section_coframe
/-- info: 'SkewRibbonPeriod.exists_specialization_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_specialization_ne_zero
/-- info: 'SkewRibbonPeriod.ResidueData.of_core_listQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ResidueData.of_core_listQuot
/-- info: 'SkewRibbonPeriod.empty_source_residueData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_source_residueData
/-- info: 'SkewRibbonPeriod.empty_section_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_section_explicit
/-- info: 'SkewRibbonPeriod.emptySourceSection_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emptySourceSection_of_windows
/-- info: 'SkewRibbonPeriod.emptyNoncellRealization_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emptyNoncellRealization_of_windows

end SkewRibbonPeriod
