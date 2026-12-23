/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientCompose
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientLists
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientAnti
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientResidue
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientAssemble

namespace SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.residueQuotient_coinA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residueQuotient_coinA

/-- info: 'SkewRibbonPeriod.ResidueQuotient.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ResidueQuotient.compose

/-- info: 'SkewRibbonPeriod.residueQuotient_of_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residueQuotient_of_rotate

/-- info: 'SkewRibbonPeriod.posQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms posQuot

/-- info: 'SkewRibbonPeriod.residueQuotient_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residueQuotient_antitranspose

/-- info: 'SkewRibbonPeriod.exists_section_diagram_rho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_section_diagram_rho

/-- info: 'SkewRibbonPeriod.positivePhaseData_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positivePhaseData_core

/-- info: 'SkewRibbonPeriod.positivePhaseData_core_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positivePhaseData_core_b

/-- info: 'SkewRibbonPeriod.positiveResidueLists_of_phaseClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveResidueLists_of_phaseClosure

end SkewRibbonPeriod
