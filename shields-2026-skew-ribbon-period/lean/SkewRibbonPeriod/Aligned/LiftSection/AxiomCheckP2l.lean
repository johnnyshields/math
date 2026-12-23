/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.QuotientResidue

/-!
# Axiom guard for the list-level class quotient

Sorry-free.
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.listQuot_of_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms listQuot_of_rotate

/-- info: 'SkewRibbonPeriod.mem_betaX_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_betaX_rotate

/-- info: 'SkewRibbonPeriod.mem_betaY_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_betaY_rotate

/-- info: 'SkewRibbonPeriod.mem_betaX_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_betaX_translate

/-- info: 'SkewRibbonPeriod.class_quotient_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms class_quotient_lists

/-- info: 'SkewRibbonPeriod.ResidueData.of_listQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ResidueData.of_listQuot

/-- info: 'SkewRibbonPeriod.class_quotient_residueData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms class_quotient_residueData
