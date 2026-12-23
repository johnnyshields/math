/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.InductionStatement

/-!
# Axiom footprint of the induction statement modules

Sorry-free.
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.exists_translate_of_lists_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_translate_of_lists_eq
/-- info: 'SkewRibbonPeriod.residueQuotient_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residueQuotient_rotate
/-- info: 'SkewRibbonPeriod.literal_iff_listQuot_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_iff_listQuot_agrees
/-- info: 'SkewRibbonPeriod.class_quotient_literal_of_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms class_quotient_literal_of_agrees
/-- info: 'SkewRibbonPeriod.literalInduction_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literalInduction_of_windows
/-- info: 'SkewRibbonPeriod.literal_residueQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_residueQuotient
