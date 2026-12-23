/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.ConormalCaps

/-!
# Axiom guard for `lem:conormal-caps` with its permitted representative

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.conormal_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.conormal_fiber

/-- info: 'SkewRibbonPeriod.conormal_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.conormal_windows

/-- info: 'SkewRibbonPeriod.conormal_rep_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.conormal_rep_data

/-- info: 'SkewRibbonPeriod.conormalCapsStatement_of_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.conormalCapsStatement_of_orientation

/-- info: 'SkewRibbonPeriod.endWindowListsT_of_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.endWindowListsT_of_conormal

/-- info: 'SkewRibbonPeriod.emptyNoncellRealization'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyNoncellRealization'

