/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.FibersZeroFree

/-!
# Axiom guard for the zero-free source parent

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.fullFibers_of_zeroFree_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fullFibers_of_zeroFree_parent
/-- info: 'SkewRibbonPeriod.substituteSource_of_zeroed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.substituteSource_of_zeroed
/-- info: 'SkewRibbonPeriod.emptyNoncellRealization_of_zeroed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyNoncellRealization_of_zeroed
