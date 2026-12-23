/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.SubstituteSource

/-!
# Axiom guard for the literal-composite source section

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.substituteSource_of_fullFibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.substituteSource_of_fullFibers

/-- info: 'SkewRibbonPeriod.emptySourceSection_of_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptySourceSection_of_substitute

/-- info: 'SkewRibbonPeriod.emptyNoncellRealization_of_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyNoncellRealization_of_substitute

