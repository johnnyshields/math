/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.Reduction

/-!
# Axiom footprint guard for the core lift reduction
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.noncellCoreLift_of_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noncellCoreLift_of_realization

/-- info: 'SkewRibbonPeriod.noncellRealization_of_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noncellRealization_of_branches

/-- info: 'SkewRibbonPeriod.noncellCoreLift_of_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noncellCoreLift_of_branches
