/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.OrientationProfileCaps

/-!
# Axiom check: both end windows from one occurrence

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.orientation_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.orientation_profile

/-- info: 'SkewRibbonPeriod.conormal_caps_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.conormal_caps_single

/-- info: 'SkewRibbonPeriod.emptyNoncellRealization_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.emptyNoncellRealization_single

