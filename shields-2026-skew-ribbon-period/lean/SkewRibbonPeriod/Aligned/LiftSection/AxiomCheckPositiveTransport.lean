/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveTransportPhase

/-!
# Axiom guard for the transported positive section

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.isPhases_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isPhases_rotate

/-- info: 'SkewRibbonPeriod.positiveTransportPhased_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.positiveTransportPhased_of_match

/-- info: 'SkewRibbonPeriod.positiveSourceSectionA_of_calibrationT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.positiveSourceSectionA_of_calibrationT

/-- info: 'SkewRibbonPeriod.noncellCoreLift_finalT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.noncellCoreLift_finalT

/-- info: 'SkewRibbonPeriod.noncellCoreLift_finalT'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.noncellCoreLift_finalT'
