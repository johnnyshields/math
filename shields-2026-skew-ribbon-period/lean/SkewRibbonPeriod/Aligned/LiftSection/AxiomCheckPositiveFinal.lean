/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveFinal

/-!
# Axiom guard: the positive branch and the core lift

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.positivePhasedLists_of_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positivePhasedLists_of_phase

/-- info: 'SkewRibbonPeriod.positiveNoncellRealization_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveNoncellRealization_final

/-- info: 'SkewRibbonPeriod.noncellCoreLift_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noncellCoreLift_final


end SkewRibbonPeriod
