/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.LiteralCoreDescent

/-!
# Axiom footprint guard for the descent of the matched end windows
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.endWindow_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endWindow_descend

/-- info: 'SkewRibbonPeriod.matchedEndWindows_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchedEndWindows_descend

/-- info: 'SkewRibbonPeriod.literal_of_reassociation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_of_reassociation
