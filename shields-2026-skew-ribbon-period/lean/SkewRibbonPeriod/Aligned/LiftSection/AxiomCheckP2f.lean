/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.SourceConclusion

/-!
# Axiom footprint guard for the section conclusion
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.eq_or_eq_neg_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_or_eq_neg_of_vanishing
