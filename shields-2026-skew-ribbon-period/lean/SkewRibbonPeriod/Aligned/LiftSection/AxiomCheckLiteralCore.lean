/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.LiteralCore
import SkewRibbonPeriod.Aligned.LiftSection.CoreMarkMinimal

/-!
# Axiom footprint guard for the literal core quotient
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.literal_of_source_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_of_source_minimal

/-- info: 'SkewRibbonPeriod.coreMarkMinimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coreMarkMinimal
