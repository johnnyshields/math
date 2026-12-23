/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.SourceLists

/-!
# Axiom footprint guard for the section diagram
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.exists_section_diagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_section_diagram

/-- info: 'SkewRibbonPeriod.ResidueData.commonRes_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ResidueData.commonRes_range
