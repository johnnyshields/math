/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.SectionRealization

/-!
# Axiom footprint guard for the empty-mark realization from a source section
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.empty_noncell_realization_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_noncell_realization_of_section

/-- info: 'SkewRibbonPeriod.scaleHom_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scaleHom_of_homogeneous
