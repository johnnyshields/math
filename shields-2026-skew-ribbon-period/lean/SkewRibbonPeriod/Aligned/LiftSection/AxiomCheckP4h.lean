/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.RowMap
import SkewRibbonPeriod.Aligned.LiftSection.SectionSeries
import SkewRibbonPeriod.Aligned.LiftSection.SchurComplement
import SkewRibbonPeriod.Aligned.LiftSection.EmptySection

/-!
# Axiom footprint guard for the fine row map at an empty mark
-/

open SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.normalizerRow_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalizerRow_of_empty

/-- info: 'SkewRibbonPeriod.compositionMap_X_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compositionMap_X_of_empty

/-- info: 'SkewRibbonPeriod.emptySectionH_mul_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emptySectionH_mul_G
/-- info: 'SkewRibbonPeriod.emptySectionH_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emptySectionH_congr
/-- info: 'SkewRibbonPeriod.positiveSectionH_mul_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveSectionH_mul_G
/-- info: 'SkewRibbonPeriod.positiveSectionH_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positiveSectionH_congr

/-- info: 'SkewRibbonPeriod.det_bordered_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_bordered_eq
/-- info: 'SkewRibbonPeriod.eval_schur_eq_of_coframe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_schur_eq_of_coframe

/-- info: 'SkewRibbonPeriod.UnionData.mem_betaX_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnionData.mem_betaX_union
/-- info: 'SkewRibbonPeriod.UnionData.mem_betaY_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnionData.mem_betaY_union
/-- info: 'SkewRibbonPeriod.unionData_rowProbe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unionData_rowProbe
/-- info: 'SkewRibbonPeriod.eval_schur_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_schur_probe
/-- info: 'SkewRibbonPeriod.probe_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms probe_lists
/-- info: 'SkewRibbonPeriod.det_probe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_probe_eq
/-- info: 'SkewRibbonPeriod.empty_section_calibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_section_calibration
