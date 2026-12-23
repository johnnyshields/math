-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Faithful/AxiomCheckA3.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/

import SkewRibbonPeriod.Faithful.TopVariable
import SkewRibbonPeriod.Faithful.PivotSubstitution
import SkewRibbonPeriod.Faithful.Faithful
import SkewRibbonPeriod.Faithful.FreshCoefficient
import SkewRibbonPeriod.ClassQuotient.Reassociation
import SkewRibbonPeriod.ClassQuotient.ClassQuotient
import SkewRibbonPeriod.ClassQuotient.FactorReversal

/-!
# Exact axiom footprint guards for faithfulness, the class quotient and factor reversal

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.profile_schur_top_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_schur_top_decomp

/-- info: 'SkewRibbonPeriod.cellSchur_top_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_top_decomp

/-- info: 'SkewRibbonPeriod.degreeOf_cellSchur_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_cellSchur_span

/-- info: 'SkewRibbonPeriod.degreeOf_cellSchur_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_cellSchur_gt

/-- info: 'SkewRibbonPeriod.pivotFamily_pv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pivotFamily_pv

/-- info: 'SkewRibbonPeriod.aeval_eq_self_of_mem_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aeval_eq_self_of_mem_supported

/-- info: 'SkewRibbonPeriod.aeval_eq_C_eval_of_mem_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aeval_eq_C_eval_of_mem_supported

/-- info: 'SkewRibbonPeriod.degreeOf_affine_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_affine_top

/-- info: 'SkewRibbonPeriod.pivotEmb_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pivotEmb_injective

/-- info: 'SkewRibbonPeriod.pivotSub_comp_pivotEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pivotSub_comp_pivotEmb

/-- info: 'SkewRibbonPeriod.pivotSub_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pivotSub_injective

/-- info: 'SkewRibbonPeriod.scalar_of_normalizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.scalar_of_normalizers

/-- info: 'SkewRibbonPeriod.normalizers_mem_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.normalizers_mem_supported

/-- info: 'SkewRibbonPeriod.fullNormalizer_mem_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fullNormalizer_mem_supported

/-- info: 'SkewRibbonPeriod.fullNormalizer_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fullNormalizer_ne_zero

/-- info: 'SkewRibbonPeriod.rowComposite_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowComposite_connected

/-- info: 'SkewRibbonPeriod.modifiedGen_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.modifiedGen_triangular

/-- info: 'SkewRibbonPeriod.faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.faithful

/-- info: 'SkewRibbonPeriod.IsReassociation.period_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsReassociation.period_width

/-- info: 'SkewRibbonPeriod.fullFibers_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fullFibers_of_below

/-- info: 'SkewRibbonPeriod.class_quotient_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.class_quotient_direct

/-- info: 'SkewRibbonPeriod.class_quotient_recurse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.class_quotient_recurse

/-- info: 'SkewRibbonPeriod.period_dvd_of_nonline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.period_dvd_of_nonline

/-- info: 'SkewRibbonPeriod.class_quotient_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.class_quotient_aux

/-- info: 'SkewRibbonPeriod.class_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.class_quotient

/-- info: 'SkewRibbonPeriod.factor_reversal_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.factor_reversal_exhaustion

/-- info: 'SkewRibbonPeriod.isBelow_of_polynomialSpan_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isBelow_of_polynomialSpan_lt

/-- info: 'SkewRibbonPeriod.rowComposite_top_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowComposite_top_below

/-- info: 'SkewRibbonPeriod.fresh_pivot_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fresh_pivot_coefficient

/-- info: 'SkewRibbonPeriod.faithful_carried_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.faithful_carried_outer

/-- info: 'SkewRibbonPeriod.faithful_carried_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.faithful_carried_mark
