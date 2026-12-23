/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.LandingStageCWeights

/-!
# Axiom guard for the grouped cutoff equation and the landing gradient equation

Each declaration of `LandingStageCWeights` depends on `propext`, `Classical.choice` and
`Quot.sound` only.

Sorry-free.
-/

#print axioms SkewRibbonRecognition.Comparison.cutoffWeight_const
#print axioms SkewRibbonRecognition.Comparison.partialField_cutoffPotential
#print axioms SkewRibbonRecognition.Comparison.cutoffTerm_eq_zero
#print axioms SkewRibbonRecognition.Comparison.sum_group_orders
#print axioms SkewRibbonRecognition.Comparison.cutoffEq_iff_grouped
#print axioms SkewRibbonRecognition.Comparison.outResp_eq_wholeResp
#print axioms SkewRibbonRecognition.Comparison.coeff_clockSeries_pos
#print axioms SkewRibbonRecognition.Comparison.jacobiForm_eq_sum
#print axioms SkewRibbonRecognition.Comparison.sum_weight_clock
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_of_cutoffEq
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_of_baselineJ
