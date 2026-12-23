/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.LandingFirstRespOrdinary

/-!
# Axiom guard for the first-response shape of a landing

Each declaration below depends on `propext`, `Classical.choice` and `Quot.sound` only.

Sorry-free.
-/

#print axioms SkewRibbonRecognition.Comparison.inCoord_injective
#print axioms SkewRibbonRecognition.Comparison.partialField_inCoord_fineMap
#print axioms SkewRibbonRecognition.Comparison.wholeResp_one_eq
#print axioms SkewRibbonRecognition.Comparison.firstMatrix_eq_fineMap
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_gradient
#print axioms SkewRibbonRecognition.Comparison.landingColsOrd_eq
#print axioms SkewRibbonRecognition.Comparison.listOf_le_iff
#print axioms SkewRibbonRecognition.Comparison.phase_mem_betaY
#print axioms SkewRibbonRecognition.Comparison.landing_native_counts
#print axioms SkewRibbonRecognition.Comparison.landing_hlo
#print axioms SkewRibbonRecognition.Comparison.natListOf_cast
#print axioms SkewRibbonRecognition.Comparison.natListOf_injective
#print axioms SkewRibbonRecognition.Comparison.natListOf_mem_iff
#print axioms SkewRibbonRecognition.Comparison.card_landingColsOrd
#print axioms SkewRibbonRecognition.Comparison.natListFacts
#print axioms SkewRibbonRecognition.Comparison.cohToGraded_weighted
#print axioms SkewRibbonRecognition.Comparison.absAdj_eq_cohToGraded
#print axioms SkewRibbonRecognition.Comparison.gradeDiff_weighted
#print axioms SkewRibbonRecognition.Comparison.aeval_graft_weighted
#print axioms SkewRibbonRecognition.Comparison.keyedArray_weighted
#print axioms SkewRibbonRecognition.Comparison.keyedArray_neg
#print axioms SkewRibbonRecognition.Comparison.keyedArray_big
#print axioms SkewRibbonRecognition.Comparison.keyedArray_flags
#print axioms SkewRibbonRecognition.Comparison.aeval_graft_eval
#print axioms SkewRibbonRecognition.Comparison.landing_cells_ne
#print axioms SkewRibbonRecognition.Comparison.keyed_first_grade
#print axioms SkewRibbonRecognition.Comparison.landingQ_cast
#print axioms SkewRibbonRecognition.Comparison.finiteBlock_ordinary_landing
#print axioms SkewRibbonRecognition.Comparison.landing_wholeLists
#print axioms SkewRibbonRecognition.Comparison.fineMates_of_hasPhases
#print axioms SkewRibbonRecognition.Comparison.phase_mem_lowP
#print axioms SkewRibbonRecognition.Comparison.wholeData_ordinary_landing
#print axioms SkewRibbonRecognition.Comparison.fineKilling_ordinary_landing
#print axioms SkewRibbonRecognition.Comparison.exists_gradeDiff_ne_zero_of_firstSplice
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_gradientEq
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_landing
