/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.ActivationProofs
import SkewRibbonRecognition.Completion.ActivationProofs10Delta
import SkewRibbonRecognition.Completion.ActivationProofs10Pack
import SkewRibbonRecognition.Completion.ActivationProofs5DualCore
import SkewRibbonRecognition.Completion.ActivationProofs5DualInvol
import SkewRibbonRecognition.Completion.ActivationProofs5DualSeries
import SkewRibbonRecognition.Completion.ActivationProofs6Abs
import SkewRibbonRecognition.Completion.ActivationProofs6Alg
import SkewRibbonRecognition.Completion.EmptyCycleClasses
import SkewRibbonRecognition.Completion.EmptyCycleSum
import SkewRibbonRecognition.Completion.EmptyCycleWords
import SkewRibbonRecognition.Completion.EndpointTruncation
import SkewRibbonRecognition.Completion.LineDeckAllJ
import SkewRibbonRecognition.Completion.LineDeckBranch
import SkewRibbonRecognition.Completion.LineDeckBridge
import SkewRibbonRecognition.Completion.LineDeckColSplit
import SkewRibbonRecognition.Completion.LineDeckCurl
import SkewRibbonRecognition.Completion.LineDeckCutoff
import SkewRibbonRecognition.Completion.LineDeckDichotomy
import SkewRibbonRecognition.Completion.LineDeckEmpty
import SkewRibbonRecognition.Completion.LineDeckGeneric
import SkewRibbonRecognition.Completion.LineDeckGradeClip
import SkewRibbonRecognition.Completion.LineDeckHalf
import SkewRibbonRecognition.Completion.LineDeckHalfBase
import SkewRibbonRecognition.Completion.LineDeckHalfCut
import SkewRibbonRecognition.Completion.LineDeckHalfGrad
import SkewRibbonRecognition.Completion.LineDeckK
import SkewRibbonRecognition.Completion.LineDeckLanding
import SkewRibbonRecognition.Completion.LineDeckMixedEntry
import SkewRibbonRecognition.Completion.LineDeckNegC
import SkewRibbonRecognition.Completion.LineDeckNoCur
import SkewRibbonRecognition.Completion.LineDeckOppNr
import SkewRibbonRecognition.Completion.LineDeckOpposite
import SkewRibbonRecognition.Completion.LineDeckOrient
import SkewRibbonRecognition.Completion.LineDeckPsi
import SkewRibbonRecognition.Completion.LineDeckRange
import SkewRibbonRecognition.Completion.LineDeckRotCard
import SkewRibbonRecognition.Completion.LineDeckRotData
import SkewRibbonRecognition.Completion.LineDeckSelf
import SkewRibbonRecognition.Completion.LineDeckShape
import SkewRibbonRecognition.Completion.LineDeckUnfurled
import SkewRibbonRecognition.Completion.LineDeckWaveCur
import SkewRibbonRecognition.Completion.LineDeckWholeK
import SkewRibbonRecognition.Completion.LineRowProofsCol
import SkewRibbonRecognition.Completion.OrdinaryPinchesCtx
import SkewRibbonRecognition.Completion.PeriodRigidityProof
import SkewRibbonRecognition.Completion.RecognitionCur
import SkewRibbonRecognition.Completion.SelfEmptyActive
import SkewRibbonRecognition.Completion.SelfEmptyEndpoint
import SkewRibbonRecognition.Completion.SelfEmptyInj
import SkewRibbonRecognition.Completion.SelfEmptyPsi
import SkewRibbonRecognition.Completion.SelfEmptyScalarForm
import SkewRibbonRecognition.Completion.SelfEmptySum
import SkewRibbonRecognition.Completion.SelfInnerNFUpper
import SkewRibbonRecognition.Completion.SkewBilinear
import SkewRibbonRecognition.Completion.SourceReductionBlockPos
import SkewRibbonRecognition.Completion.SourceReductionBridgeELabelsH
import SkewRibbonRecognition.Completion.SourceReductionBridgeENonzeroH
import SkewRibbonRecognition.Completion.SourceReductionBridgeESetsH
import SkewRibbonRecognition.Completion.SourceReductionExtremeCramer
import SkewRibbonRecognition.Completion.SourceReductionMaskBorderedH
import SkewRibbonRecognition.Completion.SourceReductionNativeChannels
import SkewRibbonRecognition.Completion.SourceReductionRecordsH
import SkewRibbonRecognition.Completion.SourceReductionSandwichEH

/-!
# Axiom footprint: the headline declarations of the Completion modules

Each documented theorem (or the last theorem of a module with no documented one) must
depend on no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

/-- info: 'SkewRibbonRecognition.derivation_sq_mul_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.derivation_sq_mul_eq
/-- info: 'SkewRibbonRecognition.Comparison.det_core_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.det_core_blocks
/-- info: 'SkewRibbonRecognition.Comparison.adj_portBordered_inl_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.adj_portBordered_inl_inr
/-- info: 'SkewRibbonRecognition.Comparison.MxPack.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.MxPack.identity
/-- info: 'SkewRibbonRecognition.RR_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.RR_transport
/-- info: 'SkewRibbonRecognition.coeff_mul_lt_of_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coeff_mul_lt_of_orders
/-- info: 'SkewRibbonRecognition.coeff_UR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coeff_UR
/-- info: 'SkewRibbonRecognition.phi_globalScalar_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.phi_globalScalar_right
/-- info: 'SkewRibbonRecognition.phi_globalScalar_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.phi_globalScalar_left
/-- info: 'SkewRibbonRecognition.mxRow_ne_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mxRow_ne_low
/-- info: 'SkewRibbonRecognition.adj_mx_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.adj_mx_port
/-- info: 'SkewRibbonRecognition.mx_Mz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mx_Mz
/-- info: 'SkewRibbonRecognition.mx_wM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mx_wM
/-- info: 'SkewRibbonRecognition.mx_Kz_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mx_Kz_low
/-- info: 'SkewRibbonRecognition.mx_w_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mx_w_left
/-- info: 'SkewRibbonRecognition.EmptyCycles.orbit_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.EmptyCycles.orbit_exists
/-- info: 'SkewRibbonRecognition.EmptyCycles.constant_on_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.EmptyCycles.constant_on_class
/-- info: 'SkewRibbonRecognition.EmptyCycles.sum_range_mul_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.EmptyCycles.sum_range_mul_mod
/-- info: 'SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.sum_words_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.sum_words_eq
/-- info: 'SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.abs_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.abs_diff_le
/-- info: 'SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.sum_first_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.sum_first_strip
/-- info: 'SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.wordB_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.wordB_class
/-- info: 'SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.wordA_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.EmptyCycles.EmptyCyclesData.wordA_class
/-- info: 'SkewRibbonRecognition.Completion.coeff_trunc_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Completion.coeff_trunc_mul
/-- info: 'SkewRibbonRecognition.Completion.coeff_trunc_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Completion.coeff_trunc_cross
/-- info: 'SkewRibbonRecognition.LineTail.genMap_allJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.genMap_allJ
/-- info: 'SkewRibbonRecognition.Comparison.landingGG_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGG_zero
/-- info: 'SkewRibbonRecognition.Comparison.landingPurePG_of_PP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingPurePG_of_PP
/-- info: 'SkewRibbonRecognition.Comparison.landingBranchI_of_PP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingBranchI_of_PP
/-- info: 'SkewRibbonRecognition.LineTail.evalAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.evalAdj
/-- info: 'SkewRibbonRecognition.LineTail.eval_groupC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.eval_groupC
/-- info: 'SkewRibbonRecognition.LineTail.exists_psi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.exists_psi
/-- info: 'SkewRibbonRecognition.Comparison.inv_mul_colSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.inv_mul_colSplit
/-- info: 'SkewRibbonRecognition.Comparison.det_colSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.det_colSplit
/-- info: 'SkewRibbonRecognition.Comparison.det_submatrix_two_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.det_submatrix_two_equiv
/-- info: 'SkewRibbonRecognition.Comparison.trace_inv_colSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.trace_inv_colSplit
/-- info: 'SkewRibbonRecognition.Comparison.submatrix_inr_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.submatrix_inr_mul
/-- info: 'SkewRibbonRecognition.Comparison.trace_colSplit_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.trace_colSplit_compress
/-- info: 'SkewRibbonRecognition.Comparison.curl_of_weighted_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.curl_of_weighted_gradient
/-- info: 'SkewRibbonRecognition.Comparison.landingNonHalfCutoff_of_nonHalfSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingNonHalfCutoff_of_nonHalfSplice
/-- info: 'SkewRibbonRecognition.Comparison.firstMatrix_killing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.firstMatrix_killing
/-- info: 'SkewRibbonRecognition.Comparison.purePG_of_gradientEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.purePG_of_gradientEq
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_purePG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_purePG
/-- info: 'SkewRibbonRecognition.Comparison.landingPurePG_of_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingPurePG_of_dichotomy
/-- info: 'SkewRibbonRecognition.Comparison.unfurled_whole_cutoff_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.unfurled_whole_cutoff_empty
/-- info: 'SkewRibbonRecognition.Comparison.unfurled_blocks_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.unfurled_blocks_empty
/-- info: 'SkewRibbonRecognition.Comparison.landingGG_zero_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGG_zero_empty
/-- info: 'SkewRibbonRecognition.Comparison.landingPurePG_of_PP_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingPurePG_of_PP_empty
/-- info: 'SkewRibbonRecognition.Comparison.landingBranchI_of_PP_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingBranchI_of_PP_empty
/-- info: 'SkewRibbonRecognition.LineTail.genMap_keyAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.genMap_keyAdj
/-- info: 'SkewRibbonRecognition.LineTail.genMap_adjDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.genMap_adjDiff
/-- info: 'SkewRibbonRecognition.LineTail.genMap_adjDiffZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.genMap_adjDiffZ
/-- info: 'SkewRibbonRecognition.LineTail.exists_allJ_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.exists_allJ_ne_zero
/-- info: 'SkewRibbonRecognition.Comparison.grade_keyed_current_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.grade_keyed_current_clip
/-- info: 'SkewRibbonRecognition.LineTail.window_landingArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.window_landingArray
/-- info: 'SkewRibbonRecognition.LineTail.coarse_of_allKZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.coarse_of_allKZero
/-- info: 'SkewRibbonRecognition.LineTail.not_allKZero_of_nonHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.not_allKZero_of_nonHalf
/-- info: 'SkewRibbonRecognition.Comparison.landing_baseline_J_of_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landing_baseline_J_of_halfTurn
/-- info: 'SkewRibbonRecognition.Comparison.landingArray_halfTurn_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingArray_halfTurn_neg
/-- info: 'SkewRibbonRecognition.Comparison.cutoff_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.cutoff_halfTurn
/-- info: 'SkewRibbonRecognition.Comparison.cutoffEq_of_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.cutoffEq_of_halfTurn
/-- info: 'SkewRibbonRecognition.Comparison.landing_cutoff_numerator_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landing_cutoff_numerator_halfTurn
/-- info: 'SkewRibbonRecognition.Comparison.landing_cutoff_denominator_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landing_cutoff_denominator_halfTurn
/-- info: 'SkewRibbonRecognition.Comparison.empty_cutoff_numerator_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.empty_cutoff_numerator_halfTurn
/-- info: 'SkewRibbonRecognition.Comparison.empty_cutoff_denominator_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.empty_cutoff_denominator_halfTurn
/-- info: 'SkewRibbonRecognition.Comparison.landingGradientEq_of_halfTurn_nr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_of_halfTurn_nr
/-- info: 'SkewRibbonRecognition.Comparison.landingPurePG_of_dichotomy_nr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingPurePG_of_dichotomy_nr
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_nr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_nr
/-- info: 'SkewRibbonRecognition.LineTail.label_le_top'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.label_le_top'
/-- info: 'SkewRibbonRecognition.LineTail.window_landingArray'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.window_landingArray'
/-- info: 'SkewRibbonRecognition.LineTail.landingK_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.landingK_one
/-- info: 'SkewRibbonRecognition.LineTail.landingAllKZero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.landingAllKZero_iff
/-- info: 'SkewRibbonRecognition.LineTail.landingEv_groupC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.landingEv_groupC
/-- info: 'SkewRibbonRecognition.LineTail.deckC_eq_of_landing_groupC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.deckC_eq_of_landing_groupC
/-- info: 'SkewRibbonRecognition.Comparison.mixedEntry_eq_mixedCompress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.mixedEntry_eq_mixedCompress
/-- info: 'SkewRibbonRecognition.Comparison.mixed_hnull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.mixed_hnull
/-- info: 'SkewRibbonRecognition.LineTail.pderiv_cross_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.pderiv_cross_entry
/-- info: 'SkewRibbonRecognition.LineTail.deckD_least_eq_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.deckD_least_eq_pderiv
/-- info: 'SkewRibbonRecognition.LineTail.deckC_eq_of_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.deckC_eq_of_negative
/-- info: 'SkewRibbonRecognition.LineTail.tail_product_eq_of_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.tail_product_eq_of_negative
/-- info: 'SkewRibbonRecognition.coarse_of_negativeDeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coarse_of_negativeDeck
/-- info: 'SkewRibbonRecognition.Comparison.landingGG_zero_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGG_zero_first
/-- info: 'SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_rot'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_rot'
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_pg_rot'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_pg_rot'
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_signfree_pg_rot'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_signfree_pg_rot'
/-- info: 'SkewRibbonRecognition.Comparison.emptyShape_of_landing_pg_rot'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.emptyShape_of_landing_pg_rot'
/-- info: 'SkewRibbonRecognition.Comparison.landingPurePG_of_PP_empty_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingPurePG_of_PP_empty_first
/-- info: 'SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_nr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_nr
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_opposite_nr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_opposite_nr
/-- info: 'SkewRibbonRecognition.Comparison.PP_zero_of_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.PP_zero_of_opposite
/-- info: 'SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_empty
/-- info: 'SkewRibbonRecognition.Comparison.respPart_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.respPart_eq_sum
/-- info: 'SkewRibbonRecognition.Comparison.unfW_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.unfW_one
/-- info: 'SkewRibbonRecognition.Comparison.orientationSum_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.orientationSum_der
/-- info: 'SkewRibbonRecognition.Comparison.unfurled_whole_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.unfurled_whole_cutoff
/-- info: 'SkewRibbonRecognition.Comparison.unfJ_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.unfJ_eq_sum
/-- info: 'SkewRibbonRecognition.Comparison.J_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.J_sum_eq
/-- info: 'SkewRibbonRecognition.Comparison.unfurled_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.unfurled_blocks
/-- info: 'SkewRibbonRecognition.LineTail.psiMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.psiMap_injective
/-- info: 'SkewRibbonRecognition.LineTail.window_sum_eq_groupC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.window_sum_eq_groupC
/-- info: 'SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_rot
/-- info: 'SkewRibbonRecognition.Comparison.exists_first_grade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.exists_first_grade
/-- info: 'SkewRibbonRecognition.Comparison.landingGG_zero_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingGG_zero_nat
/-- info: 'SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingBranchI_of_opposite_nat
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_selfData_nocur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_selfData_nocur
/-- info: 'SkewRibbonRecognition.Comparison.landingPurePG_of_dichotomy'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingPurePG_of_dichotomy'
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_dichotomy
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_pg_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_pg_rot
/-- info: 'SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_signfree_pg_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinaryShape_of_landing_signfree_pg_rot
/-- info: 'SkewRibbonRecognition.Comparison.emptyShape_of_landing_pg_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.emptyShape_of_landing_pg_rot
/-- info: 'SkewRibbonRecognition.Comparison.jacobiForm_eq_unf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.jacobiForm_eq_unf
/-- info: 'SkewRibbonRecognition.Comparison.fullJ_eq_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.fullJ_eq_diag
/-- info: 'SkewRibbonRecognition.LineTail.window_diag_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.window_diag_zero
/-- info: 'SkewRibbonRecognition.LineTail.jacobiForm_landing_of_allKZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.LineTail.jacobiForm_landing_of_allKZero
/-- info: 'SkewRibbonRecognition.Comparison.den_off_coarse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.den_off_coarse
/-- info: 'SkewRibbonRecognition.Comparison.waveOK_of_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.waveOK_of_input
/-- info: 'SkewRibbonRecognition.Comparison.landing_keyed_current_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landing_keyed_current_ok
/-- info: 'SkewRibbonRecognition.Comparison.landingWaveCurrents_of_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.landingWaveCurrents_of_first
/-- info: 'SkewRibbonRecognition.Comparison.wholeResp_zero_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.wholeResp_zero_const
/-- info: 'SkewRibbonRecognition.Comparison.wholeResp_one_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.wholeResp_one_matrix
/-- info: 'SkewRibbonRecognition.Comparison.gradientEqK_of_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.gradientEqK_of_cutoff
/-- info: 'SkewRibbonRecognition.Comparison.blocks_of_gradientEqK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.blocks_of_gradientEqK
/-- info: 'SkewRibbonRecognition.Xw_compose_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Xw_compose_two
/-- info: 'SkewRibbonRecognition.Yw_compose_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Yw_compose_two
/-- info: 'SkewRibbonRecognition.Xw_colCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Xw_colCopy
/-- info: 'SkewRibbonRecognition.Yw_colCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Yw_colCopy
/-- info: 'SkewRibbonRecognition.ordinary_pinches_of_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_pinches_of_ctx
/-- info: 'SkewRibbonRecognition.periodRigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.periodRigidity
/-- info: 'SkewRibbonRecognition.ordinaryZeroReadersCoreLtCur_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinaryZeroReadersCoreLtCur_of
/-- info: 'SkewRibbonRecognition.ordinaryZeroResponseCur_of_readersLt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinaryZeroResponseCur_of_readersLt
/-- info: 'SkewRibbonRecognition.emptyZeroResponseCur_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.emptyZeroResponseCur_of_core
/-- info: 'SkewRibbonRecognition.mixedZeroResponseCur_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixedZeroResponseCur_of_core
/-- info: 'SkewRibbonRecognition.mainFiber_caseACur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mainFiber_caseACur
/-- info: 'SkewRibbonRecognition.ordinaryActiveExit_of_pairsCur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinaryActiveExit_of_pairsCur
/-- info: 'SkewRibbonRecognition.recognition_of_pairs_siLtCur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.recognition_of_pairs_siLtCur
/-- info: 'SkewRibbonRecognition.kerC_identity_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.kerC_identity_active
/-- info: 'SkewRibbonRecognition.selfEmpty_of_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.selfEmpty_of_active
/-- info: 'SkewRibbonRecognition.endpointProductEq_of_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpointProductEq_of_sums
/-- info: 'SkewRibbonRecognition.psi_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.psi_injOn
/-- info: 'SkewRibbonRecognition.adjZ_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.adjZ_right
/-- info: 'SkewRibbonRecognition.scalar_phi_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.scalar_phi_form
/-- info: 'SkewRibbonRecognition.sum_portsY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.sum_portsY
/-- info: 'SkewRibbonRecognition.selfInnerActivationBr_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.selfInnerActivationBr_of_upper
/-- info: 'SkewRibbonRecognition.Completion.sum_quadratic_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Completion.sum_quadratic_skew
/-- info: 'SkewRibbonRecognition.Completion.sum_mul_affine_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Completion.sum_mul_affine_skew
/-- info: 'SkewRibbonRecognition.Completion.sum_split_affine_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Completion.sum_split_affine_skew
/-- info: 'SkewRibbonRecognition.pot_emb_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.pot_emb_nat
/-- info: 'SkewRibbonRecognition.pot_emb_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.pot_emb_lt_iff
/-- info: 'SkewRibbonRecognition.native_emb_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.native_emb_block
/-- info: 'SkewRibbonRecognition.native_emb_block_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.native_emb_block_col
/-- info: 'SkewRibbonRecognition.eCols_injectiveH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.eCols_injectiveH
/-- info: 'SkewRibbonRecognition.jtDet_ne_zero_of_interlacedH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.jtDet_ne_zero_of_interlacedH
/-- info: 'SkewRibbonRecognition.tail_leH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.tail_leH
/-- info: 'SkewRibbonRecognition.ordinary_B_ne_zeroH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_B_ne_zeroH
/-- info: 'SkewRibbonRecognition.ordinary_C_ne_zeroH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_C_ne_zeroH
/-- info: 'SkewRibbonRecognition.ordinary_A_ne_zeroH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_A_ne_zeroH
/-- info: 'SkewRibbonRecognition.mem_chainUnion_nativeH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mem_chainUnion_nativeH
/-- info: 'SkewRibbonRecognition.ordinary_betaX_eqH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_betaX_eqH
/-- info: 'SkewRibbonRecognition.ordinary_betaY_eqH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_betaY_eqH
/-- info: 'SkewRibbonRecognition.hwd_eq_cardH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.hwd_eq_cardH
/-- info: 'SkewRibbonRecognition.ordinaryNativeDataH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinaryNativeDataH
/-- info: 'SkewRibbonRecognition.e_ellNum_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.e_ellNum_marked
/-- info: 'SkewRibbonRecognition.e_uNum_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.e_uNum_marked
/-- info: 'SkewRibbonRecognition.eNormKernel_applyH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.eNormKernel_applyH
/-- info: 'SkewRibbonRecognition.e_four_channelsH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.e_four_channelsH
/-- info: 'SkewRibbonRecognition.e_main_channelH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.e_main_channelH
/-- info: 'SkewRibbonRecognition.native_channel_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.native_channel_bundle
/-- info: 'SkewRibbonRecognition.mask_budget_native_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mask_budget_native_right
/-- info: 'SkewRibbonRecognition.mask_budget_native_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mask_budget_native_left
/-- info: 'SkewRibbonRecognition.mask_budget_native_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mask_budget_native_native
/-- info: 'SkewRibbonRecognition.schur_factor_adjugateH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.schur_factor_adjugateH
/-- info: 'SkewRibbonRecognition.leftRecordH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.leftRecordH
/-- info: 'SkewRibbonRecognition.rightRecordH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.rightRecordH
/-- info: 'SkewRibbonRecognition.schurZ_entry_mul_detH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.schurZ_entry_mul_detH
/-- info: 'SkewRibbonRecognition.schurZ_eq_of_entriesH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.schurZ_eq_of_entriesH
/-- info: 'SkewRibbonRecognition.e_globalScalar_sandwichH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.e_globalScalar_sandwichH
/-- info: 'SkewRibbonRecognition.e_globalScalar_invH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.e_globalScalar_invH
