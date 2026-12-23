/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.Currents
import SkewRibbonRecognition.Comparison.Defs
import SkewRibbonRecognition.Comparison.SpliceDet
import SkewRibbonRecognition.Comparison.EndpointData
import SkewRibbonRecognition.Comparison.SpliceFlags
import SkewRibbonRecognition.Comparison.SubstitutionChain
import SkewRibbonRecognition.Comparison.SpliceSubst
import SkewRibbonRecognition.Comparison.TwoCopySplice
import SkewRibbonRecognition.Comparison.EffectiveCurrent
import SkewRibbonRecognition.Comparison.KeyedCurrent
import SkewRibbonRecognition.Comparison.SourceChart
import SkewRibbonRecognition.Comparison.KillingStep
import SkewRibbonRecognition.Comparison.FirstResponse
import SkewRibbonRecognition.Comparison.ActualSupport
import SkewRibbonRecognition.Comparison.TwoCopyWords
import SkewRibbonRecognition.Comparison.RowMark
import SkewRibbonRecognition.Comparison.MixedBlocks
import SkewRibbonRecognition.Comparison.BlockToeplitz
import SkewRibbonRecognition.Comparison.Crossing
import SkewRibbonRecognition.Comparison.FirstResponseChart
import SkewRibbonRecognition.Comparison.FirstGradeKilling
import SkewRibbonRecognition.Comparison.WaveSeparation
import SkewRibbonRecognition.Comparison.MixedBaseline
import SkewRibbonRecognition.Comparison.MateImplications
import SkewRibbonRecognition.Comparison.CurrentDegree
import SkewRibbonRecognition.Comparison.GradientCurl
import SkewRibbonRecognition.Comparison.ToeplitzShift
import SkewRibbonRecognition.Comparison.ActualSeam
import SkewRibbonRecognition.Comparison.PulseVariation
import SkewRibbonRecognition.Comparison.RecordCrossing
import SkewRibbonRecognition.Comparison.LiveCrossing
import SkewRibbonRecognition.Comparison.RowRecordSection
import SkewRibbonRecognition.Comparison.PulseCrossing
import SkewRibbonRecognition.Comparison.ActualCrossing
import SkewRibbonRecognition.Comparison.TwoPulseCrossing
import SkewRibbonRecognition.Comparison.WaveCrossing
import SkewRibbonRecognition.Comparison.ActualFlags
import SkewRibbonRecognition.Comparison.GradeCurrent
import SkewRibbonRecognition.Comparison.KeyedWaves
import SkewRibbonRecognition.Comparison.ResponseMap
import SkewRibbonRecognition.Comparison.LandingPulses
import SkewRibbonRecognition.Comparison.BaseWaves
import SkewRibbonRecognition.Comparison.LandingWaves
import SkewRibbonRecognition.Comparison.CoarseIndependence
import SkewRibbonRecognition.Comparison.DenominatorCrossing
import SkewRibbonRecognition.Comparison.NeutralChartSupport
import SkewRibbonRecognition.Comparison.OrdinaryFlags
import SkewRibbonRecognition.Comparison.FineChart
import SkewRibbonRecognition.Comparison.DenWaves
import SkewRibbonRecognition.Comparison.MixedPulseEntry
import SkewRibbonRecognition.Comparison.TwoKindCrossing
import SkewRibbonRecognition.Comparison.KindWaves
import SkewRibbonRecognition.Comparison.LandingRaise
import SkewRibbonRecognition.Comparison.OrdinaryPoint
import SkewRibbonRecognition.Comparison.LandingCurrents
import SkewRibbonRecognition.Comparison.LandingFiniteBlock

/-!
# Axiom guard for the comparison modules

Pins the axiom footprint of each headline declaration of `SkewRibbonRecognition.Comparison`.
-/

/-- info: 'SkewRibbonRecognition.Comparison.jacobi_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.jacobi_current
/-- info: 'SkewRibbonRecognition.Comparison.jacobi_current_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.jacobi_current_profile
/-- info: 'SkewRibbonRecognition.Comparison.jacobi_current_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.jacobi_current_pos
/-- info: 'SkewRibbonRecognition.Comparison.unit_cofactor_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.unit_cofactor_sum
/-- info: 'SkewRibbonRecognition.Comparison.adjugate_fromBlocks_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.adjugate_fromBlocks_splice
/-- info: 'SkewRibbonRecognition.Comparison.det_spliceMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.det_spliceMatrix
/-- info: 'SkewRibbonRecognition.Comparison.finerKind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.finerKind
/-- info: 'SkewRibbonRecognition.Comparison.markCofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.markCofactor
/-- info: 'SkewRibbonRecognition.Comparison.rowRecordAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.rowRecordAt
/-- info: 'SkewRibbonRecognition.Comparison.RowValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.RowValue
/-- info: 'SkewRibbonRecognition.Comparison.EndpointIncidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.EndpointIncidence
/-- info: 'SkewRibbonRecognition.Comparison.Pinches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.Pinches
/-- info: 'SkewRibbonRecognition.Comparison.betaDiagramOf_isNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.betaDiagramOf_isNorm
/-- info: 'SkewRibbonRecognition.Comparison.EndpointSpliceStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.EndpointSpliceStatement
/-- info: 'SkewRibbonRecognition.Comparison.flagMatrix_eq_spliceMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.flagMatrix_eq_spliceMatrix
/-- info: 'SkewRibbonRecognition.Comparison.det_flagMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.det_flagMatrix
/-- info: 'SkewRibbonRecognition.Comparison.globalScalar_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.globalScalar_eq_sum
/-- info: 'SkewRibbonRecognition.Comparison.schur_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.schur_ne_zero
/-- info: 'SkewRibbonRecognition.Comparison.partialField_coordElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.partialField_coordElt
/-- info: 'SkewRibbonRecognition.Comparison.wholeSubst_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.wholeSubst_algebraMap
/-- info: 'SkewRibbonRecognition.Comparison.wholeSubst_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.wholeSubst_div
/-- info: 'SkewRibbonRecognition.Comparison.derivation_aeval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.derivation_aeval
/-- info: 'SkewRibbonRecognition.Comparison.derivation_wholeSubst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.derivation_wholeSubst
/-- info: 'SkewRibbonRecognition.Comparison.shiftSub_adjugate_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.shiftSub_adjugate_col
/-- info: 'SkewRibbonRecognition.Comparison.shiftSub_adjugate_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.shiftSub_adjugate_row
/-- info: 'SkewRibbonRecognition.Comparison.closure_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.closure_telescope
/-- info: 'SkewRibbonRecognition.Comparison.coeff_shiftSub_globalScalar_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coeff_shiftSub_globalScalar_closed
/-- info: 'SkewRibbonRecognition.Comparison.cellSchur_twoCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.cellSchur_twoCopy
/-- info: 'SkewRibbonRecognition.Comparison.coeff_cellSchur_twoCopy_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coeff_cellSchur_twoCopy_shift
/-- info: 'SkewRibbonRecognition.Comparison.trace_adjugate_fromBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.trace_adjugate_fromBlocks
/-- info: 'SkewRibbonRecognition.Comparison.effective_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.effective_current
/-- info: 'SkewRibbonRecognition.Comparison.effective_current_adjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.effective_current_adjugate
/-- info: 'SkewRibbonRecognition.Comparison.keyed_effective_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.keyed_effective_current
/-- info: 'SkewRibbonRecognition.Comparison.derivation_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.derivation_inv
/-- info: 'SkewRibbonRecognition.Comparison.isUnit_substAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.isUnit_substAt
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_chart_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_chart_recover
/-- info: 'SkewRibbonRecognition.Comparison.mixed_chart_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_chart_recover
/-- info: 'SkewRibbonRecognition.Comparison.empty_chart_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.empty_chart_recover
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_returned_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_returned_fixed
/-- info: 'SkewRibbonRecognition.Comparison.fixedWord_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fixedWord_solve
/-- info: 'SkewRibbonRecognition.Comparison.fixedWord_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fixedWord_unique
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_chart_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_chart_injective
/-- info: 'SkewRibbonRecognition.Comparison.partialField_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.partialField_comm
/-- info: 'SkewRibbonRecognition.Comparison.affine_of_killing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.affine_of_killing
/-- info: 'SkewRibbonRecognition.Comparison.finite_block_of_waves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.finite_block_of_waves
/-- info: 'SkewRibbonRecognition.Comparison.finite_block_of_firstGrade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.finite_block_of_firstGrade
/-- info: 'SkewRibbonRecognition.Comparison.first_response_pure_PG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.first_response_pure_PG
/-- info: 'SkewRibbonRecognition.Comparison.chartSupport_of_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.chartSupport_of_flags
/-- info: 'SkewRibbonRecognition.Comparison.mixedChartSupport_of_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixedChartSupport_of_flags
/-- info: 'SkewRibbonRecognition.Comparison.ret_eq_wave_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ret_eq_wave_input
/-- info: 'SkewRibbonRecognition.Comparison.waveExp_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.waveExp_injOn
/-- info: 'SkewRibbonRecognition.Comparison.mixed_rs_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_rs_not_mem
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_rs_mem_betaX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_rs_mem_betaX
/-- info: 'SkewRibbonRecognition.Comparison.mixed_rs_not_mem_betaY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_rs_not_mem_betaY
/-- info: 'SkewRibbonRecognition.Comparison.numerator_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.numerator_null
/-- info: 'SkewRibbonRecognition.Comparison.coframe_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coframe_null
/-- info: 'SkewRibbonRecognition.Comparison.chartSupport_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.chartSupport_actual
/-- info: 'SkewRibbonRecognition.Comparison.mixedChartSupport_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixedChartSupport_actual
/-- info: 'SkewRibbonRecognition.Comparison.chartSupport_actual_coh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.chartSupport_actual_coh
/-- info: 'SkewRibbonRecognition.Comparison.Xw_twoCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.Xw_twoCopy
/-- info: 'SkewRibbonRecognition.Comparison.Yw_twoCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.Yw_twoCopy
/-- info: 'SkewRibbonRecognition.Comparison.hasPhases_of_endRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.hasPhases_of_endRows
/-- info: 'SkewRibbonRecognition.Comparison.exists_cellProfile_of_betas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.exists_cellProfile_of_betas
/-- info: 'SkewRibbonRecognition.Comparison.twoCopyFlags_of_endRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.twoCopyFlags_of_endRows
/-- info: 'SkewRibbonRecognition.Comparison.cellSchur_twoCopy_of_endRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.cellSchur_twoCopy_of_endRows
/-- info: 'SkewRibbonRecognition.Comparison.aeval_eq_zero_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.aeval_eq_zero_of_sum
/-- info: 'SkewRibbonRecognition.Comparison.one_wave_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.one_wave_separate
/-- info: 'SkewRibbonRecognition.Comparison.two_wave_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.two_wave_separate
/-- info: 'SkewRibbonRecognition.Comparison.finite_block_of_currents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.finite_block_of_currents
/-- info: 'SkewRibbonRecognition.Comparison.baseMatrix_blockTriangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.baseMatrix_blockTriangular
/-- info: 'SkewRibbonRecognition.Comparison.mixed_baseline_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_baseline_det
/-- info: 'SkewRibbonRecognition.Comparison.endRows_of_rowMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.endRows_of_rowMark
/-- info: 'SkewRibbonRecognition.Comparison.twoCopyFlags_of_rowMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.twoCopyFlags_of_rowMark
/-- info: 'SkewRibbonRecognition.Comparison.cellSchur_twoCopy_of_rowMark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.cellSchur_twoCopy_of_rowMark
/-- info: 'SkewRibbonRecognition.Comparison.cellSchur_twoCopy_of_isEmptyMark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.cellSchur_twoCopy_of_isEmptyMark
/-- info: 'SkewRibbonRecognition.Comparison.mixed_Xw_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_Xw_high
/-- info: 'SkewRibbonRecognition.Comparison.mixed_Yw_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_Yw_high
/-- info: 'SkewRibbonRecognition.Comparison.legal_low_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.legal_low_card
/-- info: 'SkewRibbonRecognition.Comparison.legal_mid_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.legal_mid_card
/-- info: 'SkewRibbonRecognition.Comparison.det_jt_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.det_jt_of_blocks
/-- info: 'SkewRibbonRecognition.Comparison.mixed_rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_rows_iff
/-- info: 'SkewRibbonRecognition.Comparison.mixed_baseline_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_baseline_iff
/-- info: 'SkewRibbonRecognition.Comparison.mixedBaseline_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixedBaseline_card
/-- info: 'SkewRibbonRecognition.Comparison.mixed_baseline_det_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_baseline_det_actual
/-- info: 'SkewRibbonRecognition.Comparison.toeplitzSection_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.toeplitzSection_mul
/-- info: 'SkewRibbonRecognition.Comparison.toeplitzSection_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.toeplitzSection_inv
/-- info: 'SkewRibbonRecognition.Comparison.toeplitzSection_fixedBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.toeplitzSection_fixedBlock
/-- info: 'SkewRibbonRecognition.Comparison.keyed_crossing_regroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.keyed_crossing_regroup
/-- info: 'SkewRibbonRecognition.Comparison.keyedPrefix_gradeDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.keyedPrefix_gradeDiff
/-- info: 'SkewRibbonRecognition.Comparison.gradeDiff_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.gradeDiff_support
/-- info: 'SkewRibbonRecognition.Comparison.finite_block_of_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.finite_block_of_keyed
/-- info: 'SkewRibbonRecognition.Comparison.killing_of_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.killing_of_keyed
/-- info: 'SkewRibbonRecognition.Comparison.first_response_of_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.first_response_of_keyed
/-- info: 'SkewRibbonRecognition.Comparison.finite_block_of_firstGrade_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.finite_block_of_firstGrade_actual

/-- info: 'SkewRibbonRecognition.Comparison.twoCopy_hole_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.twoCopy_hole_values

/-- info: 'SkewRibbonRecognition.Comparison.mate_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mate_bits

/-- info: 'SkewRibbonRecognition.Comparison.mates_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mates_of_legal

/-- info: 'SkewRibbonRecognition.Comparison.mates_of_originalMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mates_of_originalMark

/-- info: 'SkewRibbonRecognition.Comparison.totalDegree_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.totalDegree_schur

/-- info: 'SkewRibbonRecognition.Comparison.totalDegree_raisedTrace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.totalDegree_raisedTrace_le

/-- info: 'SkewRibbonRecognition.Comparison.isWeightedHomogeneous_raisedTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.isWeightedHomogeneous_raisedTrace

/-- info: 'SkewRibbonRecognition.Comparison.schur_not_dvd_kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.schur_not_dvd_kappa

/-- info: 'SkewRibbonRecognition.Comparison.eq_zero_of_kappa_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.eq_zero_of_kappa_mul

/-- info: 'SkewRibbonRecognition.Comparison.raisedTrace_eq_of_globalScalar_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.raisedTrace_eq_of_globalScalar_eq

/-- info: 'SkewRibbonRecognition.Comparison.currentEq_of_globalScalar_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.currentEq_of_globalScalar_eq

/-- info: 'SkewRibbonRecognition.Comparison.currentEq_of_rowMarks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.currentEq_of_rowMarks

/-- info: 'SkewRibbonRecognition.Comparison.symm_of_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.symm_of_gradient

/-- info: 'SkewRibbonRecognition.Comparison.curl_of_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.curl_of_gradient

/-- info: 'SkewRibbonRecognition.Comparison.toeplitzSection_X_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.toeplitzSection_X_pow_mul

/-- info: 'SkewRibbonRecognition.Comparison.derMatrix_toeplitzSection_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.derMatrix_toeplitzSection_inv

/-- info: 'SkewRibbonRecognition.Comparison.mem_availableRows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mem_availableRows_iff

/-- info: 'SkewRibbonRecognition.Comparison.mem_availableCols_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mem_availableCols_iff

/-- info: 'SkewRibbonRecognition.Comparison.mem_ordinaryWaveSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mem_ordinaryWaveSet_iff

/-- info: 'SkewRibbonRecognition.Comparison.mem_presentWaveSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mem_presentWaveSet_iff

/-- info: 'SkewRibbonRecognition.Comparison.availableRows_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.availableRows_nonneg

/-- info: 'SkewRibbonRecognition.Comparison.availableCols_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.availableCols_nonneg

/-- info: 'SkewRibbonRecognition.Comparison.serDer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.serDer

/-- info: 'SkewRibbonRecognition.Comparison.pulse_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.pulse_coeff

/-- info: 'SkewRibbonRecognition.Comparison.serDer_respSeries_pulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.serDer_respSeries_pulse

/-- info: 'SkewRibbonRecognition.Comparison.serDer_fixedBlock_pulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.serDer_fixedBlock_pulse

/-- info: 'SkewRibbonRecognition.Comparison.derMatrix_toeplitzSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.derMatrix_toeplitzSection

/-- info: 'SkewRibbonRecognition.Comparison.pulse_section_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.pulse_section_inv

/-- info: 'SkewRibbonRecognition.Comparison.serDer_leftRecord_pulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.serDer_leftRecord_pulse

/-- info: 'SkewRibbonRecognition.Comparison.toeplitzSection_rowRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.toeplitzSection_rowRecord

/-- info: 'SkewRibbonRecognition.Comparison.pulse_meets_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.pulse_meets_row

/-- info: 'SkewRibbonRecognition.Comparison.sum_shift_mul_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.sum_shift_mul_coeff

/-- info: 'SkewRibbonRecognition.Comparison.compress_apply_of_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.compress_apply_of_null

/-- info: 'SkewRibbonRecognition.Comparison.compress_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.compress_record

/-- info: 'SkewRibbonRecognition.Comparison.record_crossing_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.record_crossing_one

/-- info: 'SkewRibbonRecognition.Comparison.record_crossing_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.record_crossing_two
/-- info: 'SkewRibbonRecognition.Comparison.column_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.column_record
/-- info: 'SkewRibbonRecognition.Comparison.mul_inv_submatrix_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mul_inv_submatrix_of_zero
/-- info: 'SkewRibbonRecognition.Comparison.actual_rowRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_rowRecord
/-- info: 'SkewRibbonRecognition.Comparison.ev_der_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ev_der_raised
/-- info: 'SkewRibbonRecognition.Comparison.pulse_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.pulse_entry
/-- info: 'SkewRibbonRecognition.Comparison.actual_pulse_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_pulse_crossing
/-- info: 'SkewRibbonRecognition.Comparison.pulse_entry_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.pulse_entry_two
/-- info: 'SkewRibbonRecognition.Comparison.one_wave_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.one_wave_current
/-- info: 'SkewRibbonRecognition.Comparison.two_wave_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.two_wave_current
/-- info: 'SkewRibbonRecognition.Comparison.der_alphabet_pulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.der_alphabet_pulse
/-- info: 'SkewRibbonRecognition.Comparison.serDer_leftRecord_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.serDer_leftRecord_wave
/-- info: 'SkewRibbonRecognition.Comparison.met_row_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.met_row_sum
/-- info: 'SkewRibbonRecognition.Comparison.wave_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.wave_side
/-- info: 'SkewRibbonRecognition.Comparison.actual_pulse_crossing_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_pulse_crossing_two
/-- info: 'SkewRibbonRecognition.Comparison.der_aeval_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.der_aeval_eq_zero
/-- info: 'SkewRibbonRecognition.Comparison.der_gradeDiff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.der_gradeDiff_eq_zero
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_s_not_mem_betaX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_s_not_mem_betaX
/-- info: 'SkewRibbonRecognition.Comparison.mem_betaX_compose_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mem_betaX_compose_of_lt
/-- info: 'SkewRibbonRecognition.Comparison.mate_row_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mate_row_mem
/-- info: 'SkewRibbonRecognition.Comparison.wrap_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.wrap_excluded
/-- info: 'SkewRibbonRecognition.Comparison.grade_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.grade_current
/-- info: 'SkewRibbonRecognition.Comparison.grade_current_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.grade_current_der
/-- info: 'SkewRibbonRecognition.Comparison.mixed_resp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_resp_iff
/-- info: 'SkewRibbonRecognition.Comparison.actual_keyed_one_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_keyed_one_wave
/-- info: 'SkewRibbonRecognition.Comparison.actual_keyed_two_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_keyed_two_wave
/-- info: 'SkewRibbonRecognition.Comparison.first_response_of_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.first_response_of_gradient
/-- info: 'SkewRibbonRecognition.Comparison.mem_landingRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mem_landingRows
/-- info: 'SkewRibbonRecognition.Comparison.landingRows_ne_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingRows_ne_phase
/-- info: 'SkewRibbonRecognition.Comparison.landingRows_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingRows_wrap
/-- info: 'SkewRibbonRecognition.Comparison.map_coeffZ_ordinaryFP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.map_coeffZ_ordinaryFP
/-- info: 'SkewRibbonRecognition.Comparison.map_coeffZ_serDer_ordinaryFP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.map_coeffZ_serDer_ordinaryFP
/-- info: 'SkewRibbonRecognition.Comparison.landingWaveDer_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingWaveDer_P
/-- info: 'SkewRibbonRecognition.Comparison.landingWaveDer_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingWaveDer_G
/-- info: 'SkewRibbonRecognition.Comparison.landingOutDer_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingOutDer_P
/-- info: 'SkewRibbonRecognition.Comparison.landingOutDer_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingOutDer_G
/-- info: 'SkewRibbonRecognition.Comparison.landingGinv_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingGinv_mul
/-- info: 'SkewRibbonRecognition.Comparison.mvSerDer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mvSerDer
/-- info: 'SkewRibbonRecognition.Comparison.wave_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.wave_premises
/-- info: 'SkewRibbonRecognition.Comparison.base_keyed_one_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.base_keyed_one_wave
/-- info: 'SkewRibbonRecognition.Comparison.base_keyed_two_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.base_keyed_two_wave
/-- info: 'SkewRibbonRecognition.Comparison.landing_keyed_two_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landing_keyed_two_wave
/-- info: 'SkewRibbonRecognition.Comparison.landingBaseGinv_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingBaseGinv_mul
/-- info: 'SkewRibbonRecognition.Comparison.landingOutDer_baseP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingOutDer_baseP
/-- info: 'SkewRibbonRecognition.Comparison.landingOutDer_baseG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingOutDer_baseG
/-- info: 'SkewRibbonRecognition.Comparison.coeff_zero_landingBaseG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coeff_zero_landingBaseG
/-- info: 'SkewRibbonRecognition.Comparison.landingX_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingX_ne_zero
/-- info: 'SkewRibbonRecognition.Comparison.landingBaseAlphabet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingBaseAlphabet_eq
/-- info: 'SkewRibbonRecognition.Comparison.algebraicIndependent_coordElt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.algebraicIndependent_coordElt
/-- info: 'SkewRibbonRecognition.Comparison.coordMap_coordElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coordMap_coordElt
/-- info: 'SkewRibbonRecognition.Comparison.algebraicIndependent_coordElt_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.algebraicIndependent_coordElt_compl
/-- info: 'SkewRibbonRecognition.Comparison.ev_der_raised_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ev_der_raised_den
/-- info: 'SkewRibbonRecognition.Comparison.den_pulse_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.den_pulse_entry
/-- info: 'SkewRibbonRecognition.Comparison.mul_inv_apply_eq_zero_of_not' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mul_inv_apply_eq_zero_of_not
/-- info: 'SkewRibbonRecognition.Comparison.leftRecord_coeff_zero_of_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.leftRecord_coeff_zero_of_high
/-- info: 'SkewRibbonRecognition.Comparison.actual_omitted_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_omitted_residual
/-- info: 'SkewRibbonRecognition.Comparison.actual_den_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_den_crossing
/-- info: 'SkewRibbonRecognition.Comparison.landingNeutralP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingNeutralP
/-- info: 'SkewRibbonRecognition.Comparison.landingBaseP_eq_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingBaseP_eq_neutral
/-- info: 'SkewRibbonRecognition.Comparison.landingOutDer_neutralP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingOutDer_neutralP
/-- info: 'SkewRibbonRecognition.Comparison.landingNeutral_alphabet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landingNeutral_alphabet_eq
/-- info: 'SkewRibbonRecognition.Comparison.coeff_landingNeutralP_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coeff_landingNeutralP_eq_zero
/-- info: 'SkewRibbonRecognition.Comparison.coeff_landingBaseG_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coeff_landingBaseG_eq_zero
/-- info: 'SkewRibbonRecognition.Comparison.coeff_landingBaseG_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coeff_landingBaseG_self
/-- info: 'SkewRibbonRecognition.Comparison.neutral_hcoarse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.neutral_hcoarse
/-- info: 'SkewRibbonRecognition.Comparison.neutral_hnull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.neutral_hnull
/-- info: 'SkewRibbonRecognition.Comparison.neutral_hoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.neutral_hoff
/-- info: 'SkewRibbonRecognition.Comparison.neutral_hY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.neutral_hY
/-- info: 'SkewRibbonRecognition.Comparison.neutral_hneutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.neutral_hneutral
/-- info: 'SkewRibbonRecognition.Comparison.neutral_keyed_two_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.neutral_keyed_two_wave
/-- info: 'SkewRibbonRecognition.Comparison.finer_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.finer_period
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_row_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_row_mate
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_col_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_col_mate
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_rt_not_mem_betaY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_rt_not_mem_betaY
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_list_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_list_flags
/-- info: 'SkewRibbonRecognition.Comparison.coordMap_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coordMap_algebraMap
/-- info: 'SkewRibbonRecognition.Comparison.pderiv_rename_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.pderiv_rename_compl
/-- info: 'SkewRibbonRecognition.Comparison.partialField_coordMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.partialField_coordMap
/-- info: 'SkewRibbonRecognition.Comparison.partialField_coordMap_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.partialField_coordMap_compl
/-- info: 'SkewRibbonRecognition.Comparison.fineEmb_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fineEmb_injective
/-- info: 'SkewRibbonRecognition.Comparison.mem_range_fineEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mem_range_fineEmb
/-- info: 'SkewRibbonRecognition.Comparison.fineMap_coordElt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fineMap_coordElt
/-- info: 'SkewRibbonRecognition.Comparison.returned_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.returned_independent
/-- info: 'SkewRibbonRecognition.Comparison.fineMap_neutralP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fineMap_neutralP
/-- info: 'SkewRibbonRecognition.Comparison.fineMap_baseG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fineMap_baseG
/-- info: 'SkewRibbonRecognition.Comparison.coeff_zero_fineBaseG_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.coeff_zero_fineBaseG_ne_zero
/-- info: 'SkewRibbonRecognition.Comparison.map_inv_of_constantCoeff_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.map_inv_of_constantCoeff_ne_zero
/-- info: 'SkewRibbonRecognition.Comparison.map_fineH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.map_fineH
/-- info: 'SkewRibbonRecognition.Comparison.isUnit_fine_fixedBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.isUnit_fine_fixedBlock
/-- info: 'SkewRibbonRecognition.Comparison.fine_coeffZ_ordinaryFP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fine_coeffZ_ordinaryFP
/-- info: 'SkewRibbonRecognition.Comparison.fine_der_coeffZ_ordinaryFP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fine_der_coeffZ_ordinaryFP
/-- info: 'SkewRibbonRecognition.Comparison.returned_der_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.returned_der_fine
/-- info: 'SkewRibbonRecognition.Comparison.base_keyed_den_one_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.base_keyed_den_one_wave
/-- info: 'SkewRibbonRecognition.Comparison.actual_keyed_den_one_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_keyed_den_one_wave
/-- info: 'SkewRibbonRecognition.Comparison.map_coeffZ_ordinaryFG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.map_coeffZ_ordinaryFG
/-- info: 'SkewRibbonRecognition.Comparison.pulse_entry_two_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.pulse_entry_two_gen
/-- info: 'SkewRibbonRecognition.Comparison.actual_pulse_crossing_two_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_pulse_crossing_two_kind
/-- info: 'SkewRibbonRecognition.Comparison.actual_keyed_two_wave_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.actual_keyed_two_wave_kind
/-- info: 'SkewRibbonRecognition.Comparison.base_keyed_two_wave_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.base_keyed_two_wave_kind
/-- info: 'SkewRibbonRecognition.Comparison.map_coeffZ_serDer_kindF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.map_coeffZ_serDer_kindF
/-- info: 'SkewRibbonRecognition.Comparison.landing_hraise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landing_hraise
/-- info: 'SkewRibbonRecognition.Comparison.colVal_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.colVal_injective
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_counts
/-- info: 'SkewRibbonRecognition.Comparison.det_listing_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.det_listing_ne_zero
/-- info: 'SkewRibbonRecognition.Comparison.det_ne_zero_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.det_ne_zero_of_blocks
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_solution
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_point
/-- info: 'SkewRibbonRecognition.Comparison.neutral_jt_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.neutral_jt_det_ne_zero
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_fixed_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_fixed_units
/-- info: 'SkewRibbonRecognition.Comparison.kind_wave_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.kind_wave_premises
/-- info: 'SkewRibbonRecognition.Comparison.base_keyed_one_wave_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.base_keyed_one_wave_kind
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_flags_of_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.ordinary_flags_of_lists
/-- info: 'SkewRibbonRecognition.Comparison.outIn_kindInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.outIn_kindInput
/-- info: 'SkewRibbonRecognition.Comparison.fine_coeffZ_kindF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fine_coeffZ_kindF
/-- info: 'SkewRibbonRecognition.Comparison.fine_der_coeffZ_kindF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.fine_der_coeffZ_kindF
/-- info: 'SkewRibbonRecognition.Comparison.landing_one_wave_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landing_one_wave_fine
/-- info: 'SkewRibbonRecognition.Comparison.landing_two_wave_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landing_two_wave_fine
/-- info: 'SkewRibbonRecognition.Comparison.sum_reindex_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.sum_reindex_box
/-- info: 'SkewRibbonRecognition.Comparison.outDer_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.outDer_coord
/-- info: 'SkewRibbonRecognition.Comparison.landing_finite_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.landing_finite_block
