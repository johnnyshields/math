/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.BaseSpecH
import SkewRibbonRecognition.Cofaces.BlockInvMem
import SkewRibbonRecognition.Cofaces.ChartBaseOrdH
import SkewRibbonRecognition.Cofaces.ChartLettersOrdH
import SkewRibbonRecognition.Cofaces.ChartTransferOrdH
import SkewRibbonRecognition.Cofaces.CofaceNumerator
import SkewRibbonRecognition.Cofaces.ColumnMove
import SkewRibbonRecognition.Cofaces.FixedSolutionOrdH
import SkewRibbonRecognition.Cofaces.FixedSystemOrdH
import SkewRibbonRecognition.Cofaces.JtSplitMem
import SkewRibbonRecognition.Cofaces.LambdaPointOrdH
import SkewRibbonRecognition.Cofaces.LandingBasePointH
import SkewRibbonRecognition.Cofaces.LandingF1OrdH
import SkewRibbonRecognition.Cofaces.LandingFirstOrdH
import SkewRibbonRecognition.Cofaces.LandingLeftRow1
import SkewRibbonRecognition.Cofaces.LandingLeftRow2
import SkewRibbonRecognition.Cofaces.LandingLeftRow3
import SkewRibbonRecognition.Cofaces.LandingLeftRow5
import SkewRibbonRecognition.Cofaces.LandingThetaOrdH
import SkewRibbonRecognition.Cofaces.LeftRecordUnique
import SkewRibbonRecognition.Cofaces.LeftRowAlg
import SkewRibbonRecognition.Cofaces.NativeCohInv
import SkewRibbonRecognition.Cofaces.NativeStructure
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.OrdinaryClockH
import SkewRibbonRecognition.Cofaces.OrdinaryDBoard
import SkewRibbonRecognition.Cofaces.OrdinaryDBoardH
import SkewRibbonRecognition.Cofaces.OrdinaryEBoardH
import SkewRibbonRecognition.Cofaces.OrdinaryF1AgreeH
import SkewRibbonRecognition.Cofaces.OrdinaryF1RationalGH
import SkewRibbonRecognition.Cofaces.OrdinaryF1RationalH
import SkewRibbonRecognition.Cofaces.OrdinaryF1ValueGH
import SkewRibbonRecognition.Cofaces.OrdinaryF1ValueH
import SkewRibbonRecognition.Cofaces.OrdinaryHeights
import SkewRibbonRecognition.Cofaces.OrdinaryHiCount
import SkewRibbonRecognition.Cofaces.OrdinaryHiCountH
import SkewRibbonRecognition.Cofaces.OrdinaryHighRow
import SkewRibbonRecognition.Cofaces.OrdinaryLeftOrderZero
import SkewRibbonRecognition.Cofaces.OrdinaryLowCountH
import SkewRibbonRecognition.Cofaces.OrdinaryPairNormalizerEq
import SkewRibbonRecognition.Cofaces.OrdinarySplitAtH
import SkewRibbonRecognition.Cofaces.OrdinarySplitH
import SkewRibbonRecognition.Cofaces.OrdinarySwapMinor
import SkewRibbonRecognition.Cofaces.RowPotentialCutoffs
import SkewRibbonRecognition.Cofaces.RowRecordBlockH
import SkewRibbonRecognition.Cofaces.RowRecordGenH

/-!
# Axiom footprint: the headline declarations of the Cofaces modules

Each documented theorem (or the last theorem of a module with no documented one) must
depend on no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

/-- info: 'SkewRibbonRecognition.mulVec_inv_ne_zero_of_specH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mulVec_inv_ne_zero_of_specH
/-- info: 'SkewRibbonRecognition.base_specH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.base_specH
/-- info: 'SkewRibbonRecognition.matrix_inv_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.matrix_inv_mem
/-- info: 'SkewRibbonRecognition.inv_entry_mem_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.inv_entry_mem_of_block
/-- info: 'SkewRibbonRecognition.chartBase_leftRecord_privateH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.chartBase_leftRecord_privateH
/-- info: 'SkewRibbonRecognition.ordinary_chart_specializationH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_chart_specializationH
/-- info: 'SkewRibbonRecognition.chart_local_hypsH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.chart_local_hypsH
/-- info: 'SkewRibbonRecognition.chart_leftRecord_privateH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.chart_leftRecord_privateH
/-- info: 'SkewRibbonRecognition.det_bordered_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.det_bordered_sorted
/-- info: 'SkewRibbonRecognition.det_updateCol_zeroCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.det_updateCol_zeroCol
/-- info: 'SkewRibbonRecognition.fixed_solution_ordH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.fixed_solution_ordH
/-- info: 'SkewRibbonRecognition.fixed_countsAH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.fixed_countsAH
/-- info: 'SkewRibbonRecognition.det_jtG_mem_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.det_jtG_mem_of_split
/-- info: 'SkewRibbonRecognition.lambda_point_ordH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.lambda_point_ordH
/-- info: 'SkewRibbonRecognition.coeff_chartWavesP_leH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coeff_chartWavesP_leH
/-- info: 'SkewRibbonRecognition.lambda_point_baseH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.lambda_point_baseH
/-- info: 'SkewRibbonRecognition.landingF₁_inl_ordinaryH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.landingF₁_inl_ordinaryH
/-- info: 'SkewRibbonRecognition.rotate_boundsH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.rotate_boundsH
/-- info: 'SkewRibbonRecognition.base_blockZero_det_ne_zeroH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.base_blockZero_det_ne_zeroH
/-- info: 'SkewRibbonRecognition.base_rotate_det_ne_zeroH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.base_rotate_det_ne_zeroH
/-- info: 'SkewRibbonRecognition.base_cfK_ne_zeroH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.base_cfK_ne_zeroH
/-- info: 'SkewRibbonRecognition.landingF₁_privateH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.landingF₁_privateH
/-- info: 'SkewRibbonRecognition.native_det_coh_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.native_det_coh_ne_zero
/-- info: 'SkewRibbonRecognition.native_top_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.native_top_row
/-- info: 'SkewRibbonRecognition.native_eta_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.native_eta_ne_zero
/-- info: 'SkewRibbonRecognition.jtG_h_inv_private_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.jtG_h_inv_private_zero
/-- info: 'SkewRibbonRecognition.leftRow_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.leftRow_high
/-- info: 'SkewRibbonRecognition.leftRow_eq_zero_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.leftRow_eq_zero_of_not_mem
/-- info: 'SkewRibbonRecognition.sum_betaX_leftRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.sum_betaX_leftRow
/-- info: 'SkewRibbonRecognition.leftRow_top_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.leftRow_top_mem
/-- info: 'SkewRibbonRecognition.landing_listingsH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.landing_listingsH
/-- info: 'SkewRibbonRecognition.landingF₁_inr_closedH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.landingF₁_inr_closedH
/-- info: 'SkewRibbonRecognition.landingF₁_inl_absent_waveH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.landingF₁_inl_absent_waveH
/-- info: 'SkewRibbonRecognition.Comparison.leftRecord_eq_of_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.leftRecord_eq_of_relation
/-- info: 'SkewRibbonRecognition.Comparison.coeff_leftRecord_eq_of_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.coeff_leftRecord_eq_of_relation
/-- info: 'SkewRibbonRecognition.ell_zero_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ell_zero_rel
/-- info: 'SkewRibbonRecognition.ell_one_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ell_one_rel
/-- info: 'SkewRibbonRecognition.jtG_cohH_inv_ne_zero_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.jtG_cohH_inv_ne_zero_of_counts
/-- info: 'SkewRibbonRecognition.native_minor_counts_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.native_minor_counts_top
/-- info: 'SkewRibbonRecognition.native_coh_zero_order_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.native_coh_zero_order_ne_zero
/-- info: 'SkewRibbonRecognition.native_mark_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.native_mark_count
/-- info: 'SkewRibbonRecognition.ordinary_phasesH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_phasesH
/-- info: 'SkewRibbonRecognition.ordinary_slotsH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_slotsH
/-- info: 'SkewRibbonRecognition.phase_s_notMem_betaXH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.phase_s_notMem_betaXH
/-- info: 'SkewRibbonRecognition.rowSucc_mem_betaXH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.rowSucc_mem_betaXH
/-- info: 'SkewRibbonRecognition.ordinary_t_memH'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_t_memH'
/-- info: 'SkewRibbonRecognition.ordinary_D_factorH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_D_factorH
/-- info: 'SkewRibbonRecognition.ordinary_R1_clockH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_R1_clockH
/-- info: 'SkewRibbonRecognition.ordinary_priv_interlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_priv_interlace
/-- info: 'SkewRibbonRecognition.ordinary_Pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_Pi
/-- info: 'SkewRibbonRecognition.ordinary_S_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_S_top
/-- info: 'SkewRibbonRecognition.ordinary_priv_interlaceH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_priv_interlaceH
/-- info: 'SkewRibbonRecognition.ordinary_PiH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_PiH
/-- info: 'SkewRibbonRecognition.ordinary_S_topH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_S_topH
/-- info: 'SkewRibbonRecognition.ordinary_E_ne_zeroH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_E_ne_zeroH
/-- info: 'SkewRibbonRecognition.ordinary_E_memH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_E_memH
/-- info: 'SkewRibbonRecognition.ordinaryValue_outside_freeH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinaryValue_outside_freeH
/-- info: 'SkewRibbonRecognition.ordinaryValue_eq_of_agreeH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinaryValue_eq_of_agreeH
/-- info: 'SkewRibbonRecognition.ordinaryValueG_rationalH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinaryValueG_rationalH
/-- info: 'SkewRibbonRecognition.ordinaryValue_rationalH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinaryValue_rationalH
/-- info: 'SkewRibbonRecognition.landingF₁_inr_ordinary_evalH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.landingF₁_inr_ordinary_evalH
/-- info: 'SkewRibbonRecognition.cfR_mapH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.cfR_mapH
/-- info: 'SkewRibbonRecognition.landingF₁_inl_ordinary_evalH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.landingF₁_inl_ordinary_evalH
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_word_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinary_word_step
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_hwd_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinary_hwd_shift
/-- info: 'SkewRibbonRecognition.Comparison.ordinary_hwd_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinary_hwd_ge_two
/-- info: 'SkewRibbonRecognition.fixedA_hi_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.fixedA_hi_count
/-- info: 'SkewRibbonRecognition.fixedA_hi_countH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.fixedA_hi_countH
/-- info: 'SkewRibbonRecognition.Comparison.vecMul_inv_apply_eq_det_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.vecMul_inv_apply_eq_det_div
/-- info: 'SkewRibbonRecognition.Comparison.coeff_zero_leftRecord_eq_det_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.coeff_zero_leftRecord_eq_det_div
/-- info: 'SkewRibbonRecognition.Comparison.isUnit_fixedBlock_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.isUnit_fixedBlock_det
/-- info: 'SkewRibbonRecognition.Comparison.coeff_zero_leftRecord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.coeff_zero_leftRecord_ne_zero
/-- info: 'SkewRibbonRecognition.Comparison.leftRecord_order_zero_val_of_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.leftRecord_order_zero_val_of_flags
/-- info: 'SkewRibbonRecognition.fixedA_low_countH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.fixedA_low_countH
/-- info: 'SkewRibbonRecognition.normalizers_eq_of_cofactorEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.normalizers_eq_of_cofactorEq
/-- info: 'SkewRibbonRecognition.ordinary_split_atH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_split_atH
/-- info: 'SkewRibbonRecognition.ordinary_splitH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_splitH
/-- info: 'SkewRibbonRecognition.ordinary_cf_headH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_cf_headH
/-- info: 'SkewRibbonRecognition.ordinary_swap_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_swap_counts
/-- info: 'SkewRibbonRecognition.ordinary_swap_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_swap_det_ne_zero
/-- info: 'SkewRibbonRecognition.ordinary_native_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_native_tail
/-- info: 'SkewRibbonRecognition.ordinary_swap_counts_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_swap_counts_full
/-- info: 'SkewRibbonRecognition.ordinary_native_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_native_counts
/-- info: 'SkewRibbonRecognition.ordinary_zero_order_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_zero_order_ne_zero
/-- info: 'SkewRibbonRecognition.Cofaces.cutoff_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Cofaces.cutoff_solve
/-- info: 'SkewRibbonRecognition.Cofaces.cutoff_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Cofaces.cutoff_values
/-- info: 'SkewRibbonRecognition.ordinary_threshold_countsH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_threshold_countsH
/-- info: 'SkewRibbonRecognition.ordinary_blockZero_det_ne_zeroH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_blockZero_det_ne_zeroH
/-- info: 'SkewRibbonRecognition.leftRecord_private_ordinaryH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.leftRecord_private_ordinaryH
/-- info: 'SkewRibbonRecognition.ordinary_blockZero_det_ne_zero_genH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_blockZero_det_ne_zero_genH
/-- info: 'SkewRibbonRecognition.leftRecord_private_ordinary_genH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.leftRecord_private_ordinary_genH
/-- info: 'SkewRibbonRecognition.leftRecord_private_ordinary_detH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.leftRecord_private_ordinary_detH
