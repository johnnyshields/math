/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Clock.SelfLimitEx
import SkewRibbonPeriod.Coincident.Clock.SpliceCore
import SkewRibbonPeriod.Coincident.Clock.SpliceHeights
import SkewRibbonPeriod.Coincident.Clock.SpliceFeas
import SkewRibbonPeriod.Coincident.Clock.SpliceUnits
import SkewRibbonPeriod.Coincident.Clock.PrivateHeights
import SkewRibbonPeriod.Coincident.Clock.PrivateNormalized
import SkewRibbonPeriod.Coincident.Clock.PrivateProof
import SkewRibbonPeriod.Coincident.Clock.Frame
import SkewRibbonPeriod.Coincident.Clock.Spec
import SkewRibbonPeriod.Coincident.Clock.BandAlg
import SkewRibbonPeriod.Coincident.Clock.Feas
import SkewRibbonPeriod.Coincident.Clock.Blocks
import SkewRibbonPeriod.Coincident.Clock.Affine
import SkewRibbonPeriod.Coincident.Clock.Port
import SkewRibbonPeriod.Coincident.Clock.MarkedUnit
import SkewRibbonPeriod.Coincident.Clock.PrivateUnit
import SkewRibbonPeriod.Coincident.Clock.Eps
import SkewRibbonPeriod.Coincident.Clock.Denominator
import SkewRibbonPeriod.Coincident.Clock.Slots
import SkewRibbonPeriod.Coincident.Clock.TopFeas
import SkewRibbonPeriod.Coincident.Clock.TopUnit
import SkewRibbonPeriod.Coincident.Clock.Residue
import SkewRibbonPeriod.Coincident.Clock.ScaledEx
import SkewRibbonPeriod.Coincident.Clock.Literal
import SkewRibbonPeriod.Coincident.Clock.SlotLiteral
import SkewRibbonPeriod.Coincident.Clock.SlotsLiteral
import SkewRibbonPeriod.Coincident.Clock.Synchronization
import SkewRibbonPeriod.Coincident.Clock.Splice
import SkewRibbonPeriod.Coincident.Clock.SpliceCramer
import SkewRibbonPeriod.Coincident.Clock.SpliceBoard
import SkewRibbonPeriod.Coincident.Clock.SpliceMatch

/-! Axiom footprint of the clock-synchronization groundwork. -/

/-- info: 'SkewRibbonPeriod.reader_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reader_frame

/-- info: 'SkewRibbonPeriod.det_ne_zero_of_sdet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_ne_zero_of_sdet

/-- info: 'SkewRibbonPeriod.det_aeval_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_aeval_ne_zero

/-- info: 'SkewRibbonPeriod.common_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.common_cofactor

/-- info: 'SkewRibbonPeriod.caprow_feas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.caprow_feas

/-- info: 'SkewRibbonPeriod.capcol_feas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capcol_feas

/-- info: 'SkewRibbonPeriod.det_blockMat_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_blockMat_affine

/-- info: 'SkewRibbonPeriod.adj_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.adj_ne_zero

/-- info: 'SkewRibbonPeriod.capRow_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capRow_det_ne_zero

/-- info: 'SkewRibbonPeriod.capCol_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capCol_det_ne_zero

/-- info: 'SkewRibbonPeriod.eps_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eps_trans

/-- info: 'SkewRibbonPeriod.port_res_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.port_res_eps

/-- info: 'SkewRibbonPeriod.capR_res_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capR_res_ne

/-- info: 'SkewRibbonPeriod.capL_res_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capL_res_ne

/-- info: 'SkewRibbonPeriod.hden_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hden_ne

/-- info: 'SkewRibbonPeriod.band_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.band_sums

/-- info: 'SkewRibbonPeriod.marked_det_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.marked_det_ne

/-- info: 'SkewRibbonPeriod.private_det_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.private_det_ne

/-- info: 'SkewRibbonPeriod.chartMatV_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chartMatV_physical

/-- info: 'SkewRibbonPeriod.det_stairBorder_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_stairBorder_ne

/-- info: 'SkewRibbonPeriod.eval_topPoly_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eval_topPoly_band

/-- info: 'SkewRibbonPeriod.feas_private_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.feas_private_window

/-- info: 'SkewRibbonPeriod.det_split_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_split_exposed

/-- info: 'SkewRibbonPeriod.marked_block_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.marked_block_chart

/-- info: 'SkewRibbonPeriod.top_unit_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.top_unit_family

/-- info: 'SkewRibbonPeriod.edge_sum_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.edge_sum_of_trace

/-- info: 'SkewRibbonPeriod.graph_literal_scaled_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.graph_literal_scaled_ex

/-- info: 'SkewRibbonPeriod.band_standing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.band_standing

/-- info: 'SkewRibbonPeriod.ind_diff_internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ind_diff_internal

/-- info: 'SkewRibbonPeriod.band_contactData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.band_contactData

/-- info: 'SkewRibbonPeriod.reader_hd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reader_hd

/-- info: 'SkewRibbonPeriod.reader_band_per' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reader_band_per

/-- info: 'SkewRibbonPeriod.reader_hper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reader_hper

/-- info: 'SkewRibbonPeriod.self_kernel_phys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.self_kernel_phys

/-- info: 'SkewRibbonPeriod.marked_slots_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.marked_slots_literal

/-- info: 'SkewRibbonPeriod.windows_eq_of_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.windows_eq_of_slots

/-- info: 'SkewRibbonPeriod.clockSynchronization_of_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockSynchronization_of_private

/-- info: 'SkewRibbonPeriod.wSum_eq_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wSum_eq_double

/-- info: 'SkewRibbonPeriod.wSum_eq_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wSum_eq_pairing

/-- info: 'SkewRibbonPeriod.clockSum_eq_neg_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockSum_eq_neg_balanced

/-- info: 'SkewRibbonPeriod.hallSum_eq_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallSum_eq_pairing

/-- info: 'SkewRibbonPeriod.wSum_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wSum_smul

/-- info: 'SkewRibbonPeriod.wSum_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wSum_comp

/-- info: 'SkewRibbonPeriod.wSum_eq_zero_of_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wSum_eq_zero_of_der

/-- info: 'SkewRibbonPeriod.wSum_hSeries_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wSum_hSeries_eq_zero

/-- info: 'SkewRibbonPeriod.clock_wSum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clock_wSum_eq_zero

/-- info: 'SkewRibbonPeriod.hall_wSum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hall_wSum_eq_zero

/-- info: 'SkewRibbonPeriod.lV_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lV_mul_det

/-- info: 'SkewRibbonPeriod.lU_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lU_mul_det

/-- info: 'SkewRibbonPeriod.Lh_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Lh_ne_zero

/-- info: 'SkewRibbonPeriod.Rh_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Rh_ne_zero

/-- info: 'SkewRibbonPeriod.restR_row_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.restR_row_g

/-- info: 'SkewRibbonPeriod.restL_col_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.restL_col_g

/-- info: 'SkewRibbonPeriod.balanced_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.balanced_scale

/-- info: 'SkewRibbonPeriod.pairing_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pairing_scale

/-- info: 'SkewRibbonPeriod.splice_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.splice_contact


/-- info: 'SkewRibbonPeriod.Contacts.contact_self_limit_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.contact_self_limit_ex

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.currentSeries_coeff_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.currentSeries_coeff_zero

/-- info: 'SkewRibbonPeriod.mem_rowsEg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_rowsEg

/-- info: 'SkewRibbonPeriod.mem_colsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_colsE

/-- info: 'SkewRibbonPeriod.mem_rowsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_rowsF

/-- info: 'SkewRibbonPeriod.mem_rowsF'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_rowsF'

/-- info: 'SkewRibbonPeriod.mem_colsFg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_colsFg

/-- info: 'SkewRibbonPeriod.mem_colsFg'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_colsFg'

/-- info: 'SkewRibbonPeriod.pos_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pos_inj

/-- info: 'SkewRibbonPeriod.cast_shift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cast_shift

/-- info: 'SkewRibbonPeriod.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.outside

/-- info: 'SkewRibbonPeriod.marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.marked

/-- info: 'SkewRibbonPeriod.private_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.private_pos

/-- info: 'SkewRibbonPeriod.decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.decompose

/-- info: 'SkewRibbonPeriod.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pointwise

/-- info: 'SkewRibbonPeriod.core_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_eq

/-- info: 'SkewRibbonPeriod.diff_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.diff_units

/-- info: 'SkewRibbonPeriod.cnt_sdiff_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cnt_sdiff_sub

/-- info: 'SkewRibbonPeriod.cnt_filter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cnt_filter_le

/-- info: 'SkewRibbonPeriod.cnt_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cnt_eq_card

/-- info: 'SkewRibbonPeriod.window_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_rows

/-- info: 'SkewRibbonPeriod.window_cols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_cols

/-- info: 'SkewRibbonPeriod.core_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_heights

/-- info: 'SkewRibbonPeriod.feas_erase_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.feas_erase_row

/-- info: 'SkewRibbonPeriod.feas_erase_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.feas_erase_col

/-- info: 'SkewRibbonPeriod.balanced_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.balanced_shift

/-- info: 'SkewRibbonPeriod.disjoint_inter_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.disjoint_inter_symm

/-- info: 'SkewRibbonPeriod.units_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.units_eq

/-- info: 'SkewRibbonPeriod.hgt_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hgt_shift

/-- info: 'SkewRibbonPeriod.priv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.priv_iff

/-- info: 'SkewRibbonPeriod.ClockEquation.normalized_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ClockEquation.normalized_profile

/-- info: 'SkewRibbonPeriod.cnt_image_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cnt_image_eq

/-- info: 'SkewRibbonPeriod.reader_hsing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reader_hsing

/-- info: 'SkewRibbonPeriod.mem_allRows_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_allRows_nat

/-- info: 'SkewRibbonPeriod.mem_allCols_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_allCols_nat

/-- info: 'SkewRibbonPeriod.reader_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reader_parent

/-- info: 'SkewRibbonPeriod.privateSync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.privateSync

/-- info: 'SkewRibbonPeriod.clockSynchronization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockSynchronization
