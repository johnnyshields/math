/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.Lift.FlatCorner
import SkewRibbonPeriod.Aligned.Lift.Lists
import SkewRibbonPeriod.Aligned.Lift.Blocks
import SkewRibbonPeriod.Aligned.Lift.ChainSetup
import SkewRibbonPeriod.Aligned.Lift.NumeratorAligned
import SkewRibbonPeriod.Aligned.Lift.NumeratorData
import SkewRibbonPeriod.Aligned.Lift.NumeratorHeights
import SkewRibbonPeriod.Aligned.Lift.BlockUnit
import SkewRibbonPeriod.Aligned.Lift.BlockCuts
import SkewRibbonPeriod.Aligned.Lift.BlockProfileData
import SkewRibbonPeriod.Aligned.Lift.NumeratorCounts
import SkewRibbonPeriod.Aligned.Lift.NumeratorLevels
import SkewRibbonPeriod.Aligned.Lift.NumeratorCuts
import SkewRibbonPeriod.Aligned.Lift.EndNumeratorCuts
import SkewRibbonPeriod.Aligned.Lift.NumeratorKappa
import SkewRibbonPeriod.Aligned.Lift.NoncellEndWindows
import SkewRibbonPeriod.Aligned.Lift.WindowLists
import SkewRibbonPeriod.Aligned.Lift.RowProbeWindows

/-!
# Exact axiom footprint guards for the noncell lift bricks
-/

/-- info: 'SkewRibbonPeriod.fine_not_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.fine_not_line

/-- info: 'SkewRibbonPeriod.fine_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.fine_factor

/-- info: 'SkewRibbonPeriod.Dlt_cellSchur_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Dlt_cellSchur_compose

/-- info: 'SkewRibbonPeriod.Dlt_of_mem_fiberClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Dlt_of_mem_fiberClass

/-- info: 'SkewRibbonPeriod.Dlt_of_isChartOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Dlt_of_isChartOf

/-- info: 'SkewRibbonPeriod.height_pos_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.height_pos_of_profile

/-- info: 'SkewRibbonPeriod.exists_profile_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.exists_profile_of_height

/-- info: 'SkewRibbonPeriod.exists_connected_of_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.exists_connected_of_lists

/-- info: 'SkewRibbonPeriod.Chain.win_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Chain.win_split

/-- info: 'SkewRibbonPeriod.properWin_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.properWin_split

/-- info: 'SkewRibbonPeriod.exists_blockList_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.exists_blockList_window

/-- info: 'SkewRibbonPeriod.exists_blockList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.exists_blockList

/-- info: 'SkewRibbonPeriod.properWin_eq_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.properWin_eq_interior

/-- info: 'SkewRibbonPeriod.interior_compose_eq_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.interior_compose_eq_pderiv

/-- info: 'SkewRibbonPeriod.Dlt_pderiv_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Dlt_pderiv_compose

/-- info: 'SkewRibbonPeriod.Dlt_interior_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Dlt_interior_compose

/-- info: 'SkewRibbonPeriod.Chain.win_moved_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Chain.win_moved_corner

/-- info: 'SkewRibbonPeriod.minor_mem_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.minor_mem_supported

/-- info: 'SkewRibbonPeriod.block_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.block_profile

/-- info: 'SkewRibbonPeriod.block_last_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.block_last_lt

/-- info: 'SkewRibbonPeriod.block_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.block_assoc

/-- info: 'SkewRibbonPeriod.not_dvd_minor_of_dvd_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.not_dvd_minor_of_dvd_schur

/-- info: 'SkewRibbonPeriod.not_dvd_block_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.not_dvd_block_corner

/-- info: 'SkewRibbonPeriod.topVar_eq_of_associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.topVar_eq_of_associated

/-- info: 'SkewRibbonPeriod.topVar_compose_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.topVar_compose_eq

/-- info: 'SkewRibbonPeriod.Dlt_block_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Dlt_block_corner

/-- info: 'SkewRibbonPeriod.corner_compose_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.corner_compose_eq

/-- info: 'SkewRibbonPeriod.dvd_properWin_of_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.dvd_properWin_of_component

/-- info: 'SkewRibbonPeriod.span_component_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.span_component_lt

/-- info: 'SkewRibbonPeriod.chain_links_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.chain_links_flat

/-- info: 'SkewRibbonPeriod.chain_links_flat_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.chain_links_flat_all

/-- info: 'SkewRibbonPeriod.aligned_of_flat_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.aligned_of_flat_mod

/-- info: 'SkewRibbonPeriod.profile_numerator_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.profile_numerator_aligned

/-- info: 'SkewRibbonPeriod.chain_numerator_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.chain_numerator_aligned

/-- info: 'SkewRibbonPeriod.not_dvd_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.not_dvd_reg

/-- info: 'SkewRibbonPeriod.betaDet_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.betaDet_skip

/-- info: 'SkewRibbonPeriod.corner_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.corner_first

/-- info: 'SkewRibbonPeriod.corner_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.corner_mid

/-- info: 'SkewRibbonPeriod.corner_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.corner_last

/-- info: 'SkewRibbonPeriod.numerators_after_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.numerators_after_prime

/-- info: 'SkewRibbonPeriod.chain_numerators_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.chain_numerators_prime

/-- info: 'SkewRibbonPeriod.pivot_span_mem_vars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pivot_span_mem_vars

/-- info: 'SkewRibbonPeriod.pderiv_top_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pderiv_top_prime

/-- info: 'SkewRibbonPeriod.chain_numerators_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.chain_numerators_data

/-- info: 'SkewRibbonPeriod.card_filter_image_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.card_filter_image_fin

/-- info: 'SkewRibbonPeriod.height_skip_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.height_skip_profile

/-- info: 'SkewRibbonPeriod.eq_of_associated_of_leadC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.eq_of_associated_of_leadC

/-- info: 'SkewRibbonPeriod.leadC_profile_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.leadC_profile_schur

/-- info: 'SkewRibbonPeriod.block_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.block_schur_eq

/-- info: 'SkewRibbonPeriod.profile_cuts_of_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.profile_cuts_of_schur_eq

/-- info: 'SkewRibbonPeriod.block_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.block_data

/-- info: 'SkewRibbonPeriod.block_cuts_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.block_cuts_count

/-- info: 'SkewRibbonPeriod.mem_image_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.mem_image_skip

/-- info: 'SkewRibbonPeriod.height_skip_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.height_skip_count

/-- info: 'SkewRibbonPeriod.xN_lt_zN_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.xN_lt_zN_of_sep

/-- info: 'SkewRibbonPeriod.labelCount_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.labelCount_congr

/-- info: 'SkewRibbonPeriod.labelCount_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.labelCount_union

/-- info: 'SkewRibbonPeriod.labelCount_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.labelCount_above

/-- info: 'SkewRibbonPeriod.labelCount_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.labelCount_below

/-- info: 'SkewRibbonPeriod.parent_height_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.parent_height_count

/-- info: 'SkewRibbonPeriod.labelCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.labelCount_lower

/-- info: 'SkewRibbonPeriod.labelCount_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.labelCount_upper

/-- info: 'SkewRibbonPeriod.block_label_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.block_label_ge

/-- info: 'SkewRibbonPeriod.mid_numerator_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.mid_numerator_cuts

/-- info: 'SkewRibbonPeriod.first_numerator_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.first_numerator_cuts

/-- info: 'SkewRibbonPeriod.last_numerator_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.last_numerator_cuts

/-- info: 'SkewRibbonPeriod.numerator_kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.numerator_kappa

/-- info: 'SkewRibbonPeriod.numerator_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.numerator_band

/-- info: 'SkewRibbonPeriod.pderiv_top_eq_zero_of_corner_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pderiv_top_eq_zero_of_corner_low

/-- info: 'SkewRibbonPeriod.first_corner_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.first_corner_low

/-- info: 'SkewRibbonPeriod.mid_corner_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.mid_corner_low

/-- info: 'SkewRibbonPeriod.last_corner_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.last_corner_low

/-- info: 'SkewRibbonPeriod.srcR_truncEq_common_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.srcR_truncEq_common_suffix

/-- info: 'SkewRibbonPeriod.srcL_truncEq_common_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.srcL_truncEq_common_prefix

/-- info: 'SkewRibbonPeriod.winR_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.winR_facts

/-- info: 'SkewRibbonPeriod.winL_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.winL_facts

/-- info: 'SkewRibbonPeriod.cutIdx_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.cutIdx_iff

/-- info: 'SkewRibbonPeriod.first_lowC_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.first_lowC_split

/-- info: 'SkewRibbonPeriod.first_upC_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.first_upC_split

/-- info: 'SkewRibbonPeriod.mid_lowC_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.mid_lowC_split

/-- info: 'SkewRibbonPeriod.mid_upC_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.mid_upC_split

/-- info: 'SkewRibbonPeriod.last_lowC_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.last_lowC_split

/-- info: 'SkewRibbonPeriod.last_upC_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.last_upC_split

/-- info: 'SkewRibbonPeriod.numerator_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.numerator_link

/-- info: 'SkewRibbonPeriod.block_native_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.block_native_link

/-- info: 'SkewRibbonPeriod.first_numerator_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.first_numerator_link

/-- info: 'SkewRibbonPeriod.mid_numerator_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.mid_numerator_link

/-- info: 'SkewRibbonPeriod.last_numerator_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.last_numerator_link

/-- info: 'SkewRibbonPeriod.first_numerator_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.first_numerator_data

/-- info: 'SkewRibbonPeriod.mid_numerator_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.mid_numerator_data

/-- info: 'SkewRibbonPeriod.last_numerator_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.last_numerator_data

/-- info: 'SkewRibbonPeriod.profile_win_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.profile_win_facts

/-- info: 'SkewRibbonPeriod.occurrenceData_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.occurrenceData_of_two_le

/-- info: 'SkewRibbonPeriod.occ_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.occ_props

/-- info: 'SkewRibbonPeriod.occ_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.occ_profile

/-- info: 'SkewRibbonPeriod.parent_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.parent_win

/-- info: 'SkewRibbonPeriod.first_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.first_link

/-- info: 'SkewRibbonPeriod.mid_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.mid_link

/-- info: 'SkewRibbonPeriod.last_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.last_link

/-- info: 'SkewRibbonPeriod.noncell_end_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.noncell_end_windows

/-- info: 'SkewRibbonPeriod.noncell_end_windows_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.noncell_end_windows_of_comparison

/-- info: 'SkewRibbonPeriod.lowC_truncEq_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.lowC_truncEq_of_window
/-- info: 'SkewRibbonPeriod.upC_truncEq_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.upC_truncEq_of_window
/-- info: 'SkewRibbonPeriod.rowProbeCapIndep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.rowProbeCapIndep
