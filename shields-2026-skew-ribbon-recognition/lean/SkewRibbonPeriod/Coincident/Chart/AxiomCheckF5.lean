-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/AxiomCheckF5.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Chart.MarkedFloor
import SkewRibbonPeriod.Coincident.Chart.SeamRecursion
import SkewRibbonPeriod.Coincident.Chart.PortRatio
import SkewRibbonPeriod.Coincident.Chart.Convention
import SkewRibbonPeriod.Coincident.Chart.PortChain
import SkewRibbonPeriod.Coincident.Chart.BandBorder
import SkewRibbonPeriod.Coincident.Chart.ChartBorder
import SkewRibbonPeriod.Coincident.Chart.SplitChart
import SkewRibbonPeriod.Coincident.Chart.MarkPair
import SkewRibbonPeriod.Coincident.Chart.Components
import SkewRibbonPeriod.Coincident.Chart.TopDegree
import SkewRibbonPeriod.Coincident.Chart.SplitGeneral
import SkewRibbonPeriod.Coincident.Chart.TopSplit
import SkewRibbonPeriod.Coincident.Chart.SourceCards

/-!
# Axiom guards for the coincident chart link

Pins the axiom footprint of the theorems of the modules of `SkewRibbonPeriod.Coincident.Chart`.

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.det_band_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_band_triangular

/-- info: 'SkewRibbonPeriod.det_marked_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_marked_floor

/-- info: 'SkewRibbonPeriod.marked_floor_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.marked_floor_ratio

/-- info: 'SkewRibbonPeriod.seamPoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamPoly_eval

/-- info: 'SkewRibbonPeriod.sum_powerset_first_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sum_powerset_first_cut

/-- info: 'SkewRibbonPeriod.seamSum_first_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamSum_first_cut

/-- info: 'SkewRibbonPeriod.seamSum_linear_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamSum_linear_system

/-- info: 'SkewRibbonPeriod.det_one_add_seamCoupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_one_add_seamCoupling

/-- info: 'SkewRibbonPeriod.det_add_single_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_add_single_entry

/-- info: 'SkewRibbonPeriod.port_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.port_ratio

/-- info: 'SkewRibbonPeriod.det_eq_of_agree_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_eq_of_agree_diagonal

/-- info: 'SkewRibbonPeriod.seamSum_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamSum_shift

/-- info: 'SkewRibbonPeriod.seamSum_const_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seamSum_const_eq

/-- info: 'SkewRibbonPeriod.det_bandMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_bandMat

/-- info: 'SkewRibbonPeriod.bandMat_mulVec_sol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bandMat_mulVec_sol

/-- info: 'SkewRibbonPeriod.det_borderMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_borderMat

/-- info: 'SkewRibbonPeriod.topE_same_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topE_same_band

/-- info: 'SkewRibbonPeriod.topE_lower_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topE_lower_band

/-- info: 'SkewRibbonPeriod.topE_upper_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topE_upper_band

/-- info: 'SkewRibbonPeriod.chartMat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chartMat_eq

/-- info: 'SkewRibbonPeriod.det_chartMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_chartMat

/-- info: 'SkewRibbonPeriod.det_split_topE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_split_topE

/-- info: 'SkewRibbonPeriod.topE_zero_of_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topE_zero_of_band

/-- info: 'SkewRibbonPeriod.topE_zero_of_residue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topE_zero_of_residue

/-- info: 'SkewRibbonPeriod.pair_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pair_step

/-- info: 'SkewRibbonPeriod.pair_case' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pair_case

/-- info: 'SkewRibbonPeriod.unordered_pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.unordered_pair

/-- info: 'SkewRibbonPeriod.homogeneous_relation_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.homogeneous_relation_ne

/-- info: 'SkewRibbonPeriod.homogeneous_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.homogeneous_coeff_eq

/-- info: 'SkewRibbonPeriod.markedBlock_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.markedBlock_update

/-- info: 'SkewRibbonPeriod.portRatio_eq_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.portRatio_eq_derivative

/-- info: 'SkewRibbonPeriod.floor_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.floor_sub

/-- info: 'SkewRibbonPeriod.complete_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.complete_hom

/-- info: 'SkewRibbonPeriod.degree_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degree_term

/-- info: 'SkewRibbonPeriod.top_component_belt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.top_component_belt

/-- info: 'SkewRibbonPeriod.evalHn_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.evalHn_complete

/-- info: 'SkewRibbonPeriod.evalHn_topMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.evalHn_topMat

/-- info: 'SkewRibbonPeriod.top_component_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.top_component_split

/-- info: 'SkewRibbonPeriod.top_component_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.top_component_profile

/-- info: 'SkewRibbonPeriod.topE_split_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topE_split_zero

/-- info: 'SkewRibbonPeriod.splitBand_eq_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.splitBand_eq_last

/-- info: 'SkewRibbonPeriod.splitBand_eq_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.splitBand_eq_of_lt

/-- info: 'SkewRibbonPeriod.band_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.band_card_eq

/-- info: 'SkewRibbonPeriod.det_split_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_split_general

/-- info: 'SkewRibbonPeriod.top_component_split_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.top_component_split_general

/-- info: 'SkewRibbonPeriod.minContent_profile_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.minContent_profile_cells

/-- info: 'SkewRibbonPeriod.height_translate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_translate_eq

/-- info: 'SkewRibbonPeriod.window_counts_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_counts_profile

/-- info: 'SkewRibbonPeriod.residue_le_of_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.residue_le_of_top

/-- info: 'SkewRibbonPeriod.private_band_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.private_band_lt

/-- info: 'SkewRibbonPeriod.private_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.private_window_iff

/-- info: 'SkewRibbonPeriod.marked_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.marked_card_eq

/-- info: 'SkewRibbonPeriod.private_count_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.private_count_profile

/-- info: 'SkewRibbonPeriod.schur_eq_belt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.schur_eq_belt

/-- info: 'SkewRibbonPeriod.source_top_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_top_split
