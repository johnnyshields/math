/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Assembly
import SkewRibbonFourier.Conductor
import SkewRibbonFourier.Counting
import SkewRibbonFourier.Grid.ColumnComparison
import SkewRibbonFourier.Grid.ColumnDiff
import SkewRibbonFourier.Grid.ColumnResponse
import SkewRibbonFourier.Grid.Fourier
import SkewRibbonFourier.Grid.Joins
import SkewRibbonFourier.Grid.Defs
import SkewRibbonFourier.Grid.ColumnOps
import SkewRibbonFourier.Grid.ColumnPeriod
import SkewRibbonFourier.Grid.Data
import SkewRibbonFourier.Grid.GridDivisors
import SkewRibbonFourier.Grid.GridLemma
import SkewRibbonFourier.Grid.MarkedSeries
import SkewRibbonFourier.Grid.RowGrid
import SkewRibbonFourier.Grid.RowSeries
import SkewRibbonFourier.Homometry
import SkewRibbonFourier.Nonpalindromic
import SkewRibbonFourier.Orientation
import SkewRibbonFourier.OrientationFinal
import SkewRibbonFourier.Period
import SkewRibbonFourier.SpectralSupport
import SkewRibbonFourier.Spectrum

/-!
# Axiom footprint of the headline results

Pins the headline results to the standard footprint, so a `sorry` or an axiom entering
a dependency fails the build.
-/

/-- info: 'SkewRibbonClock.common_inner_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.common_inner_clock

/-- info: 'SkewRibbonFourier.Assembly.paired_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Assembly.paired_lists

/-- info: 'SkewRibbonFourier.Assembly.classification_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Assembly.classification_iff

/-- info: 'SkewRibbonFourier.Assembly.classification_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Assembly.classification_card

/-- info: 'SkewRibbonFourier.Assembly.main_iff_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Assembly.main_iff_inventory

/-- info: 'SkewRibbonFourier.Assembly.main_card_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Assembly.main_card_inventory

/-- info: 'SkewRibbonFourier.homometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.homometry

/-- info: 'SkewRibbonFourier.path_product_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.path_product_coeff

/-- info: 'SkewRibbonFourier.displacements_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.displacements_eq

/-- info: 'SkewRibbonFourier.spectral_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.spectral_hyp

/-- info: 'SkewRibbonFourier.sineAmp_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.sineAmp_inversion

/-- info: 'SkewRibbonFourier.sineAmp_ne_zero_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.sineAmp_ne_zero_of_ne_zero

/-- info: 'SkewRibbonFourier.spectralData_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.spectralData_example

/-- info: 'SkewRibbonFourier.spectralData_of_G_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.spectralData_of_G_eq

/-- info: 'SkewRibbonFourier.vFun_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.vFun_ne_zero_iff

/-- info: 'SkewRibbonFourier.uFun_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.uFun_ne_zero_iff

/-- info: 'SkewRibbonFourier.gapCount3_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.gapCount3_add

/-- info: 'SkewRibbonFourier.corr_iff_gapCount3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.corr_iff_gapCount3

/-- info: 'SkewRibbonFourier.discrepancy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.discrepancy_identity

/-- info: 'SkewRibbonFourier.xyWeight3_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.xyWeight3_eq_iff

/-- info: 'SkewRibbonFourier.converse_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.converse_inventory

/-- info: 'SkewRibbonFourier.spectralData_converse_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.spectralData_converse_pair

/-- info: 'SkewRibbonFourier.period_fe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.period_fe

/-- info: 'SkewRibbonFourier.period_eqThroughThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.period_eqThroughThree

/-- info: 'SkewRibbonFourier.period_not_inner_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.period_not_inner_three

/-- info: 'SkewRibbonFourier.period_not_inner_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.period_not_inner_five

/-- info: 'SkewRibbonFourier.period45_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.period45_schur

/-- info: 'SkewRibbonFourier.period45_support_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.period45_support_a

/-- info: 'SkewRibbonFourier.period45_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.period45_b

/-- info: 'SkewRibbonFourier.period45_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.period45_least

/-- info: 'SkewRibbonFourier.period45_not_inner_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.period45_not_inner_five

/-- info: 'SkewRibbonFourier.orientation_of_conductor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.orientation_of_conductor

/-- info: 'SkewRibbonFourier.oriented_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.oriented_example

/-- info: 'SkewRibbonFourier.Orientation.descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Orientation.descent

/-- info: 'SkewRibbonFourier.Orientation.oriented_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Orientation.oriented_of_support

/-- info: 'SkewRibbonFourier.conductor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.conductor

/-- info: 'SkewRibbonFourier.conductorHyp_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.conductorHyp_nine

/-- info: 'SkewRibbonFourier.Conductor.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Conductor.core

/-- info: 'SkewRibbonFourier.Conductor.order_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Conductor.order_dvd

/-- info: 'SkewRibbonFourier.orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.orientation

/-- info: 'SkewRibbonFourier.orientation_of_G_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.orientation_of_G_eq

/-- info: 'SkewRibbonFourier.common_inner_nonpal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.common_inner_nonpal

/-- info: 'SkewRibbonFourier.inner_nonpal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.inner_nonpal

/-- info: 'SkewRibbonFourier.outer_nonpal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.outer_nonpal

/-- info: 'SkewRibbonFourier.spectral_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.spectral_support

/-- info: 'SkewRibbonFourier.spectral_support_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.spectral_support_iff

/-- info: 'SkewRibbonFourier.spectral_support_nonempty_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.spectral_support_nonempty_disjoint

/-- info: 'SkewRibbonFourier.spectral_support_packets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.spectral_support_packets

/-- info: 'SkewRibbonFourier.sineAmp_mul_eq_zero_iff_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.sineAmp_mul_eq_zero_iff_corr

/-- info: 'SkewRibbonFourier.corr_of_sinTr_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.corr_of_sinTr_mul_eq_zero

/-- info: 'SkewRibbonFourier.spectralData_of_eqThroughThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.spectralData_of_eqThroughThree

/-- info: 'SkewRibbonFourier.orientation_of_eqThroughThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.orientation_of_eqThroughThree

/-- info: 'SkewRibbonFourier.Grid.row_grid_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.row_grid_lemma

/-- info: 'SkewRibbonFourier.Grid.algebraicIndependent_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.algebraicIndependent_entry

/-- info: 'SkewRibbonFourier.Grid.lem_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.lem_grid

/-- info: 'SkewRibbonFourier.Grid.marked_of_G_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.marked_of_G_eq

/-- info: 'SkewRibbonFourier.Grid.ratio_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.ratio_eq

/-- info: 'SkewRibbonFourier.Grid.S_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.S_supported

/-- info: 'SkewRibbonFourier.Grid.gridData_of_G_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.gridData_of_G_eq

/-- info: 'SkewRibbonFourier.Grid.gridData_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.gridData_nonempty

/-- info: 'SkewRibbonFourier.Grid.column_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.column_classes

/-- info: 'SkewRibbonFourier.Grid.exists_partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.exists_partner

/-- info: 'SkewRibbonFourier.Grid.three_le_div_Sgcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.three_le_div_Sgcd

/-- info: 'SkewRibbonFourier.Grid.column_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.column_period

/-- info: 'SkewRibbonFourier.Grid.exists_stable_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.exists_stable_chain

/-- info: 'SkewRibbonFourier.Grid.first_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.first_diagonal

/-- info: 'SkewRibbonFourier.Grid.pmat_comm_pmat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.pmat_comm_pmat

/-- info: 'SkewRibbonFourier.Grid.common_inner_fourier_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.common_inner_fourier_unconditional

/-- info: 'SkewRibbonFourier.Grid.column_diff_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.column_diff_constant

/-- info: 'SkewRibbonFourier.Grid.cross_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.cross_K

/-- info: 'SkewRibbonFourier.Grid.active_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.active_K

/-- info: 'SkewRibbonFourier.Grid.four_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.four_K

/-- info: 'SkewRibbonFourier.Grid.first_diagonal_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.first_diagonal_K

/-- info: 'SkewRibbonFourier.Grid.grid_period_T_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.grid_period_T_abs

/-- info: 'SkewRibbonFourier.Grid.per_of_columns_and_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.per_of_columns_and_grid

/-- info: 'SkewRibbonFourier.Grid.inner_nonpal_of_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.inner_nonpal_of_bits

/-- info: 'SkewRibbonFourier.Assembly.commonInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Assembly.commonInner

/-- info: 'SkewRibbonFourier.Grid.prop_column_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonFourier.Grid.prop_column_period
