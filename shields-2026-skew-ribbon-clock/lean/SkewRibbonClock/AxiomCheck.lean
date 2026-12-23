/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Core.DerivativeOrder
import SkewRibbonClock.Core.SpecializedColumn
import SkewRibbonClock.GenericSuffix
import SkewRibbonClock.StrictExample

/-!
# Axiom footprint of the headline results

Pins the headline results to the standard footprint, so a `sorry` or an axiom entering
a dependency fails the build.
-/

open SkewRibbonClock

/-- info: 'SkewRibbonClock.common_inner_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.common_inner_clock

/-- info: 'SkewRibbonClock.Assembly.paired_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.Assembly.paired_lists

/-- info: 'SkewRibbonClock.Assembly.classification_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.Assembly.classification_iff

/-- info: 'SkewRibbonClock.Assembly.classification_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.Assembly.classification_card

/-- info: 'SkewRibbonClock.Assembly.main_iff_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.Assembly.main_iff_inventory

/-- info: 'SkewRibbonClock.Assembly.main_card_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.Assembly.main_card_inventory

/-- info: 'SkewRibbonClock.consistent_of_G_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.consistent_of_G_eq

/-- info: 'SkewRibbonClock.exists_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.exists_profile

/-- info: 'SkewRibbonClock.propagation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.propagation

/-- info: 'SkewRibbonClock.first_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.first_period

/-- info: 'SkewRibbonClock.repetition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.repetition

/-- info: 'SkewRibbonClock.struct_common_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.struct_common_inner

/-- info: 'SkewRibbonClock.signed_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.signed_support

/-- info: 'SkewRibbonClock.mixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.mixed_eq

/-- info: 'SkewRibbonClock.Psi_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.Psi_injective


/-- info: 'SkewRibbonClock.boundary_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.boundary_product

/-- info: 'SkewRibbonClock.boundary_product_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.boundary_product_universal

/-- info: 'SkewRibbonClock.isBoundary_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.isBoundary_coord

/-- info: 'SkewRibbonClock.coeff_last_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.coeff_last_coord

/-- info: 'SkewRibbonClock.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.recover

/-- info: 'SkewRibbonClock.coordinates_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.coordinates_unique

/-- info: 'SkewRibbonClock.mcoef_zp_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.mcoef_zp_of_ne

/-- info: 'SkewRibbonClock.columnStart_of_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.columnStart_of_gate

/-- info: 'SkewRibbonClock.specialized_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.specialized_column

/-- info: 'SkewRibbonClock.ColumnStart.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.ColumnStart.order

/-- info: 'SkewRibbonClock.zp_eq_zero_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.zp_eq_zero_of_not_dvd

/-- info: 'SkewRibbonClock.switch_mem_expSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.switch_mem_expSet

/-- info: 'SkewRibbonClock.support_remark_of_repetition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.support_remark_of_repetition

/-- info: 'SkewRibbonClock.least_shared_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.least_shared_inner

/-- info: 'SkewRibbonClock.SharedInner.dvd_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.SharedInner.dvd_profile

/-- info: 'SkewRibbonClock.TestData.single_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.TestData.single_order

/-- info: 'SkewRibbonClock.TestData.order_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.TestData.order_bound

/-- info: 'SkewRibbonClock.TestData.descent_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.TestData.descent_order

/-- info: 'SkewRibbonClock.terminal_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.terminal_sums

/-- info: 'SkewRibbonClock.zp_product_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.zp_product_through

/-- info: 'SkewRibbonClock.reflected_zp_ne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.reflected_zp_ne_iff

/-- info: 'SkewRibbonClock.fitting_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.fitting_shift

/-- info: 'SkewRibbonClock.prefix_gcd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.prefix_gcd_eq

/-- info: 'SkewRibbonClock.mem_expFinset_iff_subfield' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.mem_expFinset_iff_subfield

/-- info: 'SkewRibbonClock.order_gcd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.order_gcd_eq

/-- info: 'SkewRibbonClock.generic_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.generic_orders

/-- info: 'SkewRibbonClock.generic_unique_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.generic_unique_factor

/-- info: 'SkewRibbonClock.truncated_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.truncated_test

/-- info: 'SkewRibbonClock.aligned_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.aligned_weights

/-- info: 'SkewRibbonClock.StrictExample.strict_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.StrictExample.strict_weights

/-- info: 'SkewRibbonClock.StrictExample.divisor_not_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.StrictExample.divisor_not_inner

/-- info: 'SkewRibbonClock.StrictExample.coeff_eighteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.StrictExample.coeff_eighteen

/-- info: 'SkewRibbonClock.StrictExample.one_switch_rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.StrictExample.one_switch_rev

/-- info: 'SkewRibbonClock.reversed_unit_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.reversed_unit_example

/-- info: 'SkewRibbonClock.longestCommonSuffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.longestCommonSuffix_spec

/-- info: 'SkewRibbonClock.generic_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.generic_suffix

/-- info: 'SkewRibbonClock.generic_weight_of_empty_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonClock.generic_weight_of_empty_suffix
