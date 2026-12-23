/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonAYB.Assembly
import SkewRibbonAYB.Subgroup
import SkewRibbonAYB.MatrixRibbon

/-!
# Axiom regression guard

A build-time check that the development stays sorry-free and axiom-free.  Each
`#guard_msgs in #print axioms …` pins the axiom footprint of one result to Lean's three standard
axioms `[propext, Classical.choice, Quot.sound]` and nothing else.  If a `sorry` or a stray
`axiom` enters a dependency, the reported footprint changes and `#guard_msgs` turns the mismatch
into a build error.

The guard binds in both directions: a footprint that grows fails the build, and so does one that
shrinks, since the pinned string no longer matches either way.  A result whose proof stops
depending on something cannot pass silently; the table has to be brought back into agreement with
what the build reports.

The expected strings are copied from the build's own output.  `whitespace := lax` is set because
`#print axioms` wraps a long declaration name over several lines.

## Implementation notes

The guarded results are the items the paper states, one `#print axioms` per Lean name, grouped in
the section order of `shields-2026-skew-ribbon-ayb.tex`.  Helpers are pinned transitively,
since a `sorry` anywhere beneath a guarded result changes that result's footprint.  The six
`Assembly` theorems come last: each carries no hypothesis beyond the paper's parameters, so their
footprints cover the whole chain from `aybIdentities` to `main_iff`.

This module imports the modules holding the guarded results, never the root re-export.

## References

* `shields-2026-skew-ribbon-ayb.tex`
-/

set_option linter.style.longLine false

namespace SkewRibbonAYB

/-! ### Cut sets and inventories (`sec:cuts`) -/

/-- info: 'SkewRibbonAYB.G_eq_sum_orderCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G_eq_sum_orderCount

/-- info: 'SkewRibbonAYB.ribbon_eq_sum_orderCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ribbon_eq_sum_orderCount

/-- info: 'SkewRibbonAYB.schur_eq_iff_G_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schur_eq_iff_G_eq

/-- info: 'SkewRibbonAYB.cut_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cut_product

/-- info: 'SkewRibbonAYB.inner_weight_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inner_weight_unique

/-- info: 'SkewRibbonAYB.Psi_compCuts'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Psi_compCuts'

/-- info: 'SkewRibbonAYB.ribbonParts_compProd_reverseFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ribbonParts_compProd_reverseFactors

/-- info: 'SkewRibbonAYB.G_compCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G_compCuts

/-- info: 'SkewRibbonAYB.Psi_revCuts'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Psi_revCuts'

/-- info: 'SkewRibbonAYB.Gparts_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Gparts_compose

/-- info: 'SkewRibbonAYB.Gparts_compProd_reverseFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Gparts_compProd_reverseFactors

/-- info: 'SkewRibbonAYB.ribbon_weight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ribbon_weight_eq

/-! ### The two matrix readings (`sec:two-readings`) -/

/-- info: 'SkewRibbonAYB.ribbon_eq_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ribbon_eq_chi

/-- info: 'SkewRibbonAYB.terminal_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminal_coeff

/-- info: 'SkewRibbonAYB.deriv_chi_eq_coeff_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_chi_eq_coeff_full

/-- info: 'SkewRibbonAYB.product_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_eq

/-- info: 'SkewRibbonAYB.Qmat_rev_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Qmat_rev_eq

/-- info: 'SkewRibbonAYB.class_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms class_sum

/-- info: 'SkewRibbonAYB.Xmat_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Xmat_skew

/-- info: 'SkewRibbonAYB.Ymat_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ymat_skew

/-- info: 'SkewRibbonAYB.inclusive_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inclusive_B

/-- info: 'SkewRibbonAYB.inclusive_deriv_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inclusive_deriv_a

/-- info: 'SkewRibbonAYB.inclusive_deriv_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inclusive_deriv_b

/-- info: 'SkewRibbonAYB.tensor_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensor_zero

/-- info: 'SkewRibbonAYB.tensor_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensor_entry

/-- info: 'SkewRibbonAYB.aybPolarized_iff_genFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aybPolarized_iff_genFun

/-- info: 'SkewRibbonAYB.aybGenFun_iff_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aybGenFun_iff_ideal

/-- info: 'SkewRibbonAYB.polarized_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polarized_readings

/-- info: 'SkewRibbonAYB.polarized_readings_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polarized_readings_ideal

/-- info: 'SkewRibbonAYB.Qmat_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Qmat_origin

/-- info: 'SkewRibbonAYB.Rvec_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rvec_origin

/-- info: 'SkewRibbonAYB.tau_eq_of_ribbon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_eq_of_ribbon_eq

/-- info: 'SkewRibbonAYB.contrA_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contrA_odd

/-- info: 'SkewRibbonAYB.contrB_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contrB_odd

/-- info: 'SkewRibbonAYB.contrA_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contrA_ne

/-- info: 'SkewRibbonAYB.contrB_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contrB_ne

/-- info: 'SkewRibbonAYB.contr_disj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contr_disj

/-- info: 'SkewRibbonAYB.Phi_eq_sliceL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Phi_eq_sliceL

/-- info: 'SkewRibbonAYB.Origin.ddM_X_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Origin.ddM_X_entry

/-- info: 'SkewRibbonAYB.Origin.ddM_Y_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Origin.ddM_Y_entry

/-- info: 'SkewRibbonAYB.Origin.cyclic_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Origin.cyclic_nat

/-- info: 'SkewRibbonAYB.Origin.cyclic_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Origin.cyclic_identity

/-- info: 'SkewRibbonAYB.Origin.linear_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Origin.linear_nat

/-- info: 'SkewRibbonAYB.aybIdentities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aybIdentities

/-! ### The subgroup lemma and the private period (`sec:two-readings`) -/

/-- info: 'SkewRibbonAYB.subgroup_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subgroup_lemma

/-- info: 'SkewRibbonAYB.subgroup_lemma_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subgroup_lemma_sub

/-- info: 'SkewRibbonAYB.private_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms private_period

/-- info: 'SkewRibbonAYB.privatePeriodHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms privatePeriodHyp

/-! ### Excursions (`sec:excursions`) -/

/-- info: 'SkewRibbonAYB.excursion_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms excursion_coefficient

/-- info: 'SkewRibbonAYB.extend_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extend_periodic

/-- info: 'SkewRibbonAYB.complementary_lengths_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complementary_lengths_base

/-- info: 'SkewRibbonAYB.complementary_lengths_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complementary_lengths_step

/-- info: 'SkewRibbonAYB.common_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms common_inner

/-! ### Outer descent (`sec:outer-descent`) -/

/-- info: 'SkewRibbonAYB.paired_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paired_lists

/-- info: 'SkewRibbonAYB.paired_lists_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paired_lists_ribbon

/-- info: 'SkewRibbonAYB.pairedListsStatement_of_commonInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedListsStatement_of_commonInner

/-! ### Canonical lists (`sec:canonical`) -/

/-- info: 'SkewRibbonAYB.Rib.exists_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rib.exists_canonical

/-- info: 'SkewRibbonAYB.Rib.normalize_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rib.normalize_rel

/-- info: 'SkewRibbonAYB.Rib.normalize_eq_of_prod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rib.normalize_eq_of_prod_eq

/-- info: 'SkewRibbonAYB.Rib.canonical_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rib.canonical_unique

/-- info: 'SkewRibbonAYB.canonical_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_list

/-- info: 'SkewRibbonAYB.main_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_iff

/-- info: 'SkewRibbonAYB.main_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_card

/-- info: 'SkewRibbonAYB.near_power_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_power_class

/-! ### Assembly: no hypothesis beyond the paper's parameters -/

/-- info: 'SkewRibbonAYB.Assembly.common_inner_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Assembly.common_inner_unconditional

/-- info: 'SkewRibbonAYB.Assembly.paired_lists_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Assembly.paired_lists_unconditional

/-- info: 'SkewRibbonAYB.Assembly.canonical_list_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Assembly.canonical_list_unconditional

/-- info: 'SkewRibbonAYB.Assembly.main_iff_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Assembly.main_iff_unconditional

/-- info: 'SkewRibbonAYB.Assembly.main_card_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Assembly.main_card_unconditional

/-- info: 'SkewRibbonAYB.Assembly.near_power_class_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Assembly.near_power_class_unconditional

/-- info: 'SkewRibbonAYB.Assembly.main_iff_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Assembly.main_iff_schur

/-- info: 'SkewRibbonAYB.Assembly.schurClass_eq_ribbon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Assembly.schurClass_eq_ribbon_eq

/-- info: 'SkewRibbonAYB.Assembly.main_card_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Assembly.main_card_schur

end SkewRibbonAYB
