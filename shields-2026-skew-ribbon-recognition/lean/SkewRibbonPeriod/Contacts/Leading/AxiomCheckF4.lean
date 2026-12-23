-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/AxiomCheckF4.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/

import SkewRibbonPeriod.Contacts.Leading.Border
import SkewRibbonPeriod.Contacts.Leading.Desc
import SkewRibbonPeriod.Contacts.Leading.LabelLeading
import SkewRibbonPeriod.Contacts.Leading.ContactTerms
import SkewRibbonPeriod.Contacts.Leading.Anchor
import SkewRibbonPeriod.Contacts.Leading.Counts
import SkewRibbonPeriod.Contacts.Leading.Sorted
import SkewRibbonPeriod.Contacts.Leading.Numerator
import SkewRibbonPeriod.Contacts.Leading.Sets
import SkewRibbonPeriod.Contacts.Leading.Feasible
import SkewRibbonPeriod.Contacts.Leading.Sign
import SkewRibbonPeriod.Contacts.Leading.SignTwo
import SkewRibbonPeriod.Contacts.Leading.Assembly
import SkewRibbonPeriod.Contacts.Leading.Unconditional
import SkewRibbonPeriod.Contacts.Leading.ExtSets
import SkewRibbonPeriod.Contacts.Leading.ExtCount
import SkewRibbonPeriod.Contacts.Leading.Extension
import SkewRibbonPeriod.Contacts.Leading.SelfLimit
import SkewRibbonPeriod.Contacts.Leading.HeightsBridge
import SkewRibbonPeriod.Contacts.Leading.RowExtension
import SkewRibbonPeriod.Contacts.Leading.SelfResidual
import SkewRibbonPeriod.Contacts.Leading.InvEntry
import SkewRibbonPeriod.Contacts.Leading.SelfKernel
import SkewRibbonPeriod.Contacts.Leading.SelfLimitFull
import SkewRibbonPeriod.Alternative.Scalar
import SkewRibbonPeriod.Contacts.Leading.RigidityDet
import SkewRibbonPeriod.Poles.EndFilter.LocalSign
import SkewRibbonPeriod.Poles.EndFilter.CapSetupDet

/-!
# Exact axiom footprint guards for the contact leading-term modules

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.Contacts.det_bord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.det_bord

/-- info: 'SkewRibbonPeriod.Contacts.det_bord_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.det_bord_unit

/-- info: 'SkewRibbonPeriod.Contacts.det_board_cons_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.det_board_cons_cons

/-- info: 'SkewRibbonPeriod.Contacts.desc_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.desc_insert

/-- info: 'SkewRibbonPeriod.Contacts.desc_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.desc_erase

/-- info: 'SkewRibbonPeriod.Contacts.label_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.label_leading

/-- info: 'SkewRibbonPeriod.Contacts.contact_leadingTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_leadingTerms

/-- info: 'SkewRibbonPeriod.Contacts.forcingZero_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.forcingZero_mul_det

/-- info: 'SkewRibbonPeriod.Contacts.forcingOne_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.forcingOne_mul_det

/-- info: 'SkewRibbonPeriod.Contacts.Eexp_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.Eexp_mod

/-- info: 'SkewRibbonPeriod.Contacts.Eexp_mod'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.Eexp_mod'

/-- info: 'SkewRibbonPeriod.Contacts.seta_add_tri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.seta_add_tri

/-- info: 'SkewRibbonPeriod.Contacts.exists_hr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.exists_hr

/-- info: 'SkewRibbonPeriod.Contacts.forcing_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.forcing_mul_det

/-- info: 'SkewRibbonPeriod.Contacts.forcing_mul_det_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.forcing_mul_det_T

/-- info: 'SkewRibbonPeriod.Contacts.anchorRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.anchorRows_eq

/-- info: 'SkewRibbonPeriod.Contacts.anchorCols_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.anchorCols_eq

/-- info: 'SkewRibbonPeriod.Contacts.Standing.feas_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.Standing.feas_D

/-- info: 'SkewRibbonPeriod.Contacts.Standing.feas_numA'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.Standing.feas_numA'

/-- info: 'SkewRibbonPeriod.Contacts.Standing.feas_numG'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.Standing.feas_numG'

/-- info: 'SkewRibbonPeriod.Contacts.sign_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.sign_core

/-- info: 'SkewRibbonPeriod.Contacts.sign_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.sign_uniform

/-- info: 'SkewRibbonPeriod.Contacts.sign_uniform'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.sign_uniform'

/-- info: 'SkewRibbonPeriod.Contacts.sign_core2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.sign_core2

/-- info: 'SkewRibbonPeriod.Contacts.sign_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.sign_two

/-- info: 'SkewRibbonPeriod.Contacts.ExtStanding.ext_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.ExtStanding.ext_count

/-- info: 'SkewRibbonPeriod.Contacts.ExtStanding.feas_D1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.ExtStanding.feas_D1

/-- info: 'SkewRibbonPeriod.Contacts.ExtStanding.feas_numA1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.ExtStanding.feas_numA1

/-- info: 'SkewRibbonPeriod.Contacts.ext_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.ext_rows

/-- info: 'SkewRibbonPeriod.Contacts.ext_cols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.ext_cols

/-- info: 'SkewRibbonPeriod.Contacts.contact_setup_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_setup_general

/-- info: 'SkewRibbonPeriod.Contacts.contact_setup_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_setup_family

/-- info: 'SkewRibbonPeriod.Contacts.contact_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_rigidity

/-- info: 'SkewRibbonPeriod.Contacts.contact_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_graph

/-- info: 'SkewRibbonPeriod.Contacts.directional_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.directional_contact

/-- info: 'SkewRibbonPeriod.Contacts.column_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.column_extension

/-- info: 'SkewRibbonPeriod.Contacts.hasLead_add_of_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.hasLead_add_of_coeff

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.crossK_hasLead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.crossK_hasLead

/-- info: 'SkewRibbonPeriod.Contacts.heights_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.heights_of_connected

/-- info: 'SkewRibbonPeriod.Contacts.Heights.reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.Heights.reflect

/-- info: 'SkewRibbonPeriod.Contacts.row_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.row_extension

/-- info: 'SkewRibbonPeriod.Contacts.label_self_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.label_self_one

/-- info: 'SkewRibbonPeriod.Contacts.system_self_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.system_self_one

/-- info: 'SkewRibbonPeriod.Contacts.inv_mul_det_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.inv_mul_det_entry

/-- info: 'SkewRibbonPeriod.Contacts.anchorDinv_entry_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.anchorDinv_entry_mul_det

/-- info: 'SkewRibbonPeriod.Contacts.pairing_self_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.pairing_self_right

/-- info: 'SkewRibbonPeriod.Contacts.pairing_self_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.pairing_self_left

/-- info: 'SkewRibbonPeriod.Contacts.contact_self_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_self_limit

/-- info: 'SkewRibbonPeriod.Contacts.contact_setup_general_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_setup_general_ex

/-- info: 'SkewRibbonPeriod.Contacts.contact_setup_family_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_setup_family_ex

/-- info: 'SkewRibbonPeriod.Contacts.alt_scalar_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.alt_scalar_ordinary

/-- info: 'SkewRibbonPeriod.Contacts.alt_scalar_mixed_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.alt_scalar_mixed_10

/-- info: 'SkewRibbonPeriod.Contacts.alt_scalar_mixed_01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.alt_scalar_mixed_01

/-- info: 'SkewRibbonPeriod.Contacts.local_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.local_parity

/-- info: 'SkewRibbonPeriod.Contacts.local_product_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.local_product_pos

/-- info: 'SkewRibbonPeriod.Contacts.feas_numA_of_feas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.feas_numA_of_feas

/-- info: 'SkewRibbonPeriod.Contacts.feas_numG_of_feas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.feas_numG_of_feas

/-- info: 'SkewRibbonPeriod.Contacts.local_forcing_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.local_forcing_pos

/-- info: 'SkewRibbonPeriod.Response.projA_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.projA_det_ne_zero

/-- info: 'SkewRibbonPeriod.Response.sortedEquiv_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.sortedEquiv_mono

/-- info: 'SkewRibbonPeriod.Response.sortedEquiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.sortedEquiv_le




/-- info: 'SkewRibbonPeriod.Contacts.substNu_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.substNu_injective

/-- info: 'SkewRibbonPeriod.Contacts.nuBoard_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.nuBoard_det_ne_zero

/-- info: 'SkewRibbonPeriod.Contacts.Standing.proper_feas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.Standing.proper_feas

/-- info: 'SkewRibbonPeriod.Contacts.properDet_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.properDet_ne_zero

/-- info: 'SkewRibbonPeriod.Contacts.contact_rigidity_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_rigidity_det
