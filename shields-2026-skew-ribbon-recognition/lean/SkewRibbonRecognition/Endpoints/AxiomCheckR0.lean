/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Endpoints.MixedUpperSign
import SkewRibbonRecognition.Endpoints.Pinches
import SkewRibbonRecognition.Endpoints.PinchesAssembly
import SkewRibbonRecognition.Endpoints.EndpointIncidence
import SkewRibbonRecognition.Endpoints.SplicePartA
import SkewRibbonRecognition.Endpoints.SpliceDeterminant
import SkewRibbonRecognition.Endpoints.SpliceScalar
import SkewRibbonRecognition.Endpoints.SpliceWords
import SkewRibbonRecognition.Endpoints.Primality
import SkewRibbonRecognition.Endpoints.SpliceEquality
import SkewRibbonRecognition.Endpoints.CapsOfLanding
import SkewRibbonRecognition.Endpoints.EndWindows
import SkewRibbonRecognition.Endpoints.LeftCoframeBridge
import SkewRibbonRecognition.Endpoints.PartA
import SkewRibbonRecognition.Endpoints.EpsilonDet
import SkewRibbonRecognition.Endpoints.BlockMinors
import SkewRibbonRecognition.Endpoints.AdjugateGradeQ
import SkewRibbonRecognition.Endpoints.AdjugateReorder
import SkewRibbonRecognition.Endpoints.FirstGrade
import SkewRibbonRecognition.Endpoints.AllJOneReturn
import SkewRibbonRecognition.Endpoints.AllJNeutral
import SkewRibbonRecognition.Endpoints.AllJCrossed
import SkewRibbonRecognition.Endpoints.MixedUpperCore
import SkewRibbonRecognition.Endpoints.MixedUpperEndpoint

/-!
# Axiom guard for the endpoint modules

Pins the axiom footprint of each headline declaration of `SkewRibbonRecognition.Endpoints`.
-/

/-- info: 'SkewRibbonRecognition.Endpoints.mixed_sign_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.mixed_sign_d

/-- info: 'SkewRibbonRecognition.Endpoints.mixed_sign_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.mixed_sign_c

/-- info: 'SkewRibbonRecognition.Endpoints.mixed_sign_d_not_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.mixed_sign_d_not_corner

/-- info: 'SkewRibbonRecognition.Endpoints.mixed_sign_c_not_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.mixed_sign_c_not_corner

/-- info: 'SkewRibbonRecognition.Endpoints.pinches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.pinches

/-- info: 'SkewRibbonRecognition.Endpoints.heightAt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.heightAt_pos
/-- info: 'SkewRibbonRecognition.Endpoints.pinches_of_incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.pinches_of_incidence
/-- info: 'SkewRibbonRecognition.Endpoints.height_E_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.height_E_lower
/-- info: 'SkewRibbonRecognition.Endpoints.height_E_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.height_E_upper
/-- info: 'SkewRibbonRecognition.Endpoints.heightAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.heightAt_eq
/-- info: 'SkewRibbonRecognition.Endpoints.endpoint_incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.endpoint_incidence
/-- info: 'SkewRibbonRecognition.Endpoints.pinches_of_landing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.pinches_of_landing
/-- info: 'SkewRibbonRecognition.Endpoints.singleton_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.singleton_heights
/-- info: 'SkewRibbonRecognition.Endpoints.pinches_of_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.pinches_of_mark
/-- info: 'SkewRibbonRecognition.Endpoints.isConnectedSkew_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.isConnectedSkew_window
/-- info: 'SkewRibbonRecognition.Endpoints.contentWindow_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.contentWindow_connected
/-- info: 'SkewRibbonRecognition.Endpoints.spliceS_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.spliceS_connected
/-- info: 'SkewRibbonRecognition.Endpoints.spliceT_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.spliceT_connected
/-- info: 'SkewRibbonRecognition.Endpoints.capB_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.capB_connected
/-- info: 'SkewRibbonRecognition.Endpoints.capD_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.capD_connected
/-- info: 'SkewRibbonRecognition.Endpoints.pinches_of_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.pinches_of_original
/-- info: 'SkewRibbonRecognition.Endpoints.schurOf_splice_coframes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.schurOf_splice_coframes
/-- info: 'SkewRibbonRecognition.Endpoints.cross_mul_splices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.cross_mul_splices
/-- info: 'SkewRibbonRecognition.Endpoints.betaWord_splice_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.betaWord_splice_low
/-- info: 'SkewRibbonRecognition.Endpoints.betaWord_splice_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.betaWord_splice_high
/-- info: 'SkewRibbonRecognition.Endpoints.betaWord_splice_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.betaWord_splice_seam
/-- info: 'SkewRibbonRecognition.Endpoints.xi_zero_cellProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.xi_zero_cellProfile
/-- info: 'SkewRibbonRecognition.Endpoints.endpointSplice_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.endpointSplice_words
/-- info: 'SkewRibbonRecognition.Endpoints.associated_of_cross_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.associated_of_cross_mul

/-- info: 'SkewRibbonRecognition.Endpoints.irreducible_schurOf_connected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.irreducible_schurOf_connected
/-- info: 'SkewRibbonRecognition.Endpoints.not_dvd_of_weight_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.not_dvd_of_weight_lt
/-- info: 'SkewRibbonRecognition.Endpoints.isWeightedHomogeneous_schurOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.isWeightedHomogeneous_schurOf
/-- info: 'SkewRibbonRecognition.Endpoints.isWeightedHomogeneous_cornerOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.isWeightedHomogeneous_cornerOf
/-- info: 'SkewRibbonRecognition.Endpoints.betaWeight_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.betaWeight_splice
/-- info: 'SkewRibbonRecognition.Endpoints.associated_splices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.associated_splices
/-- info: 'SkewRibbonRecognition.Endpoints.initialForm_schurOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.initialForm_schurOf
/-- info: 'SkewRibbonRecognition.Endpoints.eq_of_associated_schurOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.eq_of_associated_schurOf
/-- info: 'SkewRibbonRecognition.Endpoints.splice_schur_corner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.splice_schur_corner_eq
/-- info: 'SkewRibbonRecognition.Endpoints.wordB_eq_betaX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.wordB_eq_betaX
/-- info: 'SkewRibbonRecognition.Endpoints.wordA_eq_betaY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.wordA_eq_betaY
/-- info: 'SkewRibbonRecognition.Endpoints.wordB_contentWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.wordB_contentWindow
/-- info: 'SkewRibbonRecognition.Endpoints.betaX_contentWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.betaX_contentWindow
/-- info: 'SkewRibbonRecognition.Endpoints.betaY_contentWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.betaY_contentWindow
/-- info: 'SkewRibbonRecognition.Endpoints.coframeVec_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coframeVec_cap
/-- info: 'SkewRibbonRecognition.Endpoints.coframeOf_cap_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coframeOf_cap_coeff
/-- info: 'SkewRibbonRecognition.Endpoints.leftVec_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.leftVec_cap
/-- info: 'SkewRibbonRecognition.Endpoints.leftCoframeOf_cap_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.leftCoframeOf_cap_coeff
/-- info: 'SkewRibbonRecognition.Endpoints.capB_isCapOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.capB_isCapOf
/-- info: 'SkewRibbonRecognition.Endpoints.capD_isLeftCapOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.capD_isLeftCapOf
/-- info: 'SkewRibbonRecognition.Endpoints.capB_coframe_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.capB_coframe_coeff
/-- info: 'SkewRibbonRecognition.Endpoints.capD_coframe_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.capD_coframe_coeff

/-- info: 'SkewRibbonRecognition.Endpoints.endpointSplice_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.endpointSplice_windows
/-- info: 'SkewRibbonRecognition.Endpoints.endpointSplice_partB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.endpointSplice_partB
/-- info: 'SkewRibbonRecognition.Endpoints.normalize_eq_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.normalize_eq_of_words
/-- info: 'SkewRibbonRecognition.Endpoints.contentWindow_eq_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.contentWindow_eq_of_words

/-- info: 'SkewRibbonRecognition.Endpoints.leftCoframe_eq_leftCoframeOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.leftCoframe_eq_leftCoframeOf

/-- info: 'SkewRibbonRecognition.Endpoints.two_mul_card_le_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.two_mul_card_le_compose

/-- info: 'SkewRibbonRecognition.Endpoints.endpoint_card_E_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.endpoint_card_E_gt

/-- info: 'SkewRibbonRecognition.Endpoints.endpoint_area_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.endpoint_area_lt

/-- info: 'SkewRibbonRecognition.Endpoints.endpointSplice_partA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.endpointSplice_partA

/-- info: 'SkewRibbonRecognition.Endpoints.endpointSplice_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.endpointSplice_statement

/-- info: 'SkewRibbonRecognition.Endpoints.det_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.det_smul_add_smul

/-- info: 'SkewRibbonRecognition.Endpoints.mixedDet_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.mixedDet_units

/-- info: 'SkewRibbonRecognition.Endpoints.coeff_det_epsBlock_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coeff_det_epsBlock_lt

/-- info: 'SkewRibbonRecognition.Endpoints.coeff_det_epsBlock_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coeff_det_epsBlock_q

/-- info: 'SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_lt

/-- info: 'SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_core

/-- info: 'SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_unit

/-- info: 'SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_core_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_core_unit

/-- info: 'SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_unit_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coeff_adjugate_epsBlock_unit_core

/-- info: 'SkewRibbonRecognition.Endpoints.adjugate_submatrix_perm_cols' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.adjugate_submatrix_perm_cols

/-- info: 'SkewRibbonRecognition.Endpoints.adjugate_submatrix_perm_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.adjugate_submatrix_perm_rows

/-- info: 'SkewRibbonRecognition.Endpoints.firstGradeStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.firstGradeStatement

/-- info: 'SkewRibbonRecognition.Endpoints.coupledEq_of_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coupledEq_of_schur_eq

/-- info: 'SkewRibbonRecognition.Endpoints.diagonalEq_of_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.diagonalEq_of_schur_eq

/-- info: 'SkewRibbonRecognition.Endpoints.core_eq_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.core_eq_of_window

/-- info: 'SkewRibbonRecognition.Endpoints.gradeAdj_unit_col_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.gradeAdj_unit_col_ne_zero

/-- info: 'SkewRibbonRecognition.Endpoints.gradeAdj_unit_row_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.gradeAdj_unit_row_ne_zero

/-- info: 'SkewRibbonRecognition.Endpoints.gradeAdj_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.gradeAdj_core

/-- info: 'SkewRibbonRecognition.Endpoints.firstGradeConclusion_of_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.firstGradeConclusion_of_boundary

/-- info: 'SkewRibbonRecognition.Endpoints.allJStatement_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.allJStatement_of_ne_zero

/-- info: 'SkewRibbonRecognition.Endpoints.not_dvd_allJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.not_dvd_allJ

/-- info: 'SkewRibbonRecognition.Endpoints.dvd_oneReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.dvd_oneReturn

/-- info: 'SkewRibbonRecognition.Endpoints.eq_zero_of_dvd_of_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.eq_zero_of_dvd_of_pderiv

/-- info: 'SkewRibbonRecognition.Endpoints.pderiv_keyAdj_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.pderiv_keyAdj_top

/-- info: 'SkewRibbonRecognition.Endpoints.pderiv_keyAdj_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.pderiv_keyAdj_left

/-- info: 'SkewRibbonRecognition.Endpoints.wSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.wSum_eq

/-- info: 'SkewRibbonRecognition.Endpoints.allJ_eq_cutSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.allJ_eq_cutSum

/-- info: 'SkewRibbonRecognition.Endpoints.coeff_coframe_mul_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coeff_coframe_mul_numerator

/-- info: 'SkewRibbonRecognition.Endpoints.neutral_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.neutral_identity

/-- info: 'SkewRibbonRecognition.Endpoints.numerator_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.numerator_irreducible

/-- info: 'SkewRibbonRecognition.Endpoints.crossed_of_allJ_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.crossed_of_allJ_dvd

/-- info: 'SkewRibbonRecognition.Endpoints.crossed_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.crossed_coeff

/-- info: 'SkewRibbonRecognition.Endpoints.betaBoard_det_ne_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.betaBoard_det_ne_neg

/-- info: 'SkewRibbonRecognition.Endpoints.theta_pderiv_adjugate_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.theta_pderiv_adjugate_top

/-- info: 'SkewRibbonRecognition.Endpoints.not_crossed_of_no_col_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.not_crossed_of_no_col_one

/-- info: 'SkewRibbonRecognition.Endpoints.not_crossed_of_col_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.not_crossed_of_col_one

/-- info: 'SkewRibbonRecognition.Endpoints.allJStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.allJStatement

/-- info: 'SkewRibbonRecognition.Endpoints.even_of_adjugate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.even_of_adjugate_eq

/-- info: 'SkewRibbonRecognition.Endpoints.even_win_of_keyAdj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.even_win_of_keyAdj_eq

/-- info: 'SkewRibbonRecognition.Endpoints.keyAdj_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.keyAdj_ne_zero_iff

/-- info: 'SkewRibbonRecognition.Endpoints.mixed_upper_corner_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.mixed_upper_corner_d

/-- info: 'SkewRibbonRecognition.Endpoints.mixed_upper_corner_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.mixed_upper_corner_c

/-- info: 'SkewRibbonRecognition.Endpoints.false_of_mixed_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.false_of_mixed_upper

/--
info: 'SkewRibbonRecognition.Endpoints.mixedUpperEndpoint_of_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.mixedUpperEndpoint_of_returned
