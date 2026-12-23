/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.LandingWholeFirst

/-!
# Axiom guard for the whole response through the clock substitution

Each declaration of `LandingWholeTwist`, `LandingWholeSubst`, `LandingWholeResponse` and
`LandingWholeFirst` depends on `propext`, `Classical.choice` and `Quot.sound` only.

Sorry-free.
-/

#print axioms SkewRibbonRecognition.Comparison.uTwist_mul
#print axioms SkewRibbonRecognition.Comparison.respSeries_twist
#print axioms SkewRibbonRecognition.Comparison.ordinaryFP_transport
#print axioms SkewRibbonRecognition.Comparison.ordinaryFG_transport
#print axioms SkewRibbonRecognition.Comparison.derivation_wholeSubst_single
#print axioms SkewRibbonRecognition.Comparison.wholeCoord_unit
#print axioms SkewRibbonRecognition.Comparison.zHom_fineNeutralP
#print axioms SkewRibbonRecognition.Comparison.zHom_fineBaseG
#print axioms SkewRibbonRecognition.Comparison.landingBaseAlphabet_eq_zHom
#print axioms SkewRibbonRecognition.Comparison.kindF_whole
#print axioms SkewRibbonRecognition.Comparison.wholeF_eq_twist
#print axioms SkewRibbonRecognition.Comparison.der_coeff_wholeTwistMap
#print axioms SkewRibbonRecognition.Comparison.constantCoeff_wholeTwistMap
#print axioms SkewRibbonRecognition.Comparison.coeff_wholeTwistMap_matrix
#print axioms SkewRibbonRecognition.Comparison.wholeResp_matrix
#print axioms SkewRibbonRecognition.Comparison.wholeConst_const
#print axioms SkewRibbonRecognition.Comparison.der_coeff_clockSeries
#print axioms SkewRibbonRecognition.Comparison.der_coeff_clockInv
#print axioms SkewRibbonRecognition.Comparison.partialField_wholeResp_one
#print axioms SkewRibbonRecognition.Comparison.gradientEq_of_cutoff
#print axioms SkewRibbonRecognition.Comparison.landingF₁_eq_wholeResp
#print axioms SkewRibbonRecognition.Comparison.landingGradientEq_of_cutoff
