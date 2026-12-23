-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/AxiomCheckA2b.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.EqualWidthRibbon
import SkewRibbonPeriod.Aligned.GenSpan
import SkewRibbonPeriod.Aligned.CoreGeneric
import SkewRibbonPeriod.Aligned.FullImageAlgebra
import SkewRibbonPeriod.Aligned.FullImageRatio
import SkewRibbonPeriod.Aligned.FullImageDegree
import SkewRibbonPeriod.Aligned.LinearDecomp
import SkewRibbonPeriod.Aligned.TriangularEquiv
import SkewRibbonPeriod.Aligned.RenameCoprime
import SkewRibbonPeriod.Aligned.PivotFreeDivisor
import SkewRibbonPeriod.Aligned.FullImageCoprime
import SkewRibbonPeriod.Aligned.FullImageTop
import SkewRibbonPeriod.Aligned.DerivativeStock
import SkewRibbonPeriod.Aligned.AlignedClosing
import SkewRibbonPeriod.Aligned.DistinctClosing
import SkewRibbonPeriod.Aligned.DistinctRealization
import SkewRibbonPeriod.Aligned.AlignedAssembly
import SkewRibbonPeriod.Aligned.CellCurrents
import SkewRibbonPeriod.Aligned.DistinctLeadingProof
import SkewRibbonPeriod.Aligned.CappedCore
import SkewRibbonPeriod.Aligned.Conormal.WholeCap
import SkewRibbonPeriod.Aligned.Conormal.CapBridge
import SkewRibbonPeriod.Aligned.Conormal.ProbeCut
import SkewRibbonPeriod.Aligned.Conormal.CapCut
import SkewRibbonPeriod.Aligned.Conormal.InnerCuts
import SkewRibbonPeriod.Aligned.Conormal.WindowChain
import SkewRibbonPeriod.Aligned.Conormal.BlockAdjugate
import SkewRibbonPeriod.Aligned.Conormal.PrimeReduction
import SkewRibbonPeriod.Aligned.Conormal.AlignedSpan
import SkewRibbonPeriod.Aligned.Conormal.AlignedFactor
import SkewRibbonPeriod.Aligned.Conormal.FlatMod
import SkewRibbonPeriod.Aligned.Conormal.ChainStep
import SkewRibbonPeriod.Aligned.Conormal.ChainPerm
import SkewRibbonPeriod.Aligned.Conormal.LinkCap
import SkewRibbonPeriod.Aligned.Conormal.TailCoframe
import SkewRibbonPeriod.Aligned.Conormal.LinkTrunc
import SkewRibbonPeriod.Aligned.Conormal.CapSplit
import SkewRibbonPeriod.Aligned.Conormal.ChainFlat
import SkewRibbonPeriod.Aligned.Conormal.ChainProfile
import SkewRibbonPeriod.Aligned.Conormal.NumeratorProfile

/-!
# Axiom footprint of the aligned-appendix closures

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
/-- info: 'SkewRibbonPeriod.equal_width_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.equal_width_ribbon

/-- info: 'SkewRibbonPeriod.isRelPrime_of_genSpan_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRelPrime_of_genSpan_lt

/-- info: 'SkewRibbonPeriod.irreducible_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.irreducible_linear

/-- info: 'SkewRibbonPeriod.free_divisor_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.free_divisor_unit

/-- info: 'SkewRibbonPeriod.genSpan_dvd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.genSpan_dvd_le

/-- info: 'SkewRibbonPeriod.coreA_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreA_generic

/-- info: 'SkewRibbonPeriod.coreB_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreB_generic

/-- info: 'SkewRibbonPeriod.cofactor_of_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cofactor_of_ratio

/-- info: 'SkewRibbonPeriod.ratio_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ratio_identity

/-- info: 'SkewRibbonPeriod.not_dvd_xi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_dvd_xi

/-- info: 'SkewRibbonPeriod.source_dvd_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_dvd_image

/-- info: 'SkewRibbonPeriod.reduced_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.reduced_identity

/-- info: 'SkewRibbonPeriod.terminal_image_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.terminal_image_ne_zero

/-- info: 'SkewRibbonPeriod.degreeOf_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_balance

/-- info: 'SkewRibbonPeriod.cofactor_top_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cofactor_top_degree

/-- info: 'SkewRibbonPeriod.exists_linear_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_linear_decomp

/-- info: 'SkewRibbonPeriod.triangular_affine_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.triangular_affine_surjective

/-- info: 'SkewRibbonPeriod.isRelPrime_triangular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRelPrime_triangular_iff

/-- info: 'SkewRibbonPeriod.isRelPrime_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRelPrime_rename

/-- info: 'SkewRibbonPeriod.pivot_free_of_common_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pivot_free_of_common_divisor

/-- info: 'SkewRibbonPeriod.image_common_divisor_pivot_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.image_common_divisor_pivot_free

/-- info: 'SkewRibbonPeriod.phi_cofactor_pivot_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.phi_cofactor_pivot_free

/-- info: 'SkewRibbonPeriod.top_structure_of_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.top_structure_of_image

/-- info: 'SkewRibbonPeriod.numerator_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.numerator_structure

/-- info: 'SkewRibbonPeriod.degreeOf_pderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_pderiv_le

/-- info: 'SkewRibbonPeriod.pderiv_aeval_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pderiv_aeval_top

/-- info: 'SkewRibbonPeriod.exists_low_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_low_multiple

/-- info: 'SkewRibbonPeriod.cofactor_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cofactor_low

/-- info: 'SkewRibbonPeriod.mem_supported_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mem_supported_of_dvd

/-- info: 'SkewRibbonPeriod.isWeightedHomogeneous_left_of_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isWeightedHomogeneous_left_of_mul

/-- info: 'SkewRibbonPeriod.exists_isWeightedHomogeneous_of_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_isWeightedHomogeneous_of_mul

/-- info: 'SkewRibbonPeriod.compositionMap_pivot_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compositionMap_pivot_form

/-- info: 'SkewRibbonPeriod.full_image_of_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.full_image_of_ratio

/-- info: 'SkewRibbonPeriod.isPrimitiveIntegral_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isPrimitiveIntegral_iff

/-- info: 'SkewRibbonPeriod.IsPrimitiveIntegral.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.IsPrimitiveIntegral.mul

/-- info: 'SkewRibbonPeriod.eq_one_or_neg_one_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eq_one_or_neg_one_of_smul

/-- info: 'SkewRibbonPeriod.exists_primitive_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_primitive_smul

/-- info: 'SkewRibbonPeriod.isPrimitiveIntegral_of_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isPrimitiveIntegral_of_mul

/-- info: 'SkewRibbonPeriod.aeval_isPrimitiveIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aeval_isPrimitiveIntegral

/-- info: 'SkewRibbonPeriod.isPrimitiveIntegral_cellSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isPrimitiveIntegral_cellSchur

/-- info: 'SkewRibbonPeriod.compositionMap_primitive_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compositionMap_primitive_form

/-- info: 'SkewRibbonPeriod.compositionMap_isPrimitiveIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compositionMap_isPrimitiveIntegral

/-- info: 'SkewRibbonPeriod.isWeightedHomogeneous_elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isWeightedHomogeneous_elem

/-- info: 'SkewRibbonPeriod.isWeightedHomogeneous_schurInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isWeightedHomogeneous_schurInvolution

/-- info: 'SkewRibbonPeriod.fullImageData_of_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fullImageData_of_ratio

/-- info: 'SkewRibbonPeriod.fullImageData_of_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fullImageData_of_word

/-- info: 'SkewRibbonPeriod.full_image_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.full_image_data

/-- info: 'SkewRibbonPeriod.full_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.full_image

/-- info: 'SkewRibbonPeriod.compositionMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compositionMap_injective

/-- info: 'SkewRibbonPeriod.dvd_of_image_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.dvd_of_image_dvd

/-- info: 'SkewRibbonPeriod.exists_sub_of_dvd_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_sub_of_dvd_prod

/-- info: 'SkewRibbonPeriod.derivative_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.derivative_stock

/-- info: 'SkewRibbonPeriod.realization_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.realization_closing

/-- info: 'SkewRibbonPeriod.width_mod_of_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.width_mod_of_span

/-- info: 'SkewRibbonPeriod.aligned_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aligned_reconstruction

/-- info: 'SkewRibbonPeriod.exists_C_mul_of_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_C_mul_of_image

/-- info: 'SkewRibbonPeriod.canonical_of_core_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.canonical_of_core_image

/-- info: 'SkewRibbonPeriod.JLower.toJointBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.JLower.toJointBelow

/-- info: 'SkewRibbonPeriod.fullFibers_of_fullFiberClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fullFibers_of_fullFiberClass

/-- info: 'SkewRibbonPeriod.inOrd_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.inOrd_mul

/-- info: 'SkewRibbonPeriod.distinct_realization_of_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.distinct_realization_of_leading

/-- info: 'SkewRibbonPeriod.not_X_one_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_X_one_dvd

/-- info: 'SkewRibbonPeriod.ray_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ray_gates

/-- info: 'SkewRibbonPeriod.canonical_of_cellCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.canonical_of_cellCut

/-- info: 'SkewRibbonPeriod.not_adj_of_cellOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_adj_of_cellOnly

/-- info: 'SkewRibbonPeriod.g_le_one_cellOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.g_le_one_cellOnly

/-- info: 'SkewRibbonPeriod.hint_cellOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hint_cellOnly

/-- info: 'SkewRibbonPeriod.kappa_cellOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.kappa_cellOnly

/-- info: 'SkewRibbonPeriod.betaDet_cellOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.betaDet_cellOnly

/-- info: 'SkewRibbonPeriod.cellOnly_realization_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellOnly_realization_of

/-- info: 'SkewRibbonPeriod.aligned_reconstruction_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aligned_reconstruction_of

/-- info: 'SkewRibbonPeriod.pDeriv_ribbon_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pDeriv_ribbon_pred

/-- info: 'SkewRibbonPeriod.source_currents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_currents

/-- info: 'SkewRibbonPeriod.corner_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.corner_relation

/-- info: 'SkewRibbonPeriod.current_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.current_ratio

/-- info: 'SkewRibbonPeriod.cellOnly_currents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellOnly_currents

/-- info: 'SkewRibbonPeriod.aligned_reconstruction_of'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aligned_reconstruction_of'

/-- info: 'SkewRibbonPeriod.generator_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.generator_formula

/-- info: 'SkewRibbonPeriod.distinct_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.distinct_leading

/-- info: 'SkewRibbonPeriod.noncell_realization_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.noncell_realization_of_composite

/-- info: 'SkewRibbonPeriod.last_band_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.last_band_ratio

/-- info: 'SkewRibbonPeriod.aligned_reconstruction_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aligned_reconstruction_of_composite

/-- info: 'SkewRibbonPeriod.last_band_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.last_band_core

/-- info: 'SkewRibbonPeriod.last_band_top_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.last_band_top_fixed

/-- info: 'SkewRibbonPeriod.coframe_coeff_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coframe_coeff_of_fixed

/-- info: 'SkewRibbonPeriod.whole_cap_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.whole_cap_fine

/-- info: 'SkewRibbonPeriod.pivot_coeff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pivot_coeff_ne_zero

/-- info: 'SkewRibbonPeriod.whole_cap_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.whole_cap_product

/-- info: 'SkewRibbonPeriod.cofactor_complete_eq_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cofactor_complete_eq_hh

/-- info: 'SkewRibbonPeriod.detA_mul_srcR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.detA_mul_srcR

/-- info: 'SkewRibbonPeriod.srcR_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcR_injective

/-- info: 'SkewRibbonPeriod.trunc_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.trunc_cancel

/-- info: 'SkewRibbonPeriod.collapse_of_not_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.collapse_of_not_distinct

/-- info: 'SkewRibbonPeriod.capped_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capped_core_quotient

/-- info: 'SkewRibbonPeriod.noncell_composite_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.noncell_composite_of_lift

/-- info: 'SkewRibbonPeriod.aligned_reconstruction_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.aligned_reconstruction_of_lift

/-- info: 'SkewRibbonPeriod.Response.derivation_solve_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.derivation_solve_block

/-- info: 'SkewRibbonPeriod.Response.gradK_cap_product_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.gradK_cap_product_low

/-- info: 'SkewRibbonPeriod.cut_of_height_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cut_of_height_one

/-- info: 'SkewRibbonPeriod.row_probe_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.row_probe_heights

/-- info: 'SkewRibbonPeriod.profile_cap_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_cap_low

/-- info: 'SkewRibbonPeriod.row_probe_cap_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.row_probe_cap_low

/-- info: 'SkewRibbonPeriod.whole_parent_cap_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.whole_parent_cap_low

/-- info: 'SkewRibbonPeriod.whole_parent_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.whole_parent_cuts

/-- info: 'SkewRibbonPeriod.subboard_kernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.subboard_kernel_zero

/-- info: 'SkewRibbonPeriod.srcU_low_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcU_low_cut

/-- info: 'SkewRibbonPeriod.profile_lower_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.profile_lower_cut

/-- info: 'SkewRibbonPeriod.cap_low_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cap_low_cuts

/-- info: 'SkewRibbonPeriod.whole_parent_cuts'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.whole_parent_cuts'

/-- info: 'SkewRibbonPeriod.inner_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.inner_cuts

/-- info: 'SkewRibbonPeriod.window_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_chain

/-- info: 'SkewRibbonPeriod.window_chain_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_chain_flags

/-- info: 'SkewRibbonPeriod.adjugate_fromBlocks_zero₂₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.adjugate_fromBlocks_zero₂₁

/-- info: 'SkewRibbonPeriod.adjugate_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.adjugate_rank_one

/-- info: 'SkewRibbonPeriod.eq_of_dvd_sub_of_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eq_of_dvd_sub_of_fresh

/-- info: 'SkewRibbonPeriod.eq_of_cross_dvd_of_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eq_of_cross_dvd_of_fresh

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.aligned_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.aligned_span

/-- info: 'SkewRibbonPeriod.Response.flat_left_of_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.flat_left_of_mul

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.isLN_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.isLN_iota

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.Dlt_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.Dlt_factor

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.aligned_span_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.aligned_span_of_dvd

/-- info: 'SkewRibbonPeriod.compositionMap_mem_flatAlg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.compositionMap_mem_flatAlg

/-- info: 'SkewRibbonPeriod.whole_parent_factor_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.whole_parent_factor_aligned

/-- info: 'SkewRibbonPeriod.whole_parent_corner_factor_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.whole_parent_corner_factor_aligned

/-- info: 'SkewRibbonPeriod.Response.flat_mod_of_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.flat_mod_of_mul

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.Dlt_factor_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.Dlt_factor_mod

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.Dlt_mem_of_dvd_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.Dlt_mem_of_dvd_sub

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.aligned_span_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.aligned_span_mod

/-- info: 'SkewRibbonPeriod.Chain.win_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Chain.win_step

/-- info: 'SkewRibbonPeriod.Chain.win_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Chain.win_chain

/-- info: 'SkewRibbonPeriod.Chain.win_perm_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Chain.win_perm_mem_iff

/-- info: 'SkewRibbonPeriod.Chain.win_perm_block_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Chain.win_perm_block_mem

/-- info: 'SkewRibbonPeriod.Chain.win_chain_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Chain.win_chain_perm

/-- info: 'SkewRibbonPeriod.Response.pderiv_ne_zero_of_mem_vars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.pderiv_ne_zero_of_mem_vars

/-- info: 'SkewRibbonPeriod.Response.exists_low_frac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.exists_low_frac

/-- info: 'SkewRibbonPeriod.Response.eq_of_fixed_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.eq_of_fixed_of_dvd

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.link_band_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.link_band_mod

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.link_cap_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.link_cap_exact

/-- info: 'SkewRibbonPeriod.link_cap_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.link_cap_mark

/-- info: 'SkewRibbonPeriod.srcU_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcU_tail

/-- info: 'SkewRibbonPeriod.srcR_coeff_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcR_coeff_tail

/-- info: 'SkewRibbonPeriod.srcR_tail_natDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcR_tail_natDegree_le

/-- info: 'SkewRibbonPeriod.capProd_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capProd_coeff_zero

/-- info: 'SkewRibbonPeriod.link_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.link_trunc

/-- info: 'SkewRibbonPeriod.TruncEq.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.TruncEq.mul

/-- info: 'SkewRibbonPeriod.srcR_truncEq_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.srcR_truncEq_tail

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.links_flat_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.links_flat_mod

/-- info: 'SkewRibbonPeriod.win_jtFun_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.win_jtFun_full

/-- info: 'SkewRibbonPeriod.jtFun_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jtFun_succ

/-- info: 'SkewRibbonPeriod.jtFun_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jtFun_zero_left

/-- info: 'SkewRibbonPeriod.jtFun_zero_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jtFun_zero_below

/-- info: 'SkewRibbonPeriod.Chain.win_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Chain.win_reindex

/-- info: 'SkewRibbonPeriod.Chain.win_moved_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Chain.win_moved_mid

/-- info: 'SkewRibbonPeriod.Chain.win_moved_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Chain.win_moved_first

/-- info: 'SkewRibbonPeriod.Chain.win_moved_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Chain.win_moved_last

/-- info: 'SkewRibbonPeriod.exists_profile_of_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_profile_of_lists

/-- info: 'SkewRibbonPeriod.jt_window_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jt_window_profile

/-- info: 'SkewRibbonPeriod.win_moved_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.win_moved_full

/-- info: 'SkewRibbonPeriod.jt_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.jt_chain

/-- info: 'SkewRibbonPeriod.first_numerator_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.first_numerator_profile

/-- info: 'SkewRibbonPeriod.mid_numerator_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mid_numerator_profile

/-- info: 'SkewRibbonPeriod.last_numerator_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.last_numerator_profile

/-- info: 'SkewRibbonPeriod.chain_numerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chain_numerators

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.links_flat_mod_of_Dlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.links_flat_mod_of_Dlt

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.Dlt_list_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.Dlt_list_prod

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.Dlt_intCast_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.PivotSystem.Dlt_intCast_mul
