import EdreiRecon.BernoulliFamily
import EdreiRecon.Condensation
import EdreiRecon.CountLaw
import EdreiRecon.DualJacobiTrudi
import EdreiRecon.Fekete
import EdreiRecon.FunctorLimit
import EdreiRecon.FiniteDepth
import EdreiRecon.FractionalCayley
import EdreiRecon.HausdorffToeplitz
import EdreiRecon.Hessenberg
import EdreiRecon.Hook4
import EdreiRecon.InfiniteParamMeasure
import EdreiRecon.InfiniteSymbol
import EdreiRecon.JacobiTrudiLGV
import EdreiRecon.LagrangeInversion
import EdreiRecon.MixedMoments
import EdreiRecon.MobiusPositivity
import EdreiRecon.PotentialTheory
import EdreiRecon.MomentToeplitz
import EdreiRecon.NoMarkov
import EdreiRecon.AffineTransport
import EdreiRecon.Pade
import EdreiRecon.ParamWeakLimit
import EdreiRecon.PolyaFrequency
import EdreiRecon.PickImage
import EdreiRecon.HerglotzReduction
import EdreiRecon.HerglotzInfinite
import EdreiRecon.SturmPencil
import EdreiRecon.AtomicExistence
import EdreiRecon.Kantorovich
import EdreiRecon.HausdorffMoments
import EdreiRecon.SkewHook
import EdreiRecon.SymbolCoefficients
import EdreiRecon.ShapeMonotone
import EdreiRecon.SuperAlphabet
import EdreiRecon.SuperHook
import EdreiRecon.ColumnPieri
import EdreiRecon.RowPieri
import EdreiRecon.XiAnalytic
import EdreiRecon.CayleyEdrei
import EdreiRecon.NoMarkovTerminal
import EdreiRecon.RigidityInfinite
import EdreiRecon.OscillationSpectrum
import EdreiRecon.TriangularCriterion
import EdreiRecon.CountLawInfinite
import EdreiRecon.CayleyNotExpRational
import EdreiRecon.ClearedQuotient
import EdreiRecon.PowerSumsUnconditional
import EdreiRecon.RieszMeasure
import EdreiRecon.TransferSpectrum
import EdreiRecon.InfiniteParamWeakLimit
import EdreiRecon.Reflection
import EdreiRecon.SymbolLogDerivative
import EdreiRecon.SymbolGeneratingFunction
import EdreiRecon.SchurBridge
import EdreiRecon.Stability
import EdreiRecon.TSystem
import EdreiRecon.TerminalAnchor
import EdreiRecon.TerminalUnbalanced
import EdreiRecon.Transfer
import EdreiRecon.WeakLimit
import EdreiRecon.EndpointNoCollapse
import EdreiRecon.XiTransform
import EdreiRecon.Packing
import EdreiRecon.EndpointOrder
import EdreiRecon.EndpointMultiplicity
import EdreiRecon.RankKPowerSums
import EdreiRecon.TruncationTransfer
import EdreiRecon.SecondDifference
import EdreiRecon.RankTotNonneg
import EdreiRecon.CriterionSpectrum

/-!
# Axiom-footprint guards

Every headline result must depend on exactly `[propext, Classical.choice, Quot.sound]`.
These are regression tests rather than documentation: a `sorry` anywhere in a dependency
chain makes `#print axioms` report `sorryAx`, `#guard_msgs` then errors, and `lake build`
fails.  Several modules carry their own guard sections as well; this file covers the
headline result of each module in one place.
-/

namespace EdreiRecon

/-- info: 'Shields.desnanot_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.desnanot_jacobi

/-- info: 'EdreiRecon.t_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t_system

/-- info: 'EdreiRecon.zero_propagation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_propagation

/-- info: 'Shields.lagrange_burmann' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.lagrange_burmann

/-- info: 'EdreiRecon.coeff_five_dhatSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_five_dhatSeries

/-- info: 'EdreiRecon.reconstruct_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reconstruct_symbol

/-- info: 'EdreiRecon.variance_defect_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms variance_defect_field

/-- info: 'EdreiRecon.bivariate_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bivariate_transform

/-- info: 'EdreiRecon.mixedMoment_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mixedMoment_dual

/-- info: 'EdreiRecon.candMinor_eq_staircaseMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candMinor_eq_staircaseMinor

/-- info: 'EdreiRecon.pow_dvd_candMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pow_dvd_candMinor

/-- info: 'EdreiRecon.normP_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normP_reflection

/-- info: 'EdreiRecon.roots_normP_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms roots_normP_reflect

/-- info: 'EdreiRecon.hessSection_rDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hessSection_rDual

/-- info: 'EdreiRecon.Q4_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q4_eq

/-- info: 'EdreiRecon.det_pencil_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_pencil_dilate

/-- info: 'EdreiRecon.coneExtend_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coneExtend_add

/-- info: 'EdreiRecon.not_exists_affine_of_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_exists_affine_of_absolutelyContinuous

/-- info: 'EdreiRecon.no_affine_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_affine_transform

/-- info: 'EdreiRecon.no_common_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_common_kernel

/-- info: 'EdreiRecon.residue_pickOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residue_pickOf

/-- info: 'EdreiRecon.norm_germ_sub_germ_le_W1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_germ_sub_germ_le_W1

/-- info: 'EdreiRecon.pgf_convPMF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pgf_convPMF

/-- info: 'EdreiRecon.pgf_countLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pgf_countLaw

/-- info: 'EdreiRecon.toeplitzMinor_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toeplitzMinor_dilate

/-- info: 'EdreiRecon.tendsto_of_tendsto_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_of_tendsto_moment

/-- info: 'EdreiRecon.exists_tendsto_empirical_of_exact_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tendsto_empirical_of_exact_powers

/-- info: 'EdreiRecon.blockMinor_three_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockMinor_three_term

/-- info: 'EdreiRecon.jacobiTrudi_pos_of_rectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_pos_of_rectangles

/-- info: 'EdreiRecon.card_hookLen_le_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_hookLen_le_ne_bot

/-- info: 'EdreiRecon.prop_app_hook4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_app_hook4

/-- info: 'EdreiRecon.cor_app_automatic_hook4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cor_app_automatic_hook4

/-- info: 'EdreiRecon.schur_three_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms schur_three_three

/-- info: 'EdreiRecon.pade_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pade_unique

/-- info: 'EdreiRecon.det_cayleyBlock_four_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_cayleyBlock_four_neg

/-- info: 'EdreiRecon.cayleySeries_not_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cayleySeries_not_rational

/-- info: 'EdreiRecon.jacobiTrudi_eq_toeplitzMinorOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_eq_toeplitzMinorOn

/-- info: 'EdreiRecon.det_pencil_eq_transferBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_pencil_eq_transferBlock

/-- info: 'EdreiRecon.minorsNonneg_transferBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minorsNonneg_transferBlock

/-- info: 'EdreiRecon.charpoly_roots_card_transferBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms charpoly_roots_card_transferBlock

/-- info: 'EdreiRecon.logistic_mem_Ioo_of_charpoly_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logistic_mem_Ioo_of_charpoly_root

/-- info: 'EdreiRecon.transfer_fugacity_coeff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transfer_fugacity_coeff_nonneg

/-- info: 'EdreiRecon.jacobiTrudi_nonneg_of_isTN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_nonneg_of_isTN

/-- info: 'EdreiRecon.isTN_of_skewJacobiTrudi_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTN_of_skewJacobiTrudi_nonneg

/-- info: 'EdreiRecon.skewJacobiTrudi_nonneg_of_isTN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewJacobiTrudi_nonneg_of_isTN

/-- info: 'EdreiRecon.tendsto_integral_abs_logPotential_empirical_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_integral_abs_logPotential_empirical_sub

/-- info: 'EdreiRecon.missing_of_tendsto_powerSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms missing_of_tendsto_powerSum

/-- info: 'EdreiRecon.missing_logPotential_of_tendsto_powerSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms missing_logPotential_of_tendsto_powerSum

/-- info: 'EdreiRecon.tendsto_of_missing_logPotential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_of_missing_logPotential

/-- info: 'EdreiRecon.eq_collapsePoint_of_staircaseMinor_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_collapsePoint_of_staircaseMinor_eq_zero

/-- info: 'EdreiRecon.tendsto_transform_terminal_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_transform_terminal_balanced

/-- info: 'EdreiRecon.xi_exterior_terminal_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xi_exterior_terminal_balanced

/-- info: 'EdreiRecon.isTN_toeplitzMat_edreiSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTN_toeplitzMat_edreiSeq

/-- info: 'EdreiRecon.minorsNonneg_toeplitzLower_geomSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minorsNonneg_toeplitzLower_geomSeq

/-- info: 'EdreiRecon.skewNonnegOfStraight_edreiSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewNonnegOfStraight_edreiSeq

/-- info: 'Shields.residue_im_eq_zero_and_re_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.residue_im_eq_zero_and_re_nonpos

/-- info: 'EdreiRecon.nonneg_of_im_pickOf_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonneg_of_im_pickOf_nonneg

/-- info: 'EdreiRecon.minorsNonneg_toeplitzLower_expSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minorsNonneg_toeplitzLower_expSeq

/-- info: 'EdreiRecon.isTN_toeplitzMat_seSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTN_toeplitzMat_seSeq

/-- info: 'EdreiRecon.skewNonnegOfStraight_seSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewNonnegOfStraight_seSeq

/-- info: 'EdreiRecon.jacobiTrudi_nonneg_of_minorsNonneg_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_nonneg_of_minorsNonneg_trunc

/-- info: 'EdreiRecon.isTN_toeplitzMat_num_of_isSEFactored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTN_toeplitzMat_num_of_isSEFactored

/-- info: 'EdreiRecon.powerSeries_edreiSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms powerSeries_edreiSeq

/-- info: 'EdreiRecon.isTN_toeplitzMat_of_isSEFactored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTN_toeplitzMat_of_isSEFactored

/-- info: 'EdreiRecon.hasSum_kernelOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_kernelOf

/-- info: 'EdreiRecon.tendsto_toProbabilityMeasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_toProbabilityMeasure_iff

/-- info: 'EdreiRecon.isJacobiTrudi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isJacobiTrudi

/-- info: 'Shields.jacobiTrudiDet_eq_skewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.jacobiTrudiDet_eq_skewSchur

/-- info: 'EdreiRecon.staircaseMinor_terminal_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_terminal_anchor

/-- info: 'EdreiRecon.terminalConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminalConst_pos

/-- info: 'EdreiRecon.balanced_collapse_candCoeffZ_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms balanced_collapse_candCoeffZ_of_spec

/-- info: 'EdreiRecon.cayley_three_collapse_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cayley_three_collapse_of_spec

/-- info: 'EdreiRecon.shiftedPole_three_collapse_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shiftedPole_three_collapse_of_spec

/-- info: 'EdreiRecon.isTN_toeplitzMat_seSeqInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTN_toeplitzMat_seSeqInf

/-- info: 'EdreiRecon.skewNonnegOfStraight_seSeqInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewNonnegOfStraight_seSeqInf

/-- info: 'EdreiRecon.isTN_toeplitzMat_numInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTN_toeplitzMat_numInf

/-- info: 'EdreiRecon.seSeqInf_of_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seSeqInf_of_eventually_zero

/-- info: 'EdreiRecon.eq_zero_of_staircaseMinor_eq_zero_numer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_zero_of_staircaseMinor_eq_zero_numer

/-- info: 'EdreiRecon.eq_zero_or_one_of_staircaseMinor_eq_zero_denom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_zero_or_one_of_staircaseMinor_eq_zero_denom

/-- info: 'EdreiRecon.tendsto_transform_terminal_numer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_transform_terminal_numer

/-- info: 'EdreiRecon.tendsto_transform_terminal_denom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_transform_terminal_denom

/-- info: 'EdreiRecon.hasSum_kernelMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_kernelMeasure

/-- info: 'EdreiRecon.kernelMeasure_toMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kernelMeasure_toMeasure

/-- info: 'EdreiRecon.isProbabilityMeasure_tauEdrei' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isProbabilityMeasure_tauEdrei

/-- info: 'EdreiRecon.tauEdrei_compl_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tauEdrei_compl_Icc

/-- info: 'EdreiRecon.kernelMeasure_tauEdrei' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kernelMeasure_tauEdrei

/-- info: 'EdreiRecon.kernelMeasure_tauEdrei_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kernelMeasure_tauEdrei_exp

/-- info: 'EdreiRecon.coeff_eq_zero_of_det_mixedStaircase_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_eq_zero_of_det_mixedStaircase_eq_zero

/-- info: 'EdreiRecon.eq_zero_of_det_mixedStaircase_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_zero_of_det_mixedStaircase_three

/-- info: 'EdreiRecon.hankel_eq_zero_of_det_mixedStaircase_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hankel_eq_zero_of_det_mixedStaircase_three

/-- info: 'EdreiRecon.coeff_mixedStaircasePoly_four_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_mixedStaircasePoly_four_one

/-- info: 'EdreiRecon.eq_zero_of_det_mixedStaircase_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_zero_of_det_mixedStaircase_four

/-- info: 'EdreiRecon.det_submatrix_momentToeplitz_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_submatrix_momentToeplitz_eq

/-- info: 'EdreiRecon.det_submatrix_momentToeplitz_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_submatrix_momentToeplitz_nonneg

/-- info: 'EdreiRecon.det_piecewise_momentToeplitz_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_piecewise_momentToeplitz_nonneg

/-- info: 'EdreiRecon.coeff_mixedStaircasePoly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_mixedStaircasePoly_nonneg

/-- info: 'EdreiRecon.coeff_eq_zero_of_det_mixedStaircase_eq_zero'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_eq_zero_of_det_mixedStaircase_eq_zero'

/-- info: 'EdreiRecon.hasProd_seSymbolNumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasProd_seSymbolNumer

/-- info: 'EdreiRecon.seSymbol_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seSymbol_eq_mul

/-- info: 'EdreiRecon.hasDerivAt_seSymbol_kernelMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_seSymbol_kernelMeasure

/-- info: 'EdreiRecon.logDeriv_seSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logDeriv_seSymbol

/-- info: 'EdreiRecon.hasDerivAt_seSymbol_oneParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_seSymbol_oneParam

/-- info: 'EdreiRecon.tendsto_approx_logPotential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_approx_logPotential

/-- info: 'EdreiRecon.eq_logPotential_of_tendsto_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_logPotential_of_tendsto_approx

/-- info: 'EdreiRecon.tendsto_approx_logPotential_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_approx_logPotential_witness

/-- info: 'EdreiRecon.potential_duality_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potential_duality_exterior

/-- info: 'EdreiRecon.eq_logPotential_ae_of_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_logPotential_ae_of_l1

/-- info: 'EdreiRecon.im_herglotzGerm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms im_herglotzGerm_pos

/-- info: 'EdreiRecon.residue_herglotzGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residue_herglotzGerm

/-- info: 'EdreiRecon.hrep_of_entirePartAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hrep_of_entirePartAffine

/-- info: 'EdreiRecon.three_of_two_of_entirePartAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_of_two_of_entirePartAffine

/-- info: 'EdreiRecon.isGF_seSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isGF_seSeq

/-- info: 'EdreiRecon.hasSum_seSeqInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_seSeqInf

/-- info: 'EdreiRecon.spectral_image_one_to_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spectral_image_one_to_three

/-- info: 'Shields.eq_affine_of_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eq_affine_of_im_nonneg

/-- info: 'Shields.eq_affine_of_neg_le_im_mul_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eq_affine_of_neg_le_im_mul_im

/-- info: 'EdreiRecon.entirePartAffine_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entirePartAffine_of_pick

/-- info: 'EdreiRecon.three_of_two_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_of_two_of_pick

/-- info: 'Shields.sq_mul_sq_im_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sq_mul_sq_im_le

/-- info: 'Shields.eq_affine_of_neg_quadratic_le_im_mul_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eq_affine_of_neg_quadratic_le_im_mul_im

/-- info: 'Shields.nonneg_slope_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.nonneg_slope_of_pick

/-- info: 'Shields.eq_affine_add_regularizedParts_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eq_affine_add_regularizedParts_of_pick

/-- info: 'Shields.neg_slope_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.neg_slope_witness

/-- info: 'EdreiRecon.candMinor_shift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candMinor_shift_zero

/-- info: 'EdreiRecon.candMinor_shift_two_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candMinor_shift_two_pos

/-- info: 'EdreiRecon.toda_candMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toda_candMinor

/-- info: 'EdreiRecon.isSturmFamily_of_candMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isSturmFamily_of_candMinor

/-- info: 'EdreiRecon.card_roots_of_candMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_roots_of_candMinor

/-- info: 'EdreiRecon.riesz_delta_empirical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms riesz_delta_empirical

/-- info: 'EdreiRecon.exists_charpoly_eq_prod_transferBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_transferBlock

/-- info: 'EdreiRecon.tendsto_tauEdreiProb_iff_tendsto_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_tauEdreiProb_iff_tendsto_moments

/-- info: 'EdreiRecon.root_mem_Ioo_sturmQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_mem_Ioo_sturmQ

/-- info: 'EdreiRecon.exists_tendsto_empirical_of_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tendsto_empirical_of_symbol

/-- info: 'EdreiRecon.three_of_two_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_of_two_infinite

/-- info: 'EdreiRecon.three_of_two_infinite_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_of_two_infinite_of_pick

/-- info: 'EdreiRecon.pencilQuotient_eq_normP'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencilQuotient_eq_normP'

/-- info: 'EdreiRecon.hausdorff3R_of_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hausdorff3R_of_measure

/-- info: 'EdreiRecon.hausdorff3_of_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hausdorff3_of_measure

/-- info: 'EdreiRecon.W1_le_transportCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms W1_le_transportCost

/-- info: 'EdreiRecon.W1_le_infTransportCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms W1_le_infTransportCost

/-- info: 'EdreiRecon.exists_clusterPt_of_carried_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_clusterPt_of_carried_Icc

/-- info: 'EdreiRecon.skewJacobiTrudi_colShape_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewJacobiTrudi_colShape_eq_sum

/-- info: 'EdreiRecon.det_submatrix_symbolWindow_succAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_submatrix_symbolWindow_succAbove

/--
info: 'EdreiRecon.oscillatoryCriterion_transferBlock_of_windowShapes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oscillatoryCriterion_transferBlock_of_windowShapes

/-- info: 'EdreiRecon.skewJacobiTrudi_colShape_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewJacobiTrudi_colShape_nonneg

/-- info: 'EdreiRecon.isGenFun_seSeqTrunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isGenFun_seSeqTrunc

/-- info: 'EdreiRecon.isGenFun_seSeqInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isGenFun_seSeqInf

/-- info: 'EdreiRecon.jacobiTrudi_mul_coeff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_mul_coeff_one

/-- info: 'EdreiRecon.shapeMonotone_of_isTN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shapeMonotone_of_isTN

/--
info: 'EdreiRecon.oscillatoryCriterion_transferBlock_of_toeplitzMinor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oscillatoryCriterion_transferBlock_of_toeplitzMinor

/-- info: 'EdreiRecon.minorsNonneg_toeplitzLower_of_initialMinors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minorsNonneg_toeplitzLower_of_initialMinors

/-- info: 'EdreiRecon.completeHom_eq_homSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completeHom_eq_homSeq

/-- info: 'EdreiRecon.elemHom_eq_elemSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elemHom_eq_elemSeq

/-- info: 'EdreiRecon.edreiSeq_eq_superHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edreiSeq_eq_superHom

/-- info: 'EdreiRecon.jacobiTrudi_eq_superSkewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_eq_superSkewSchur

/-- info: 'EdreiRecon.jacobiTrudi_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_pos_iff

/-- info: 'EdreiRecon.windowShape_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms windowShape_pos

/-- info: 'EdreiRecon.oscillatoryCriterion_transferBlock_of_hook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oscillatoryCriterion_transferBlock_of_hook

/-- info: 'EdreiRecon.oscillatoryCriterion_transferBlock_superSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oscillatoryCriterion_transferBlock_superSeq

/-- info: 'EdreiRecon.skewJacobiTrudi_eq_superSkewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewJacobiTrudi_eq_superSkewSchur

/-- info: 'EdreiRecon.skewJacobiTrudi_homog_eq_skewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewJacobiTrudi_homog_eq_skewSchur

/-- info: 'EdreiRecon.jacobiTrudi_pos_of_colLen_le_of_super' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_pos_of_colLen_le_of_super

/-- info: 'EdreiRecon.jacobiTrudi_rowDrop_nonneg_of_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_rowDrop_nonneg_of_straight

/-- info: 'EdreiRecon.skewJacobiTrudi_colShape_castSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewJacobiTrudi_colShape_castSucc

/-- info: 'EdreiRecon.skewJacobiTrudi_colShape_nonneg_of_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewJacobiTrudi_colShape_nonneg_of_straight

/-- info: 'EdreiRecon.det_eq_zero_of_zero_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_eq_zero_of_zero_block

/-- info: 'EdreiRecon.jacobiTrudi_nonneg_of_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_nonneg_of_straight

/-- info: 'EdreiRecon.extendZ_geomConv_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extendZ_geomConv_succ

/-- info: 'EdreiRecon.jacobiTrudi_geomConv_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_geomConv_eq_sum

/-- info: 'EdreiRecon.geomMinor_det_eq_zero_or_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms geomMinor_det_eq_zero_or_pow

/-- info: 'EdreiRecon.jacobiTrudi_geomConv_eq_sum_selections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jacobiTrudi_geomConv_eq_sum_selections

/-- info: 'EdreiRecon.skewJacobiTrudi_rowShape_nonneg_of_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewJacobiTrudi_rowShape_nonneg_of_straight

/-- info: 'EdreiRecon.hasSum_momentMeas_momExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_momentMeas_momExp

/-- info: 'EdreiRecon.hasSum_momentMeas_logExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_momentMeas_logExp

/-- info: 'EdreiRecon.hasSum_momentMeas_dlogExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_momentMeas_dlogExp

/-- info: 'EdreiRecon.mul_dlogExp_eq_momExp_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_dlogExp_eq_momExp_sub_one

/-- info: 'EdreiRecon.XiFun_eq_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XiFun_eq_paper

/-- info: 'EdreiRecon.isGenFun_coeff_lser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isGenFun_coeff_lser

/-- info: 'EdreiRecon.isGenFun_coeff_mser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isGenFun_coeff_mser

/-- info: 'EdreiRecon.eq_of_momentMeas_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_of_momentMeas_eq

/-- info: 'EdreiRecon.hasFPowerSeriesAt_momExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasFPowerSeriesAt_momExp

/-- info: 'EdreiRecon.hasFPowerSeriesAt_logExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasFPowerSeriesAt_logExp

/-- info: 'EdreiRecon.momentMeas_eq_of_momExp_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms momentMeas_eq_of_momExp_eventuallyEq

/-- info: 'EdreiRecon.momentMeas_eq_of_logExp_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms momentMeas_eq_of_logExp_eventuallyEq

/-- info: 'EdreiRecon.logExp_eventuallyEq_of_XiFun_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logExp_eventuallyEq_of_XiFun_eventuallyEq

/-- info: 'EdreiRecon.eq_of_XiFun_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_of_XiFun_eventuallyEq

/-- info: 'EdreiRecon.XiFun_eventuallyEq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XiFun_eventuallyEq_iff

/-- info: 'EdreiRecon.cayleyODE_cayleyFactor_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cayleyODE_cayleyFactor_pow

/-- info: 'EdreiRecon.coeff_cayleyODE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_cayleyODE

/-- info: 'EdreiRecon.eq_of_cayleyODE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_of_cayleyODE

/-- info: 'EdreiRecon.cayleyHatOf_eq_edreiSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cayleyHatOf_eq_edreiSeq

/-- info: 'EdreiRecon.rectanglesPosUpTo_cayleyHatOfZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectanglesPosUpTo_cayleyHatOfZ

/-- info: 'EdreiRecon.hhook_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hhook_all

/-- info: 'EdreiRecon.exists_noninteger_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_noninteger_all

/-- info: 'EdreiRecon.minorsNonneg_toeplitzLower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minorsNonneg_toeplitzLower_iff

/-- info: 'EdreiRecon.root_eq_collapsePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_eq_collapsePoint

/-- info: 'EdreiRecon.no_markov_of_collapsed_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_markov_of_collapsed_roots

/-- info: 'EdreiRecon.no_markov_of_terminal_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_markov_of_terminal_zeros

/-- info: 'EdreiRecon.hasSum_convCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_convCoeff

/-- info: 'EdreiRecon.hasSum_seSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_seSeq

/-- info: 'EdreiRecon.summable_seSeqInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_seSeqInf

/-- info: 'EdreiRecon.hasSum_normalized_seSeqInf_of_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_normalized_seSeqInf_of_lt_one

/-- info: 'EdreiRecon.wronskian_ode_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wronskian_ode_exp

/-- info: 'EdreiRecon.cayleySeries_not_isExpRational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cayleySeries_not_isExpRational

/-- info: 'EdreiRecon.hasFPowerSeriesAt_kernelMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasFPowerSeriesAt_kernelMeasure

/-- info: 'EdreiRecon.eq_of_kernelMeasure_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_of_kernelMeasure_eventuallyEq

/-- info: 'EdreiRecon.tauEdrei_eq_of_seSymbol_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tauEdrei_eq_of_seSymbol_eventuallyEq

/-- info: 'EdreiRecon.tauEdrei_singleton_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tauEdrei_singleton_pos

/-- info: 'EdreiRecon.seSymbol_rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seSymbol_rigid

/-- info: 'EdreiRecon.oscillatoryCriterion_oscWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oscillatoryCriterion_oscWitness

/-- info: 'EdreiRecon.not_forall_compoundPos_of_oscillatoryCriterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_forall_compoundPos_of_oscillatoryCriterion

/-- info: 'EdreiRecon.entry_pos_of_oscillatoryCriterion_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entry_pos_of_oscillatoryCriterion_two

/-- info: 'EdreiRecon.minorsPos_oscWitness_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minorsPos_oscWitness_sq

/-- info: 'EdreiRecon.exists_charpoly_eq_prod_of_minorsPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_of_minorsPos

/-- info: 'EdreiRecon.compound_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compound_pow

/-- info: 'EdreiRecon.eigenvalue_eq_of_pos_eigenvectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eigenvalue_eq_of_pos_eigenvectors

/-- info: 'EdreiRecon.exists_pos_eigenvector_of_pow_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pos_eigenvector_of_pow_pos

/-- info: 'EdreiRecon.eq_of_norm_eq_of_pow_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_of_norm_eq_of_pow_pos

/-- info: 'EdreiRecon.exists_charpoly_eq_prod_of_isOscillatory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_of_isOscillatory

/--
info: 'EdreiRecon.exists_charpoly_eq_prod_transferBlock_of_isOscillatory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_transferBlock_of_isOscillatory

/-- info: 'EdreiRecon.nearDiagPos_oscWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nearDiagPos_oscWitness

/-- info: 'EdreiRecon.det_submatrix_pow_pos_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_submatrix_pow_pos_of_chain

/-- info: 'EdreiRecon.chainPos_of_nearDiagPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chainPos_of_nearDiagPos

/-- info: 'EdreiRecon.not_forall_nearDiagPos_of_oscillatoryCriterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_forall_nearDiagPos_of_oscillatoryCriterion

/-- info: 'EdreiRecon.isOscillatory_chainWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isOscillatory_chainWitness

/-- info: 'EdreiRecon.isOscillatory_of_nearDiagPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isOscillatory_of_nearDiagPos

/-- info: 'EdreiRecon.exists_charpoly_eq_prod_of_nearDiagPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_of_nearDiagPos

/-- info: 'EdreiRecon.chainPos_iff_minorsPos_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chainPos_iff_minorsPos_pow

/-- info: 'EdreiRecon.exists_chain_of_det_pow_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_chain_of_det_pow_pos

/-- info: 'Shields.minor_three_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.minor_three_term

/-- info: 'Shields.minor_three_term_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.minor_three_term_col

/-- info: 'Shields.det_consecutive_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_consecutive_pos

/-- info: 'Shields.det_pos_of_initialPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_pos_of_initialPos

/-- info: 'Shields.det_pos_of_initialPosOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_pos_of_initialPosOn

/-- info: 'EdreiRecon.toeplitzMinor_expSeq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toeplitzMinor_expSeq_pos

/-- info: 'EdreiRecon.initialPosOn_convCoeff_expSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initialPosOn_convCoeff_expSeq

/-- info: 'EdreiRecon.isTN_of_blockMinor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTN_of_blockMinor_nonneg

/-- info: 'EdreiRecon.skewNonnegOfStraight_of_isCoeffSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms skewNonnegOfStraight_of_isCoeffSeq

/-- info: 'EdreiRecon.quasiInitialCriterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quasiInitialCriterion

/-- info: 'EdreiRecon.minorsNonneg_toeplitzLower_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minorsNonneg_toeplitzLower_iff'

/-- info: 'EdreiRecon.isTN_iff_forall_jacobiTrudi_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isTN_iff_forall_jacobiTrudi_nonneg'

/-- info: 'EdreiRecon.det_borderedMinorMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_borderedMinorMatrix_mul

/-- info: 'EdreiRecon.det_borderedMinorMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_borderedMinorMatrix

/-- info: 'EdreiRecon.det_submatrix_borderedMinorMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_submatrix_borderedMinorMatrix

/-- info: 'EdreiRecon.det_le_loBlock_mul_hiBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_le_loBlock_mul_hiBlock

/-- info: 'EdreiRecon.det_contig_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_contig_pos

/-- info: 'EdreiRecon.exists_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_span

/-- info: 'EdreiRecon.det_eq_zero_of_row_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_eq_zero_of_row_dep

/-- info: 'EdreiRecon.det_eq_zero_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_eq_zero_of_corner

/-- info: 'EdreiRecon.quasiPrincipalPos_of_oscillatoryCriterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quasiPrincipalPos_of_oscillatoryCriterion

/-- info: 'EdreiRecon.isOscillatory_of_oscillatoryCriterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isOscillatory_of_oscillatoryCriterion

/--
info: 'EdreiRecon.exists_charpoly_eq_prod_transferBlock_of_offDiag_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_transferBlock_of_offDiag_pos

/--
info: 'EdreiRecon.exists_charpoly_eq_prod_transferBlock_of_windowShapes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_transferBlock_of_windowShapes

/--
info: 'EdreiRecon.exists_charpoly_eq_prod_transferBlock_of_toeplitzMinor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_transferBlock_of_toeplitzMinor

/-- info: 'EdreiRecon.exists_charpoly_eq_prod_transferBlock_of_hook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_transferBlock_of_hook

/-- info: 'EdreiRecon.exists_charpoly_eq_prod_transferBlock_superSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_charpoly_eq_prod_transferBlock_superSeq

/-- info: 'EdreiRecon.tendsto_normalized_powerSum_of_affine_add_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_normalized_powerSum_of_affine_add_error

/-- info: 'EdreiRecon.tendsto_inv_mul_of_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_inv_mul_of_geometric

/-- info: 'EdreiRecon.exists_tendsto_empirical_of_affine_add_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tendsto_empirical_of_affine_add_error

/-- info: 'EdreiRecon.exists_tendsto_empirical_of_affine_add_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tendsto_empirical_of_affine_add_geometric

/-- info: 'EdreiRecon.exists_tendsto_empirical_of_exact_powers'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tendsto_empirical_of_exact_powers'

/-- info: 'EdreiRecon.affine_add_geometric_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affine_add_geometric_nonvacuous

/-- info: 'EdreiRecon.exists_tendsto_of_uniform_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tendsto_of_uniform_approx

/-- info: 'EdreiRecon.exists_tendsto_empirical_of_uniform_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tendsto_empirical_of_uniform_approx

/-- info: 'EdreiRecon.uniform_approx_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uniform_approx_nonvacuous

/-- info: 'EdreiRecon.exists_affine_of_geometric_secondDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_affine_of_geometric_secondDiff

/-- info: 'EdreiRecon.exists_tendsto_empirical_of_geometric_secondDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tendsto_empirical_of_geometric_secondDiff

/-- info: 'EdreiRecon.geometric_secondDiff_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms geometric_secondDiff_nonvacuous

/-- info: 'EdreiRecon.EndpointMultiplicity.rootMultiplicity_zero_candPoly'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EndpointMultiplicity.rootMultiplicity_zero_candPoly'

/-- info: 'EdreiRecon.EndpointMultiplicity.exists_normPoly_rootMultiplicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EndpointMultiplicity.exists_normPoly_rootMultiplicity

/-- info: 'EdreiRecon.tendsto_normPoly_rootMultiplicity_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_normPoly_rootMultiplicity_density

/-- info: 'EdreiRecon.tendsto_delta0_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_delta0_density

/-- info: 'EdreiRecon.EndpointOrder.order_eq_min_of_shiftPencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointOrder.order_eq_min_of_shiftPencil

/-- info: 'EdreiRecon.Packing.packing_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.packing_isLeast

/-! ### `EndpointNoCollapse` -/

/-- info: 'EdreiRecon.le_measure_singleton_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_measure_singleton_of_tendsto

/-- info: 'EdreiRecon.le_measure_singleton_of_tendsto_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_measure_singleton_of_tendsto_atom

/-- info: 'EdreiRecon.measure_singleton_le_of_noCollapseAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_singleton_le_of_noCollapseAt

/-- info: 'EdreiRecon.tendsto_measure_singleton_of_noCollapseAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_measure_singleton_of_noCollapseAt

/-- info: 'EdreiRecon.measure_Ioo_le_of_lintegral_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_Ioo_le_of_lintegral_rpow_le

/-- info: 'EdreiRecon.noCollapseAt_zero_of_lintegral_inv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noCollapseAt_zero_of_lintegral_inv_le

/-- info: 'EdreiRecon.noCollapseAt_one_of_lintegral_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noCollapseAt_one_of_lintegral_rpow_le

/-- info: 'EdreiRecon.not_noCollapseAt_uniform_shrinking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_noCollapseAt_uniform_shrinking

/-- info: 'EdreiRecon.noCollapseAt_zero_of_carried_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noCollapseAt_zero_of_carried_Ici

/-- info: 'EdreiRecon.measure_Ioo_le_of_tendsto_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_Ioo_le_of_tendsto_atoms

/-- info: 'EdreiRecon.measure_Ioo_eq_of_noCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_Ioo_eq_of_noCollapse

/-- info: 'EdreiRecon.exists_residual_probabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_residual_probabilityMeasure

/-- info: 'EdreiRecon.measure_Ioo_one_le_of_lintegral_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_Ioo_one_le_of_lintegral_rpow_le

/-- info: 'EdreiRecon.noCollapseAt_zero_of_lintegral_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noCollapseAt_zero_of_lintegral_rpow_le

end EdreiRecon
