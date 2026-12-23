import Shields.Analysis.Complex.CircleDeformation
import NewtonBoundary.AdaptedOrders
import NewtonBoundary.SwitchingSet
import NewtonBoundary.SwitchingContinuity
import NewtonBoundary.AndreiefRep
import NewtonBoundary.Arcsine
import NewtonBoundary.ChebyshevUnfolding
import NewtonBoundary.Coalescence
import NewtonBoundary.Coalescence2
import NewtonBoundary.Completeness
import NewtonBoundary.CrossedStaircase
import NewtonBoundary.Defect
import NewtonBoundary.EdgeExistence
import NewtonBoundary.EdgeRate
import NewtonBoundary.EffectiveRank
import NewtonBoundary.EffectiveRankForward
import NewtonBoundary.EffectiveRankGeneric
import NewtonBoundary.PacketConstruction
import NewtonBoundary.MLSpectrumProduct
import NewtonBoundary.MLZeroTwo
import NewtonBoundary.MLSeparation
import NewtonBoundary.FactorialStirling
import NewtonBoundary.EdgeInequality
import NewtonBoundary.MLPowerSum
import NewtonBoundary.NonVacuity
import NewtonBoundary.JkParam
import NewtonBoundary.ZeroTransferCompact
import NewtonBoundary.ZeroTransferOpen
import NewtonBoundary.WeierstrassExpansion
import NewtonBoundary.EntireDivision
import NewtonBoundary.MittagLefflerGap
import NewtonBoundary.DiscPlacement
import NewtonBoundary.IndexAlign
import NewtonBoundary.InteriorCount
import NewtonBoundary.SubdominantGeom
import NewtonBoundary.PhiEntire
import NewtonBoundary.FaceExpansionAnalytic
import NewtonBoundary.MinimumModulus
import NewtonBoundary.MinimumModulusBands
import NewtonBoundary.ProductGrowth
import NewtonBoundary.GcdSemicontinuity
import NewtonBoundary.Expansion
import NewtonBoundary.FactorialHankel
import NewtonBoundary.Fugacity
import NewtonBoundary.Hankel
import NewtonBoundary.Hypergeometric
import NewtonBoundary.LaguerrePolya
import NewtonBoundary.Localization
import NewtonBoundary.MehlerHeine
import NewtonBoundary.MittagLeffler
import NewtonBoundary.MLSpectrum
import NewtonBoundary.StrataExhaustive
import NewtonBoundary.ResidueMoment
import NewtonBoundary.EffectiveRankLimit
import NewtonBoundary.RayDominanceGen
import NewtonBoundary.EffectiveRankConverse
import NewtonBoundary.HankelForm
import NewtonBoundary.ScaledSum
import NewtonBoundary.PolePartialFraction
import NewtonBoundary.MittagLefflerAsymptotic
import NewtonBoundary.MittagLefflerOrder
import NewtonBoundary.MittagLefflerProduct
import NewtonBoundary.MittagLefflerZeros
import NewtonBoundary.Mobius
import NewtonBoundary.MobiusDensity
import NewtonBoundary.NewtonFace
import NewtonBoundary.PacketExpansion
import NewtonBoundary.PacketFactor
import NewtonBoundary.OpeningAsymptotics
import NewtonBoundary.PencilPacket
import NewtonBoundary.Profile
import NewtonBoundary.QuadraticPacket
import NewtonBoundary.RayDominance
import NewtonBoundary.Recentering
import NewtonBoundary.ScalingLimit
import NewtonBoundary.RepeatedFactor
import NewtonBoundary.RepeatedUpper
import NewtonBoundary.Residue
import NewtonBoundary.Rouche
import NewtonBoundary.RoucheAnalytic
import NewtonBoundary.Strata
import NewtonBoundary.StrataAssembly
import NewtonBoundary.SquareRootOpening
import NewtonBoundary.Symbol
import NewtonBoundary.SymmetricBounds
import NewtonBoundary.SymmetricDerivative
import NewtonBoundary.Termination
import NewtonBoundary.Weierstrass
import NewtonBoundary.ZeroTransfer
import NewtonBoundary.MLZeroInput
import NewtonBoundary.RadiusSelection
import NewtonBoundary.HadamardConstancy
import NewtonBoundary.PhiProduct
import NewtonBoundary.OsgoodBidisc
import NewtonBoundary.OsgoodPolydisc
import NewtonBoundary.FaceExpansionPi
import NewtonBoundary.MonomialOrder
import NewtonBoundary.MonomialRestriction
import NewtonBoundary.MonomialTermination
import NewtonBoundary.MonomialStratum
import NewtonBoundary.AlignDischarge
import NewtonBoundary.SmallIndexBase

/-!
# Axiom-footprint guards

Each headline result's `#print axioms` output is pinned by `#guard_msgs`, so the build
fails if the footprint changes.  The point is regression, not documentation: a `sorry`
inserted anywhere in a dependency chain makes the footprint report `sorryAx`, and a
proof rewritten to lean on a project axiom shows the same way.  The pinned string is the
result's *actual* footprint, which for a pure `omega` or `ring` proof is shorter than
Mathlib's ambient `[propext, Classical.choice, Quot.sound]`.

Every pin below was measured, not written by hand.
-/

-- The file is one guard per pinned declaration, so its length is the count of what is pinned
-- rather than a structural problem.  `0` disables the length check rather than naming a bound,
-- which would have to be re-typed every time a guard lands.
set_option linter.style.longFile 0

namespace NewtonBoundary

-- Legacy results, guarded before this pass.
/-- info: 'NewtonBoundary.appNF_termination_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms appNF_termination_step
/-- info: 'NewtonBoundary.appNF_termination_needs_k_le_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms appNF_termination_needs_k_le_r
/-- info: 'NewtonBoundary.sinc_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sinc_eq_zero_iff
/-- info: 'NewtonBoundary.twoFactorProfile_at_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoFactorProfile_at_center
/-- info: 'NewtonBoundary.twoFactor_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoFactor_zero_iff
/-- info: 'NewtonBoundary.twoFactor_recentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoFactor_recentre
/-- info: 'NewtonBoundary.twoFactor_recentre_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoFactor_recentre_indep
/-- info: 'NewtonBoundary.appNF_step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms appNF_step_bound
/-- info: 'NewtonBoundary.appNF_step_bound_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms appNF_step_bound_sharp
/-- info: 'Shields.recurrence_of_annihilates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.recurrence_of_annihilates
/-- info: 'Shields.hankel_det_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.hankel_det_eq_zero
/-- info: 'Shields.exists_hankel_det_ne_zero_at_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_hankel_det_ne_zero_at_order
/-- info: 'NewtonBoundary.chebQ_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chebQ_root
/-- info: 'NewtonBoundary.eps_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eps_band
/-- info: 'NewtonBoundary.hEps_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hEps_zero
/-- info: 'NewtonBoundary.defect_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defect_gauge
/-- info: 'NewtonBoundary.Phi2_eq_sinc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi2_eq_sinc
/-- info: 'NewtonBoundary.Phi2_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi2_zero_iff

-- Rouché, the argument principle and Hurwitz — built here because Mathlib has none.
/-- info: 'Shields.circleIntegral_logDeriv_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_logDeriv_polynomial
/-- info: 'Shields.card_rootsIn_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.card_rootsIn_add_eq
/-- info: 'Shields.card_rootsIn_add_eq_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.card_rootsIn_add_eq_natDegree
/-- info: 'Shields.eventually_card_rootsIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eventually_card_rootsIn_eq

-- `eq:Es` and the rank-one residue sum.
/-- info: 'NewtonBoundary.two_pi_I_inv_circleIntegral_exp_div_sq_sub_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms two_pi_I_inv_circleIntegral_exp_div_sq_sub_sq
/-- info: 'NewtonBoundary.Ecal2_eq_sinh_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ecal2_eq_sinh_div
/-- info: 'NewtonBoundary.Ecal2_at_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ecal2_at_center
/-- info: 'NewtonBoundary.Ecal2_indep_of_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ecal2_indep_of_radius
/-- info: 'NewtonBoundary.twoFactorProfile_eq_contour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoFactorProfile_eq_contour
/-- info: 'NewtonBoundary.residue_sum_of_distinct_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residue_sum_of_distinct_roots

-- `lem:appNF-Andreief`.
/-- info: 'NewtonBoundary.appNF_andreief' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms appNF_andreief
/-- info: 'NewtonBoundary.appNF_andreief_of_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms appNF_andreief_of_differentiableOn
/-- info: 'NewtonBoundary.taylorCoeff_satisfies_hc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms taylorCoeff_satisfies_hc

-- `lem:appNF-face-expansion`.
/-- info: 'NewtonBoundary.face_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms face_expansion
/-- info: 'NewtonBoundary.face_expansion_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms face_expansion_scaled
/-- info: 'NewtonBoundary.exists_weight_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_weight_gap
/-- info: 'NewtonBoundary.ratio_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ratio_expansion

-- `eq:appNF-Jk` and `lem:appNF-collision`.
/-- info: 'NewtonBoundary.circleIntegrablePow_profileIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegrablePow_profileIntegrand
/-- info: 'NewtonBoundary.residue_sum_of_distinct_roots_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residue_sum_of_distinct_roots_poly
/-- info: 'NewtonBoundary.circleIntegralPow_monomial_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegralPow_monomial_profile
/-- info: 'NewtonBoundary.Jk_eq_residue_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_eq_residue_sum
/-- info: 'NewtonBoundary.Jk_contour_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_contour_independent
/-- info: 'NewtonBoundary.Jk_eq_zero_of_natDegree_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_eq_zero_of_natDegree_lt
/-- info: 'NewtonBoundary.Jk_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_translate
/-- info: 'NewtonBoundary.Jk_eq_zero_iff_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_eq_zero_iff_translate

-- `eq:appNF-factorial-hankel`.
/-- info: 'Shields.det_factHankel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_factHankel
/-- info: 'Shields.det_factHankel_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_factHankel_ne_zero

-- the converse of `lem:appNF-effective-rank`.
/-- info: 'NewtonBoundary.det_antiTriangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_antiTriangular
/-- info: 'NewtonBoundary.det_antiTriangular_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_antiTriangular_ne_zero
/-- info: 'NewtonBoundary.exists_unique_strict_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_unique_strict_max
/-- info: 'NewtonBoundary.eq_zero_of_confluent_annihilates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_zero_of_confluent_annihilates
/-- info: 'NewtonBoundary.det_confVandermonde_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_confVandermonde_ne_zero
/-- info: 'Shields.det_mul_eq_sum_increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_mul_eq_sum_increasing
/-- info: 'NewtonBoundary.det_mul_mul_eq_sum_increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_mul_mul_eq_sum_increasing
/-- info: 'NewtonBoundary.det_submatrix_eq_zero_of_blockCount_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_submatrix_eq_zero_of_blockCount_ne
/-- info: 'NewtonBoundary.det_mul_mul_eq_sum_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_mul_mul_eq_sum_matching
/-- info: 'NewtonBoundary.appNF_leading_coeff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms appNF_leading_coeff_ne_zero

-- `cor:appNF-zero-transfer` and the reality half of `cor:appNF-LP`.
/-- info: 'Shields.zero_transfer_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.zero_transfer_disc
/-- info: 'Shields.zero_transfer_disc_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.zero_transfer_disc_normalized
/-- info: 'Shields.exists_radius_card_rootsIn_eq_rootMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_radius_card_rootsIn_eq_rootMultiplicity
/-- info: 'Shields.exists_radius_card_rootsIn_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_radius_card_rootsIn_eq_one
/-- info: 'Shields.im_eq_zero_of_eval_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.im_eq_zero_of_eval_eq_zero

-- `thm:ML-spectrum`: root-of-unity filtering and the two-term zero pattern.
/-- info: 'NewtonBoundary.Phi_root_unity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_root_unity
/-- info: 'NewtonBoundary.mlRoot_two_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlRoot_two_term
/-- info: 'NewtonBoundary.two_term_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_term_zero_iff
/-- info: 'NewtonBoundary.mlGap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlGap_pos
/-- info: 'NewtonBoundary.norm_mlRoot_mul_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_mlRoot_mul_exp_le

-- `eq:repeated-exterior`.
/-- info: 'NewtonBoundary.faceProfile_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms faceProfile_one
/-- info: 'NewtonBoundary.faceProfile_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms faceProfile_one_div
/-- info: 'NewtonBoundary.faceProfile_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms faceProfile_top
/-- info: 'NewtonBoundary.faceProfile_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms faceProfile_pred
/-- info: 'NewtonBoundary.faceProfile_pred_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms faceProfile_pred_div
/-- info: 'NewtonBoundary.faceProfile_pred_div_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms faceProfile_pred_div_of_even
/-- info: 'NewtonBoundary.faceProfile_pred_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms faceProfile_pred_two
/-- info: 'NewtonBoundary.mlSeries_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlSeries_zero
/-- info: 'NewtonBoundary.Phi_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_zero

-- `rem:fugacity-transport`.
/-- info: 'NewtonBoundary.fugacity_linearization_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fugacity_linearization_exact
/-- info: 'NewtonBoundary.fugacity_scaling_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fugacity_scaling_increment
/-- info: 'NewtonBoundary.fugacity_singular_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fugacity_singular_at_zero

-- `thm:chebyshev-unfolding` and `cor:Cheb-sinc`.
/-- info: 'NewtonBoundary.pencil_denominator_eq_chebyshev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencil_denominator_eq_chebyshev
/-- info: 'NewtonBoundary.cheb_generating_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cheb_generating_tsum
/-- info: 'NewtonBoundary.chebQ_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chebQ_eq_zero_iff
/-- info: 'NewtonBoundary.card_chebQ_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_chebQ_zeros
/-- info: 'NewtonBoundary.tendsto_chebQ_sinc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_chebQ_sinc

-- `thm:square-root-opening`: the Toeplitz defect.
/-- info: 'NewtonBoundary.defect_expCoeff_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defect_expCoeff_of_normalized
/-- info: 'NewtonBoundary.mobius_radius_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mobius_radius_sq
/-- info: 'NewtonBoundary.defect_exact_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defect_exact_transverse
/-- info: 'NewtonBoundary.defect_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defect_mass_bound
/-- info: 'NewtonBoundary.four_sqrt_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_sqrt_defect
/-- info: 'NewtonBoundary.defect_crossed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defect_crossed

-- `cor:Newton-strata`.
/-- info: 'NewtonBoundary.strata_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strata_quadratic
/-- info: 'NewtonBoundary.mlSeries_eq_mittagLeffler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlSeries_eq_mittagLeffler
/-- info: 'NewtonBoundary.strata_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strata_transverse
/-- info: 'NewtonBoundary.strata_coalescence_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strata_coalescence_two

-- Rouché and the argument principle for ANALYTIC functions — absent from Mathlib.
/-- info: 'Shields.zeroCount_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.zeroCount_add_eq
/-- info: 'Shields.zeroCount_add_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.zeroCount_add_eq_one
/-- info: 'Shields.circleIntegral_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_logDeriv
/-- info: 'Shields.eventually_zeroCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eventually_zeroCount_eq
/-- info: 'Shields.exists_zeroFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_zeroFactor

-- analytic Weierstrass preparation, with holomorphic parameter dependence.
/-- info: 'Shields.circleIntegral_pow_mul_logDeriv_of_zeroFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_pow_mul_logDeriv_of_zeroFactor
/-- info: 'Shields.exists_analytic_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_analytic_preparation
/-- info: 'Shields.differentiableOn_coeff_insideFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.differentiableOn_coeff_insideFactor
/-- info: 'Shields.exists_differentiableOn_analytic_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_differentiableOn_analytic_preparation
/-- info: 'Shields.eq_X_pow_of_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eq_X_pow_of_preparation

-- analytic packets: power sums and symmetric functions.
/-- info: 'Shields.PacketFactor.circleIntegral_pow_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.PacketFactor.circleIntegral_pow_logDeriv
/-- info: 'Shields.AnalyticPacket.circleIntegral_pow_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.AnalyticPacket.circleIntegral_pow_logDeriv
/-- info: 'Shields.tendsto_esymmC_of_tendsto_psum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.tendsto_esymmC_of_tendsto_psum
/-- info: 'Shields.exists_monic_analytic_preparation_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_monic_analytic_preparation_packet
/-- info: 'Shields.tendsto_packetPoly_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.tendsto_packetPoly_coeff

-- `eq:ML-zero-asymptotic`: existence, uniqueness and simplicity per disc.
/-- info: 'NewtonBoundary.norm_mlSub_lt_norm_mlDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_mlSub_lt_norm_mlDom
/-- info: 'NewtonBoundary.zeroCount_mlDom_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCount_mlDom_eq_one
/-- info: 'NewtonBoundary.zeroCount_mlSum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCount_mlSum_eq_one
/-- info: 'NewtonBoundary.exists_Phi_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_Phi_zero
/-- info: 'NewtonBoundary.exists_Phi_zero_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_Phi_zero_unique
/-- info: 'NewtonBoundary.eventually_exists_Phi_zero_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_exists_Phi_zero_radius

-- the Laguerre--Pólya class.
/-- info: 'Shields.isLaguerrePolyaLimit_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.isLaguerrePolyaLimit_of_tendsto
/-- info: 'Shields.isLaguerrePolyaLimit_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.isLaguerrePolyaLimit_exp
/-- info: 'Shields.exists_isLaguerrePolyaLimit_not_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_isLaguerrePolyaLimit_not_polynomial
/-- info: 'NewtonBoundary.isLaguerrePolyaLimit_edreiSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLaguerrePolyaLimit_edreiSymbol

-- `lem:mobius-quadratic-packet`: the quadratic form and the pencil count.
/-- info: 'NewtonBoundary.mobius_pencil_quadratic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mobius_pencil_quadratic_error
/-- info: 'NewtonBoundary.mobius_pencil_quadratic_of_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mobius_pencil_quadratic_of_symbol
/-- info: 'NewtonBoundary.eq_Ioo_of_frontier_subset_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_Ioo_of_frontier_subset_pair
/-- info: 'NewtonBoundary.SwitchingSet.im_eq_zero_of_multiple_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.im_eq_zero_of_multiple_root
/-- info: 'NewtonBoundary.SwitchingSet.conj_pair_of_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.conj_pair_of_norm_eq
/-- info: 'NewtonBoundary.SwitchingSet.eq_or_eq_of_minDouble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.eq_or_eq_of_minDouble
/-- info: 'NewtonBoundary.SwitchingSet.switchingSet_eq_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.switchingSet_eq_Icc
/-- info: 'NewtonBoundary.SwitchingSet.isOpen_minTie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.isOpen_minTie
/-- info: 'NewtonBoundary.SwitchingSet.switchingSet_eq_Icc_of_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.switchingSet_eq_Icc_of_conj
/-- info: 'NewtonBoundary.SwitchingSet.tendstoUniformlyOn_pencilFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.tendstoUniformlyOn_pencilFun
/-- info: 'NewtonBoundary.SwitchingSet.numerA_denomC_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.numerA_denomC_conj
/-- info: 'NewtonBoundary.SwitchingSet.numerA_denomC_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.numerA_denomC_hyp
/-- info: 'NewtonBoundary.SwitchingSet.minDouble_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingSet.minDouble_witness
/-- info: 'NewtonBoundary.model_critical_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms model_critical_separation
/-- info: 'NewtonBoundary.model_critical_localization_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms model_critical_localization_pos
/-- info: 'NewtonBoundary.zeroCount_model_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCount_model_eq_two
/-- info: 'NewtonBoundary.zeroCount_pencilAt_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCount_pencilAt_eq_two
/-- info: 'NewtonBoundary.SESymbol.norm_pencilAt_sub_model_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.norm_pencilAt_sub_model_le_sqrt

-- `thm:coalescence`: the general profile, Morse structure and positivity.
/-- info: 'NewtonBoundary.Ecal_indep_of_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ecal_indep_of_radius
/-- info: 'NewtonBoundary.Ecal_eq_residue_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ecal_eq_residue_sum
/-- info: 'NewtonBoundary.Phi_of_zero_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_of_zero_config
/-- info: 'NewtonBoundary.exists_morse_coalescence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_morse_coalescence
/-- info: 'NewtonBoundary.morse_residue_pair_removable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms morse_residue_pair_removable
/-- info: 'NewtonBoundary.ddExp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ddExp_pos
/-- info: 'NewtonBoundary.Ecal_zero_pos_of_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ecal_zero_pos_of_real
/-- info: 'NewtonBoundary.isLaguerrePolyaLimit_of_realRooted_approximants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isLaguerrePolyaLimit_of_realRooted_approximants
/-- info: 'NewtonBoundary.isLaguerrePolyaLimit_and_zeros_pos_of_posRooted_approximants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isLaguerrePolyaLimit_and_zeros_pos_of_posRooted_approximants

-- `prop:app-Newton-expansion`: the contour estimates.
/-- info: 'NewtonBoundary.norm_outer_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_outer_integral_le
/-- info: 'NewtonBoundary.exists_outer_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_outer_bound
/-- info: 'NewtonBoundary.exists_exp_substitution_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_exp_substitution_bound
/-- info: 'NewtonBoundary.vandermondeProd_local_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vandermondeProd_local_sq
/-- info: 'NewtonBoundary.norm_prod_sub_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_prod_sub_prod_le

-- `eq:arcsine`.
/-- info: 'NewtonBoundary.arcsineProb_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms arcsineProb_Icc
/-- info: 'NewtonBoundary.tendsto_nodeCountGe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_nodeCountGe
/-- info: 'NewtonBoundary.tendsto_nodeCountGt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_nodeCountGt
/-- info: 'NewtonBoundary.tendsto_rootCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_rootCount
/-- info: 'NewtonBoundary.arcsine_band_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms arcsine_band_eps
/-- info: 'NewtonBoundary.tendsto_nodeProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_nodeProb
/-- info: 'NewtonBoundary.tendsto_nodeProb_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_nodeProb_map
/-- info: 'NewtonBoundary.tendsto_nodeProb_map_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_nodeProb_map_eps

/-- info: 'NewtonBoundary.prod_sub_eq_sum_powerset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_sub_eq_sum_powerset
/-- info: 'NewtonBoundary.norm_prod_outer_local_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_prod_outer_local_le
/-- info: 'NewtonBoundary.norm_sum_powerset_sub_empty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_sum_powerset_sub_empty_le
/-- info: 'NewtonBoundary.norm_vandermondeProd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_vandermondeProd_le
/-- info: 'NewtonBoundary.exists_pos_le_norm_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pos_le_norm_of_isCompact
/-- info: 'NewtonBoundary.eventually_forall_zeroCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_forall_zeroCount_eq
/-- info: 'NewtonBoundary.eventually_forall_zeroCount_eq_of_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_forall_zeroCount_eq_of_face
/-- info: 'NewtonBoundary.norm_logDeriv_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_logDeriv_sub_le
/-- info: 'NewtonBoundary.powerSum_eq_sum_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms powerSum_eq_sum_root
/-- info: 'NewtonBoundary.norm_powerSum_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_powerSum_sub_le
/-- info: 'NewtonBoundary.powerSum_model_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms powerSum_model_one
/-- info: 'NewtonBoundary.powerSum_model_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms powerSum_model_two
/-- info: 'NewtonBoundary.norm_esymm_one_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_esymm_one_sub_le
/-- info: 'NewtonBoundary.norm_esymm_two_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_esymm_two_sub_le
/-- info: 'NewtonBoundary.esymm_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms esymm_two_eq
/-- info: 'NewtonBoundary.abs_one_sub_sq_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_one_sub_sq_sub_le
/-- info: 'NewtonBoundary.abs_sqrt_ratio_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_sqrt_ratio_sub_one_le
/-- info: 'NewtonBoundary.abs_density_mul_arcsine_inv_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_density_mul_arcsine_inv_sub_one_le
/-- info: 'NewtonBoundary.abs_density_sub_arcsine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_density_sub_arcsine_le

/-- info: 'NewtonBoundary.tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero
/-- info: 'NewtonBoundary.norm_rayTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_rayTerm
/-- info: 'NewtonBoundary.eventually_norm_rayTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_norm_rayTerm_le
/-- info: 'NewtonBoundary.eventually_raySum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_raySum_ne_zero
/-- info: 'NewtonBoundary.raySum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms raySum_ne_zero

/-- info: 'NewtonBoundary.norm_deriv_le_of_norm_le_on_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_deriv_le_of_norm_le_on_closedBall
/-- info: 'NewtonBoundary.norm_powerSum_sub_le_of_value_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_powerSum_sub_le_of_value_bound
/-- info: 'NewtonBoundary.norm_esymm_one_sub_le_of_value_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_esymm_one_sub_le_of_value_bound
/-- info: 'NewtonBoundary.norm_esymm_two_sub_le_of_value_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_esymm_two_sub_le_of_value_bound
/-- info: 'NewtonBoundary.pencil_value_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencil_value_bound
/-- info: 'NewtonBoundary.norm_esymm_pencil_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_esymm_pencil_le
/-- info: 'NewtonBoundary.profileIntegrand_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms profileIntegrand_eq_sum
/-- info: 'NewtonBoundary.circleIntegralPow_profileIntegrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegralPow_profileIntegrand_eq
/-- info: 'NewtonBoundary.circleIntegral_monomial_profile_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_monomial_profile_indep
/-- info: 'NewtonBoundary.Jk_contour_independent_of_rootsInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_contour_independent_of_rootsInside
/-- info: 'NewtonBoundary.exists_rootsInside_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rootsInside_of_isCompact
/-- info: 'NewtonBoundary.exists_uniform_contour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_uniform_contour
/-- info: 'NewtonBoundary.Jk_eq_of_uniform_contour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_eq_of_uniform_contour
/-- info: 'NewtonBoundary.appNF_LP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms appNF_LP
/-- info: 'NewtonBoundary.hasDerivAt_Ecal_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_Ecal_level
/-- info: 'NewtonBoundary.differentiableAt_Ecal_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiableAt_Ecal_level

/-- info: 'NewtonBoundary.vandermondeSq_prod_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vandermondeSq_prod_eq_sum
/-- info: 'NewtonBoundary.circleIntegralPow_vandermondeSq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegralPow_vandermondeSq_prod
/-- info: 'NewtonBoundary.circleIntegralPow_vandermondeSq_prod_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegralPow_vandermondeSq_prod_split
/-- info: 'NewtonBoundary.Dnk_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dnk_split

/-- info: 'NewtonBoundary.norm_coeffAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_coeffAt_le
/-- info: 'NewtonBoundary.summable_geometric_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_geometric_tail
/-- info: 'NewtonBoundary.norm_tsum_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_tsum_tail_le
/-- info: 'NewtonBoundary.norm_scaled_tsum_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_scaled_tsum_tail_le

/-- info: 'NewtonBoundary.tendsto_arcsine_of_tendsto_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_arcsine_of_tendsto_Ioo
/-- info: 'NewtonBoundary.tendsto_Ioo_of_tendsto_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_Ioo_of_tendsto_tail
/-- info: 'NewtonBoundary.tendsto_arcsine_of_tendsto_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_arcsine_of_tendsto_tail
/-- info: 'NewtonBoundary.abs_cdf_sub_arccos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_cdf_sub_arccos_le
/-- info: 'NewtonBoundary.tendsto_of_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_of_sqrt_bound
/-- info: 'NewtonBoundary.tendsto_arcsine_of_cdf_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_arcsine_of_cdf_estimate
/-- info: 'NewtonBoundary.radiusSq_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms radiusSq_asymptotic
/-- info: 'NewtonBoundary.critical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critical_iff
/-- info: 'NewtonBoundary.criticalPoly_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms criticalPoly_model
/-- info: 'NewtonBoundary.zeroCount_model_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCount_model_pos
/-- info: 'NewtonBoundary.zeroCount_model_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCount_model_neg
/-- info: 'NewtonBoundary.exists_zero_criticalPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_zero_criticalPoly
/-- info: 'NewtonBoundary.exists_critical_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_critical_pos
/-- info: 'NewtonBoundary.exists_critical_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_critical_neg

/-- info: 'NewtonBoundary.self_le_arcsin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms self_le_arcsin
/-- info: 'NewtonBoundary.arcsin_le_div_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms arcsin_le_div_sqrt
/-- info: 'NewtonBoundary.cos_two_arcsin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cos_two_arcsin
/-- info: 'NewtonBoundary.sin_two_arcsin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sin_two_arcsin
/-- info: 'NewtonBoundary.tendsto_two_mul_arcsin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_two_mul_arcsin
/-- info: 'NewtonBoundary.tendsto_uEval_mehler_heine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_uEval_mehler_heine
/-- info: 'NewtonBoundary.differentiableAt_circleIntegral_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiableAt_circleIntegral_level
/-- info: 'NewtonBoundary.differentiableAt_Jk_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiableAt_Jk_level

/-- info: 'NewtonBoundary.ratio_expansion_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ratio_expansion_uniform
/-- info: 'NewtonBoundary.exists_ratio_expansion_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_ratio_expansion_uniform

/-- info: 'NewtonBoundary.norm_scaled_poly_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_scaled_poly_sub_le
/-- info: 'NewtonBoundary.tendsto_scaled_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_scaled_poly

-- The doubly connected Cauchy theorem and its interpolation input, in `Shields`.
/-- info: 'Shields.exists_newton_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_newton_form
/-- info: 'Shields.exists_newton_form_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_newton_form_div
/-- info: 'Shields.circleIntegral_prod_inv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_prod_inv_eq_zero
/-- info: 'Shields.circleIntegral_cluster_deform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_cluster_deform
/-- info: 'Shields.circleIntegral_prod_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_prod_indep

/-- info: 'NewtonBoundary.PacketData.node_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.node_mem
/-- info: 'NewtonBoundary.PacketData.annulus_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.annulus_subset
/-- info: 'NewtonBoundary.PacketData.analyticOnNhd_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.analyticOnNhd_weighted
/-- info: 'NewtonBoundary.PacketData.coeff_deform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.coeff_deform
/-- info: 'NewtonBoundary.PacketData.local_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.local_indep
/-- info: 'NewtonBoundary.PacketData.local_eq_newton_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.local_eq_newton_coeff
/-- info: 'Shields.exists_newton_local_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_newton_local_value

/-- info: 'NewtonBoundary.PacketData.integrand_weight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.integrand_weight_eq
/-- info: 'NewtonBoundary.PacketData.coeff_deform_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.coeff_deform_weight
/-- info: 'NewtonBoundary.PacketData.continuousOn_F_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.continuousOn_F_sphere
/-- info: 'NewtonBoundary.PacketData.exists_dnk_split_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketData.exists_dnk_split_data

/-- info: 'NewtonBoundary.exists_rootSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rootSeq
/-- info: 'NewtonBoundary.circleIntegral_comp_sub_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_comp_sub_const
/-- info: 'Shields.circleIntegral_prod_indep_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_prod_indep_of_lt
/-- info: 'NewtonBoundary.Jk_translate_rootsInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_translate_rootsInside
/-- info: 'NewtonBoundary.Jk_eq_zero_iff_translate_rootsInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_eq_zero_iff_translate_rootsInside

/-- info: 'NewtonBoundary.prod_range_mul_eq_prod_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_range_mul_eq_prod_prod
/-- info: 'NewtonBoundary.factorial_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factorial_mul_eq
/-- info: 'NewtonBoundary.Phi_eq_hyper0F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_eq_hyper0F

/-- info: 'NewtonBoundary.circleIntegral_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_affine
/-- info: 'NewtonBoundary.circleIntegralPow_vandermondeSq_comp_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegralPow_vandermondeSq_comp_prod
/-- info: 'NewtonBoundary.local_prod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_prod_eq
/-- info: 'NewtonBoundary.norm_circleIntegralPow_vandermondeSq_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_circleIntegralPow_vandermondeSq_sub_le
/-- info: 'NewtonBoundary.norm_localSum_sub_Jk_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_localSum_sub_Jk_le
/-- info: 'NewtonBoundary.scaling_constant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scaling_constant_eq
/-- info: 'NewtonBoundary.norm_nonlocalRemainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_nonlocalRemainder_le
/-- info: 'NewtonBoundary.Dnk_eq_localSum_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dnk_eq_localSum_add
/-- info: 'NewtonBoundary.appNF_exterior_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms appNF_exterior_asymptotic

/-- info: 'NewtonBoundary.select_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_eq
/-- info: 'NewtonBoundary.select_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_gt
/-- info: 'NewtonBoundary.select_pathFlat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_pathFlat
/-- info: 'NewtonBoundary.select_powerIrregular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_powerIrregular
/-- info: 'NewtonBoundary.norm_tendsto_atTop_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_tendsto_atTop_of_lt
/-- info: 'NewtonBoundary.tendsto_selected_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_selected_coeff
/-- info: 'NewtonBoundary.tendsto_adapted_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_adapted_limit

/-- info: 'NewtonBoundary.crossedPencil_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms crossedPencil_eq
/-- info: 'NewtonBoundary.chebSeries_mul_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chebSeries_mul_pencil
/-- info: 'NewtonBoundary.staircase_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircase_coeff_eq
/-- info: 'NewtonBoundary.chebQ_eq_staircase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chebQ_eq_staircase

/-- info: 'NewtonBoundary.norm_affine_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_affine_deriv_le
/-- info: 'NewtonBoundary.norm_criticalPoly_sub_model_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_criticalPoly_sub_model_le
/-- info: 'NewtonBoundary.exists_critical_pos_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_critical_pos_rate
/-- info: 'NewtonBoundary.exists_critical_neg_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_critical_neg_rate
/-- info: 'NewtonBoundary.norm_tau_sub_inv_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_tau_sub_inv_lt

/-- info: 'NewtonBoundary.powerSum_affine_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms powerSum_affine_split
/-- info: 'NewtonBoundary.hasDerivAt_powerSum_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_powerSum_affine
/-- info: 'NewtonBoundary.powerSum_model_wide_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms powerSum_model_wide_one
/-- info: 'NewtonBoundary.powerSumDeriv_model_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms powerSumDeriv_model_one
/-- info: 'NewtonBoundary.powerSumDeriv_model_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms powerSumDeriv_model_two
/-- info: 'NewtonBoundary.norm_deriv_integrand_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_deriv_integrand_sub_le
/-- info: 'NewtonBoundary.norm_powerSumDeriv_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_powerSumDeriv_sub_le
/-- info: 'NewtonBoundary.norm_powerSumDeriv_one_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_powerSumDeriv_one_sub_le
/-- info: 'NewtonBoundary.norm_esymm_two_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_esymm_two_deriv_le

/-- info: 'NewtonBoundary.coeff_eq_zero_of_hasSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_eq_zero_of_hasSum_zero
/-- info: 'NewtonBoundary.coeff_eq_of_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_eq_of_hasSum
/-- info: 'NewtonBoundary.prod_one_sub_div_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_one_sub_div_eq
/-- info: 'NewtonBoundary.tendsto_tsum_of_monotone_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_tsum_of_monotone_le
/-- info: 'NewtonBoundary.Phi_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_hasSum
/-- info: 'NewtonBoundary.Phi_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_sums

/-- info: 'NewtonBoundary.SESymbol.packet_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.packet_affine
/-- info: 'NewtonBoundary.SESymbol.norm_packetF_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.norm_packetF_sub_le
/-- info: 'NewtonBoundary.SESymbol.norm_packetG_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.norm_packetG_sub_le
/-- info: 'NewtonBoundary.SESymbol.norm_deriv_packetF_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.norm_deriv_packetF_sub_le
/-- info: 'NewtonBoundary.SESymbol.norm_criticalPoly_pencil_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.norm_criticalPoly_pencil_le
/-- info: 'NewtonBoundary.SESymbol.exists_critical_pencil_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.exists_critical_pencil_pos
/-- info: 'NewtonBoundary.SESymbol.exists_critical_pencil_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.exists_critical_pencil_neg
/-- info: 'NewtonBoundary.SESymbol.norm_powerSumDeriv_pencil_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.norm_powerSumDeriv_pencil_one_le
/-- info: 'NewtonBoundary.SESymbol.norm_powerSumDeriv_pencil_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.norm_powerSumDeriv_pencil_two_le

/-- info: 'NewtonBoundary.tendsto_ratio_one_of_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_ratio_one_of_dist_le
/-- info: 'NewtonBoundary.tendsto_defect_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_defect_ratio
/-- info: 'NewtonBoundary.tendsto_radius_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_radius_ratio
/-- info: 'NewtonBoundary.tendsto_tau_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_tau_ratio
/-- info: 'NewtonBoundary.tendsto_width_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_width_ratio

/-- info: 'NewtonBoundary.one_le_Phi_ofReal_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_le_Phi_ofReal_of_nonpos
/-- info: 'NewtonBoundary.norm_Phi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_Phi_le
/-- info: 'NewtonBoundary.isLaguerrePolyaLimit_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLaguerrePolyaLimit_Phi
/-- info: 'NewtonBoundary.Phi_zero_pos_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_zero_pos_of_product

/-- info: 'NewtonBoundary.norm_scaled_finite_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_scaled_finite_sub_le
/-- info: 'NewtonBoundary.tendsto_scaled_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_scaled_series

/-- info: 'NewtonBoundary.tendsto_ratio_of_common_prefactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_ratio_of_common_prefactor
/-- info: 'NewtonBoundary.tendsto_repeated_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_repeated_upper
/-- info: 'NewtonBoundary.hasDerivAt_Phi_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_Phi_div
/-- info: 'NewtonBoundary.hasDerivAt_Phi_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_Phi_mul
/-- info: 'NewtonBoundary.repeated_root_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repeated_root_upper
/-- info: 'NewtonBoundary.repeated_root_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repeated_root_lower

/-- info: 'NewtonBoundary.MLSpectrumData.Phi_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.Phi_eq_zero
/-- info: 'NewtonBoundary.MLSpectrumData.zeros_real_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.zeros_real_pos
/-- info: 'NewtonBoundary.MLSpectrumData.isLP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.isLP
/-- info: 'NewtonBoundary.MLSpectrumData.tendsto_recEsymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.tendsto_recEsymm
/-- info: 'NewtonBoundary.MLSpectrumData.summable_esymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.summable_esymm
/-- info: 'NewtonBoundary.MLSpectrumData.Phi_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.Phi_sums
/-- info: 'NewtonBoundary.MLSpectrumData.factorial_div_le_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.factorial_div_le_w
/-- info: 'NewtonBoundary.MLSpectrumData.zero_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.zero_asymptotic
/-- info: 'NewtonBoundary.Phi_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_two_mul
/-- info: 'NewtonBoundary.Phi_two_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_two_ofReal
/-- info: 'NewtonBoundary.tendsto_prod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_prod_two

/-- info: 'NewtonBoundary.AdaptedStratum.eval_Ppoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdaptedStratum.eval_Ppoly
/-- info: 'NewtonBoundary.AdaptedStratum.eval_Hpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdaptedStratum.eval_Hpoly
/-- info: 'NewtonBoundary.AdaptedStratum.eventually_norm_Wn_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdaptedStratum.eventually_norm_Wn_sub_le
/-- info: 'NewtonBoundary.AdaptedStratum.norm_scaled_series_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdaptedStratum.norm_scaled_series_sub_le
/-- info: 'NewtonBoundary.AdaptedStratum.eventually_norm_Bn_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdaptedStratum.eventually_norm_Bn_sub_le
/-- info: 'NewtonBoundary.AdaptedStratum.eventually_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdaptedStratum.eventually_ratio_le
/-- info: 'NewtonBoundary.AdaptedStratum.norm_sub_adapted_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdaptedStratum.norm_sub_adapted_le
/-- info: 'NewtonBoundary.AdaptedStratum.contour_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdaptedStratum.contour_form

/-- info: 'NewtonBoundary.circleIntegral_exp_div_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_exp_div_pow
/-- info: 'NewtonBoundary.circleIntegral_exp_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_exp_mul_pow
/-- info: 'NewtonBoundary.circleIntegral_exp_mono_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_exp_mono_div
/-- info: 'NewtonBoundary.circleIntegral_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_finset_sum
/-- info: 'NewtonBoundary.residue_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residue_pole
/-- info: 'NewtonBoundary.circleIntegral_principal_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_principal_parts
/-- info: 'NewtonBoundary.confEntry_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms confEntry_add
/-- info: 'NewtonBoundary.moment_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms moment_eq_prod
/-- info: 'NewtonBoundary.sum_block_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_block_eq
/-- info: 'NewtonBoundary.momentMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms momentMatrix_eq

/-- info: 'NewtonBoundary.factEntry_eq_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factEntry_eq_cast
/-- info: 'NewtonBoundary.tendsto_scaled_gammaCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_scaled_gammaCoeff
/-- info: 'NewtonBoundary.tendsto_det_scaledBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_det_scaledBlock
/-- info: 'NewtonBoundary.det_limitBlock_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_limitBlock_ne_zero

/-- info: 'NewtonBoundary.eventually_scale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_scale_le
/-- info: 'NewtonBoundary.eventually_genSum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_genSum_ne_zero

/-- info: 'NewtonBoundary.rayRe_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rayRe_lin
/-- info: 'NewtonBoundary.rayRe_eq_norm_mul_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rayRe_eq_norm_mul_cos
/-- info: 'NewtonBoundary.countable_rayRe_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countable_rayRe_eq_zero
/-- info: 'NewtonBoundary.exists_injective_rayRe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_injective_rayRe
/-- info: 'NewtonBoundary.tendsto_scaled_gammaCoeff_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_scaled_gammaCoeff_lt
/-- info: 'NewtonBoundary.rayW_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rayW_sq
/-- info: 'NewtonBoundary.re_rayW_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms re_rayW_sq_mul
/-- info: 'NewtonBoundary.thetaEntry_div_scaleD_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thetaEntry_div_scaleD_same
/-- info: 'NewtonBoundary.thetaEntry_div_scaleD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thetaEntry_div_scaleD_eq
/-- info: 'NewtonBoundary.tendsto_quotient_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_quotient_main
/-- info: 'NewtonBoundary.tendsto_quotient_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_quotient_lt
/-- info: 'NewtonBoundary.tendsto_quotient_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_quotient_neg
/-- info: 'NewtonBoundary.exists_moment_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_moment_det_ne_zero
/-- info: 'NewtonBoundary.exists_hankel_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_hankel_det_ne_zero

/-- info: 'NewtonBoundary.Jk_eq_hankel_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_eq_hankel_det

/-- info: 'NewtonBoundary.gram_eq_hankel_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gram_eq_hankel_det
/-- info: 'NewtonBoundary.weightMoment_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weightMoment_scale
/-- info: 'NewtonBoundary.det_scale_hankel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_scale_hankel
/-- info: 'NewtonBoundary.Jk_eq_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_eq_scaled
/-- info: 'NewtonBoundary.exists_scaled_Jk_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_scaled_Jk_ne_zero
/-- info: 'NewtonBoundary.eval_nodalPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_nodalPoly
/-- info: 'NewtonBoundary.exists_principal_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_principal_parts
/-- info: 'NewtonBoundary.exists_scaled_Jk_ne_zero_of_factored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_scaled_Jk_ne_zero_of_factored

/-- info: 'Shields.hasCommonFactor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.hasCommonFactor_iff
/-- info: 'Shields.exists_bezout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_bezout
/-- info: 'Shields.isClosed_hasCommonFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.isClosed_hasCommonFactor
/-- info: 'Shields.isOpen_not_hasCommonFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.isOpen_not_hasCommonFactor
/-- info: 'NewtonBoundary.profileMoment_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms profileMoment_recurrence
/-- info: 'NewtonBoundary.Jk_eq_zero_of_commonFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Jk_eq_zero_of_commonFactor
/-- info: 'NewtonBoundary.exists_factored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_factored
/-- info: 'NewtonBoundary.exists_rootsInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rootsInside
/-- info: 'NewtonBoundary.ExposedFamily.isOpen_rEffGe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExposedFamily.isOpen_rEffGe
/-- info: 'NewtonBoundary.ExposedFamily.Jk_eq_zero_of_not_rEffGe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExposedFamily.Jk_eq_zero_of_not_rEffGe
/-- info: 'NewtonBoundary.ExposedFamily.exists_Jk_ne_zero_of_rEffGe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExposedFamily.exists_Jk_ne_zero_of_rEffGe
/-- info: 'NewtonBoundary.ExposedFamily.Jk_eq_zero_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExposedFamily.Jk_eq_zero_iff_forall
/-- info: 'NewtonBoundary.ExposedFamily.Jk_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExposedFamily.Jk_eq_zero_iff
/-- info: 'NewtonBoundary.ExposedFamily.simplePencil_rEffGe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExposedFamily.simplePencil_rEffGe

/-- info: 'NewtonBoundary.prod_range_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_range_getD
/-- info: 'NewtonBoundary.PacketHypothesis.exists_packetData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketHypothesis.exists_packetData
/-- info: 'NewtonBoundary.eq_X_sub_C_pow_of_monic_of_roots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_X_sub_C_pow_of_monic_of_roots_eq
/-- info: 'NewtonBoundary.PacketFamily.exists_packetData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketFamily.exists_packetData
/-- info: 'NewtonBoundary.PacketFamily.exists_weierstrass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketFamily.exists_weierstrass
/-- info: 'NewtonBoundary.PacketFamily.roots_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketFamily.roots_mem_ball
/-- info: 'NewtonBoundary.tendstoLocallyUniformly_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoLocallyUniformly_of_ball
/-- info: 'NewtonBoundary.MLProductData.summable_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLProductData.summable_inv
/-- info: 'NewtonBoundary.MLProductData.Phi_eq_canonicalProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLProductData.Phi_eq_canonicalProduct
/-- info: 'NewtonBoundary.MLProductData.exhaust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLProductData.exhaust
/-- info: 'NewtonBoundary.MLProductData.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLProductData.simple
/-- info: 'NewtonBoundary.MLProductData.prodLU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLProductData.prodLU
/-- info: 'NewtonBoundary.MLProductData.toData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLProductData.toData
/-- info: 'NewtonBoundary.differentiableOn_Jk_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiableOn_Jk_family
/-- info: 'NewtonBoundary.differentiableOn_Jk_family_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiableOn_Jk_family_of_ne_zero
/-- info: 'NewtonBoundary.eventually_eval_ne_zero_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_eval_ne_zero_of_compact
/-- info: 'NewtonBoundary.card_rootsIn_eq_of_disjoint_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_rootsIn_eq_of_disjoint_cover

/-- info: 'NewtonBoundary.PacketHypothesis.coeff_deform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketHypothesis.coeff_deform

/-- info: 'NewtonBoundary.filter_ball_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms filter_ball_sum
/-- info: 'NewtonBoundary.card_rootsInSet_eq_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_rootsInSet_eq_of_isOpen
/-- info: 'NewtonBoundary.PacketFamily.exists_weierstrass_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketFamily.exists_weierstrass_expansion
/-- info: 'NewtonBoundary.PacketFamily.coeff_eq_tsum_weierstrassCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PacketFamily.coeff_eq_tsum_weierstrassCoeff
/-- info: 'NewtonBoundary.differentiable_entireQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiable_entireQuot
/-- info: 'NewtonBoundary.entireQuot_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entireQuot_mul
/-- info: 'NewtonBoundary.eq_const_mul_of_entireQuot_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_const_mul_of_entireQuot_const
/-- info: 'NewtonBoundary.entireQuot_eventuallyEq_dslope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entireQuot_eventuallyEq_dslope

/-- info: 'NewtonBoundary.exists_pos_norm_one_sub_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pos_norm_one_sub_exp
/-- info: 'NewtonBoundary.norm_mlDom_ge_of_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_mlDom_ge_of_annulus
/-- info: 'NewtonBoundary.exists_threshold_Phi_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_threshold_Phi_ne_zero

/-- info: 'NewtonBoundary.norm_phiTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_phiTerm_le
/-- info: 'NewtonBoundary.differentiable_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiable_Phi
/-- info: 'NewtonBoundary.Phi_eq_mul_canonicalProduct_of_quot_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_eq_mul_canonicalProduct_of_quot_const
/-- info: 'NewtonBoundary.differentiable_entireQuot_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiable_entireQuot_Phi
/-- info: 'NewtonBoundary.norm_weierstrassCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_weierstrassCoeff_le
/-- info: 'NewtonBoundary.exists_bound_on_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_bound_on_sphere
/-- info: 'NewtonBoundary.monoWeierstrassCoeff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms monoWeierstrassCoeff_eq_zero
/-- info: 'NewtonBoundary.summable_monoValue_weierstrass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_monoValue_weierstrass
/-- info: 'NewtonBoundary.tsum_monoValue_weierstrass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsum_monoValue_weierstrass

/-- info: 'NewtonBoundary.one_le_norm_one_sub_div_of_re_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_le_norm_one_sub_div_of_re_nonpos
/-- info: 'NewtonBoundary.one_le_norm_canonicalProduct_of_re_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_le_norm_canonicalProduct_of_re_nonpos
/-- info: 'NewtonBoundary.norm_entireQuot_le_of_re_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_entireQuot_le_of_re_nonpos

/-- info: 'NewtonBoundary.norm_one_sub_div_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_one_sub_div_eq
/-- info: 'NewtonBoundary.one_le_norm_one_sub_div_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_le_norm_one_sub_div_of_le_half
/-- info: 'NewtonBoundary.norm_one_sub_div_ge_of_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_one_sub_div_ge_of_two_mul_le
/-- info: 'NewtonBoundary.norm_one_sub_div_ge_of_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_one_sub_div_ge_of_dist
/-- info: 'NewtonBoundary.log_one_sub_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms log_one_sub_ge
/-- info: 'NewtonBoundary.logFactorMinorant_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logFactorMinorant_le
/-- info: 'NewtonBoundary.logFactorMinorant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logFactorMinorant_eq
/-- info: 'NewtonBoundary.summable_farPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_farPart
/-- info: 'NewtonBoundary.summable_midPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_midPart
/-- info: 'NewtonBoundary.log_norm_canonicalProduct_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms log_norm_canonicalProduct_ge

/-- info: 'NewtonBoundary.inv_sq_le_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inv_sq_le_telescope
/-- info: 'NewtonBoundary.tsum_inv_sq_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsum_inv_sq_shift_le
/-- info: 'NewtonBoundary.band_subset_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms band_subset_range
/-- info: 'NewtonBoundary.card_band_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_band_le
/-- info: 'NewtonBoundary.tsum_farRecip_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsum_farRecip_le

/-! ### Hadamard's constancy step and `eq:Phi-product` -/

/-- info: 'NewtonBoundary.index_lt_ceil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms index_lt_ceil
/-- info: 'NewtonBoundary.exists_global_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_global_growth
/-- info: 'NewtonBoundary.summable_inv_of_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_inv_of_growth
/-- info: 'NewtonBoundary.exists_entire_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_entire_log
/-- info: 'NewtonBoundary.norm_le_of_re_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_le_of_re_le
/-- info: 'NewtonBoundary.norm_deriv_le_of_re_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_deriv_le_of_re_le
/-- info: 'NewtonBoundary.tendsto_cauchyBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_cauchyBound
/-- info: 'NewtonBoundary.tendsto_rpow_div_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_rpow_div_atTop
/-- info: 'NewtonBoundary.tendsto_rpow_mul_log_div_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_rpow_mul_log_div_atTop
/-- info: 'NewtonBoundary.eq_const_of_frequently_sphere_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_const_of_frequently_sphere_norm_le
/-- info: 'NewtonBoundary.blockIndex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockIndex_spec
/-- info: 'NewtonBoundary.exists_radius_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_ge
/-- info: 'NewtonBoundary.frequently_dist_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frequently_dist_ge_one
/-- info: 'NewtonBoundary.farPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms farPart_eq
/-- info: 'NewtonBoundary.summable_farRecip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_farRecip
/-- info: 'NewtonBoundary.tsum_farPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsum_farPart
/-- info: 'NewtonBoundary.dist_ge_of_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dist_ge_of_norm_eq
/-- info: 'NewtonBoundary.tendsto_tsum_farRecip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_tsum_farRecip
/-- info: 'NewtonBoundary.tendsto_logMax_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_logMax_div
/-- info: 'NewtonBoundary.norm_entireQuot_le_on_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_entireQuot_le_on_circle
/-- info: 'NewtonBoundary.entireQuot_Phi_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entireQuot_Phi_const
/-- info: 'NewtonBoundary.Phi_eq_canonicalProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_eq_canonicalProduct
/-- info: 'NewtonBoundary.tendsto_partialProduct_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_partialProduct_Phi
/-- info: 'NewtonBoundary.eventually_half_slope_le_of_align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_half_slope_le_of_align
/-- info: 'NewtonBoundary.exists_growth_of_align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_growth_of_align
/-- info: 'NewtonBoundary.MLZeroData.prod_of_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLZeroData.prod_of_growth
/-- info: 'NewtonBoundary.exists_growth_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_growth_two

/-! ### The monomial expansion in two variables -/

/-- info: 'NewtonBoundary.cauchyPowerSeries_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cauchyPowerSeries_apply_eq
/-- info: 'NewtonBoundary.norm_cauchyCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_cauchyCoeff_le
/-- info: 'NewtonBoundary.hasSum_cauchyCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_cauchyCoeff
/-- info: 'NewtonBoundary.differentiableOn_cauchyCoeff_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiableOn_cauchyCoeff_param
/-- info: 'NewtonBoundary.exists_biPowerSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_biPowerSeries

/-! ### The monomial expansion in `d` variables -/

/-- info: 'NewtonBoundary.summable_pi_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_pi_geometric
/-- info: 'NewtonBoundary.update_cons_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms update_cons_succ
/-- info: 'NewtonBoundary.update_zero_eq_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms update_zero_eq_cons
/-- info: 'NewtonBoundary.polyHyp_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms polyHyp_prod
/-- info: 'NewtonBoundary.polyHyp_cauchyCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms polyHyp_cauchyCoeff
/-- info: 'NewtonBoundary.exists_pi_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pi_expansion

/-! ### The face expansion in `d` parameters -/

/-- info: 'NewtonBoundary.monoWeight_support_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms monoWeight_support_finite
/-- info: 'NewtonBoundary.summable_monoValue_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_monoValue_pi
/-- info: 'NewtonBoundary.exists_pi_face_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pi_face_expansion
/-- info: 'NewtonBoundary.exists_min_monoWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_min_monoWeight
/-- info: 'NewtonBoundary.exists_face_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_face_of_support

/-! ### The orders along a monomial scaling -/

/-- info: 'NewtonBoundary.paramWeight_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramWeight_le_finite
/-- info: 'NewtonBoundary.paramWeight_eq_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramWeight_eq_finite
/-- info: 'NewtonBoundary.exists_paramOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_paramOrder
/-- info: 'NewtonBoundary.levelSum_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelSum_eq_sum
/-- info: 'NewtonBoundary.isOpen_levelSum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isOpen_levelSum_ne_zero
/-- info: 'NewtonBoundary.prod_scaled_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_scaled_eq
/-- info: 'NewtonBoundary.summable_paramMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_paramMono
/-- info: 'NewtonBoundary.hasOrder_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasOrder_scaled
/-- info: 'NewtonBoundary.exists_orders_of_monomialScaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_orders_of_monomialScaling
/-- info: 'NewtonBoundary.paramOrder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramOrder_le
/-- info: 'NewtonBoundary.exists_eq_paramOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_eq_paramOrder
/-- info: 'NewtonBoundary.hasOrder_scaledCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasOrder_scaledCoeff
/-- info: 'NewtonBoundary.MonomialStratum.toAdaptedStratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonomialStratum.toAdaptedStratum

/-! ### The order recomputed on a cancellation stratum -/

/-- info: 'NewtonBoundary.levelSum_eq_zero_of_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelSum_eq_zero_of_coeff
/-- info: 'NewtonBoundary.exists_coeff_ne_zero_of_levelSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_coeff_ne_zero_of_levelSum
/-- info: 'NewtonBoundary.levelSum_eq_sum_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelSum_eq_sum_of_support
/-- info: 'NewtonBoundary.levelSum_highPart_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelSum_highPart_self
/-- info: 'NewtonBoundary.summable_scaledMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_scaledMono
/-- info: 'NewtonBoundary.scaledCoeff_lowPart_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scaledCoeff_lowPart_eq_zero
/-- info: 'NewtonBoundary.hasOrder_scaledCoeff_of_levels_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasOrder_scaledCoeff_of_levels_below
/-- info: 'NewtonBoundary.isLeast_paramOrderOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLeast_paramOrderOn
/-- info: 'NewtonBoundary.hasOrder_scaledCoeff_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasOrder_scaledCoeff_on
/-- info: 'NewtonBoundary.paramOrder_le_paramOrderOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramOrder_le_paramOrderOn
/-- info: 'NewtonBoundary.paramOrderOn_eq_paramOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramOrderOn_eq_paramOrder
/-- info: 'NewtonBoundary.isOpen_generic_paramOrderOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isOpen_generic_paramOrderOn
/-- info: 'NewtonBoundary.levelSum_exCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levelSum_exCoeff
/-- info: 'NewtonBoundary.paramOrder_exCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramOrder_exCoeff
/-- info: 'NewtonBoundary.paramOrderOn_exCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramOrderOn_exCoeff
/-- info: 'NewtonBoundary.paramOrder_lt_paramOrderOn_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramOrder_lt_paramOrderOn_example

/-! ### The cancellation recursion terminates -/

/-- info: 'NewtonBoundary.aeval_levelPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aeval_levelPoly
/-- info: 'NewtonBoundary.isAlgebraicSet_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isAlgebraicSet_univ
/-- info: 'NewtonBoundary.zeroLocus_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroLocus_sup
/-- info: 'NewtonBoundary.IsAlgebraicSet.inter_levelSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsAlgebraicSet.inter_levelSum
/-- info: 'NewtonBoundary.IsAlgebraicSet.zeroLocus_vanishingIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsAlgebraicSet.zeroLocus_vanishingIdeal
/-- info: 'NewtonBoundary.not_strictAnti_isAlgebraicSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_strictAnti_isAlgebraicSet
/-- info: 'NewtonBoundary.not_infinite_cancellation_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_infinite_cancellation_chain
/-- info: 'NewtonBoundary.not_infinite_paramOrderOn_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_infinite_paramOrderOn_chain
/-- info: 'NewtonBoundary.codiscrete_generic_of_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms codiscrete_generic_of_analytic
/-- info: 'NewtonBoundary.inter_zeroSet_singleton_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inter_zeroSet_singleton_eq_empty
/-- info: 'NewtonBoundary.no_next_stratum_of_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_next_stratum_of_singleton
/-- info: 'NewtonBoundary.vanishingIdeal_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vanishingIdeal_univ
/-- info: 'NewtonBoundary.isPrime_vanishingIdeal_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isPrime_vanishingIdeal_univ
/-- info: 'NewtonBoundary.ringKrullDim_mvPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ringKrullDim_mvPolynomial
/-- info: 'NewtonBoundary.length_le_of_isPrime_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms length_le_of_isPrime_chain

/-! ### The cited input is satisfiable: the witness at `m = 2` -/

/-- info: 'NewtonBoundary.Phi_two_zeroTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_two_zeroTwo
/-- info: 'NewtonBoundary.Phi_two_exhaust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_two_exhaust
/-- info: 'NewtonBoundary.Phi_two_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_two_simple
/-- info: 'NewtonBoundary.mlZero_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlZero_two
/-- info: 'NewtonBoundary.rpow_zeroTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rpow_zeroTwo
/-- info: 'NewtonBoundary.mlZeroDataTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlZeroDataTwo
/-- info: 'NewtonBoundary.mlSpectrumDataTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlSpectrumDataTwo
/-- info: 'NewtonBoundary.mlZero_two_unshifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlZero_two_unshifted
/-- info: 'NewtonBoundary.abs_sub_mlZero_unshifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_sub_mlZero_unshifted
/-- info: 'NewtonBoundary.not_align_unshifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_align_unshifted

/-! ### The appendix's hypothesis bundles are inhabited -/

/-- info: 'NewtonBoundary.packetDataTwoNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packetDataTwoNodes
/-- info: 'NewtonBoundary.adaptedStratumConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adaptedStratumConst
/-- info: 'NewtonBoundary.exposedFamilyLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exposedFamilyLinear
/-- info: 'NewtonBoundary.isFaceRoots_rootsOfUnity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isFaceRoots_rootsOfUnity
/-- info: 'NewtonBoundary.packetFamilyOnePole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packetFamilyOnePole
/-- info: 'NewtonBoundary.packetHypothesisOnePole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packetHypothesisOnePole
/-- info: 'NewtonBoundary.onSlice_sliceSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onSlice_sliceSymbol
/-- info: 'NewtonBoundary.onSliceN_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onSliceN_indicator
/-- info: 'NewtonBoundary.openingRegime_oneDivSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms openingRegime_oneDivSucc
/-- info: 'NewtonBoundary.paramOrder_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramOrder_nonneg
/-- info: 'NewtonBoundary.onSlice_packetSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onSlice_packetSymbol
/-- info: 'NewtonBoundary.packetHyp_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packetHyp_witness
/-- info: 'NewtonBoundary.monomialStratumConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms monomialStratumConst

/-! ### The growth of the ML zeros, without the index alignment -/

/-- info: 'NewtonBoundary.le_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_of_gap
/-- info: 'NewtonBoundary.eventually_linear_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_linear_of_gap
/-- info: 'NewtonBoundary.exists_growth_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_growth_of_separated
/-- info: 'NewtonBoundary.exists_mlZero_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_mlZero_near
/-- info: 'NewtonBoundary.exists_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_separation
/-- info: 'NewtonBoundary.tendsto_atTop_of_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_atTop_of_zeros
/-- info: 'NewtonBoundary.exists_growth_of_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_growth_of_zeros
/-- info: 'NewtonBoundary.MLZeroData.exists_growth_of_zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLZeroData.exists_growth_of_zeroSet
/-- info: 'NewtonBoundary.MLZeroData.prod_of_zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLZeroData.prod_of_zeroSet

/-! ### The Stirling bound behind the initial segment -/

/-- info: 'NewtonBoundary.factorial_ge_stirling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factorial_ge_stirling
/-- info: 'NewtonBoundary.factorial_le_stirling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factorial_le_stirling
/-- info: 'NewtonBoundary.stirling_le_factorial_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stirling_le_factorial_ratio
/-- info: 'NewtonBoundary.MLSpectrumData.lt_w_of_pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.lt_w_of_pow_lt
/-- info: 'NewtonBoundary.MLSpectrumData.lt_rpow_w_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.lt_rpow_w_of_lt

/-! ### No zero reaches the first Rouché disc -/

/-- info: 'NewtonBoundary.firstEdge_eq_mlZero_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstEdge_eq_mlZero_sub
/-- info: 'NewtonBoundary.pi_div_sin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pi_div_sin_le
/-- info: 'NewtonBoundary.firstEdge_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstEdge_nonneg
/-- info: 'NewtonBoundary.firstEdge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstEdge_le
/-- info: 'NewtonBoundary.exp_neg_lt_sqrt_pi_div_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_neg_lt_sqrt_pi_div_exp
/-- info: 'NewtonBoundary.firstEdge_le_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstEdge_le_scaled
/-- info: 'NewtonBoundary.one_sub_pow_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_sub_pow_le_exp
/-- info: 'NewtonBoundary.firstEdge_pow_lt_factorial_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstEdge_pow_lt_factorial_ratio
/-- info: 'NewtonBoundary.firstEdge_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstEdge_four
/-- info: 'NewtonBoundary.firstEdge_four_pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstEdge_four_pow_lt
/-- info: 'NewtonBoundary.firstEdge_pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstEdge_pow_lt
/-- info: 'NewtonBoundary.MLSpectrumData.firstEdge_lt_rpow_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.firstEdge_lt_rpow_w

/-! ### The second power sum, and `m = 3` -/

/-- info: 'NewtonBoundary.recEsymm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recEsymm_zero
/-- info: 'NewtonBoundary.recEsymm_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recEsymm_succ
/-- info: 'NewtonBoundary.recEsymm_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recEsymm_one
/-- info: 'NewtonBoundary.sq_recEsymm_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sq_recEsymm_one
/-- info: 'NewtonBoundary.MLSpectrumData.sq_inv_w_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.sq_inv_w_le
/-- info: 'NewtonBoundary.MLSpectrumData.lt_rpow_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.lt_rpow_w
/-- info: 'NewtonBoundary.firstEdge_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstEdge_three_le
/-- info: 'NewtonBoundary.MLSpectrumData.firstEdge_lt_rpow_w_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.firstEdge_lt_rpow_w_three
/-- info: 'NewtonBoundary.MLSpectrumData.firstEdge_lt_rpow_w_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.firstEdge_lt_rpow_w_ge_three

/-! ### The interior zero count, off the Hadamard gap in the Taylor coefficients -/

/-- info: 'NewtonBoundary.facBlock_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms facBlock_gap
/-- info: 'NewtonBoundary.facBlock_sq_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms facBlock_sq_ge
/-- info: 'NewtonBoundary.facBlock_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms facBlock_sq_le
/-- info: 'NewtonBoundary.mlRatio_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlRatio_gap
/-- info: 'NewtonBoundary.zeroCount_Phi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCount_Phi_eq
/-- info: 'NewtonBoundary.four_mul_mlRatio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_mul_mlRatio_le
/-- info: 'NewtonBoundary.four_mul_pow_le_mlRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_mul_pow_le_mlRatio
/-- info: 'NewtonBoundary.MLSpectrumData.tendsto_w_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.tendsto_w_atTop
/-- info: 'NewtonBoundary.MLSpectrumData.zeroCount_eq_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.zeroCount_eq_of_split
/-- info: 'NewtonBoundary.zeroCount_Phi_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCount_Phi_pow
/-- info: 'NewtonBoundary.MLSpectrumData.w_lt_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.w_lt_pow
/-- info: 'NewtonBoundary.MLSpectrumData.pow_le_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.pow_le_w
/-- info: 'NewtonBoundary.cos_sub_cos_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cos_sub_cos_ge
/-- info: 'NewtonBoundary.norm_mlSub_le_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_mlSub_le_geom
/-- info: 'NewtonBoundary.mlZero_add_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlZero_add_lt
/-- info: 'NewtonBoundary.lt_mlZero_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lt_mlZero_sub
/-- info: 'NewtonBoundary.MLSpectrumData.rpow_w_lt_mlZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.rpow_w_lt_mlZero
/-- info: 'NewtonBoundary.MLSpectrumData.mlZero_lt_rpow_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.mlZero_lt_rpow_w
/-- info: 'NewtonBoundary.exponent_le_of_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exponent_le_of_index
/-- info: 'NewtonBoundary.norm_mlSub_le_geom_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_mlSub_le_geom_circle
/-- info: 'NewtonBoundary.norm_mlSub_lt_norm_mlDom_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_mlSub_lt_norm_mlDom_geom
/-- info: 'NewtonBoundary.existsUnique_Phi_zero_disc_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_Phi_zero_disc_geom
/-- info: 'NewtonBoundary.Phi_ne_zero_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_ne_zero_gap
/-- info: 'NewtonBoundary.exists_real_zero_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_real_zero_disc
/-- info: 'NewtonBoundary.MLSpectrumData.align_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_step
/-- info: 'NewtonBoundary.MLSpectrumData.align_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_base
/-- info: 'NewtonBoundary.MLSpectrumData.align_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_from
/-- info: 'NewtonBoundary.MLSpectrumData.align_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_of
/-- info: 'NewtonBoundary.MLSpectrumData.align_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_eventually

/-- info: 'NewtonBoundary.cos_pi_div_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cos_pi_div_ge
/-- info: 'NewtonBoundary.two_div_le_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_div_le_sin
/-- info: 'NewtonBoundary.sin_two_pi_div_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sin_two_pi_div_eq
/-- info: 'NewtonBoundary.index_gap_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms index_gap_ge
/-- info: 'NewtonBoundary.index_circ_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms index_circ_ge
/-- info: 'NewtonBoundary.rate_mul_mlZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rate_mul_mlZero
/-- info: 'NewtonBoundary.rate_mul_rho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rate_mul_rho
/-- info: 'NewtonBoundary.rate_mlZero_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rate_mlZero_ge
/-- info: 'NewtonBoundary.rate_mlZero_succ_sub_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rate_mlZero_succ_sub_ge
/-- info: 'NewtonBoundary.exp_neg_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_neg_lt
/-- info: 'NewtonBoundary.exp_gap_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_gap_gt
/-- info: 'NewtonBoundary.exp_circ_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_circ_gt
/-- info: 'NewtonBoundary.exp_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_half_lt
/-- info: 'NewtonBoundary.rho_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rho_pos
/-- info: 'NewtonBoundary.rho_mul_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rho_mul_sin
/-- info: 'NewtonBoundary.rho_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rho_le
/-- info: 'NewtonBoundary.side_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms side_of
/-- info: 'NewtonBoundary.critgap_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critgap_of
/-- info: 'NewtonBoundary.critcirc_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critcirc_of
/-- info: 'NewtonBoundary.MLSpectrumData.align_discharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_discharge
/-- info: 'NewtonBoundary.MLSpectrumData.align_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_holds
/-- info: 'NewtonBoundary.sin_pi_div_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sin_pi_div_lb
/-- info: 'NewtonBoundary.cos_pi_div_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cos_pi_div_lb
/-- info: 'NewtonBoundary.sin_pi_div_lb_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sin_pi_div_lb_pos
/-- info: 'NewtonBoundary.mlGap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlGap_eq
/-- info: 'NewtonBoundary.mlGap_mul_firstEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlGap_mul_firstEdge
/-- info: 'NewtonBoundary.gap_mul_firstEdge_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gap_mul_firstEdge_lb
/-- info: 'NewtonBoundary.crude_circle_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms crude_circle_lt
/-- info: 'NewtonBoundary.exp_three_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_three_gt
/-- info: 'NewtonBoundary.log_four_mul_sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms log_four_mul_sub_lt
/-- info: 'NewtonBoundary.mlCircleThreshold_lt_firstEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlCircleThreshold_lt_firstEdge
/-- info: 'NewtonBoundary.mlThreshold_lt_firstEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlThreshold_lt_firstEdge
/-- info: 'NewtonBoundary.rate_small_gap_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rate_small_gap_ge
/-- info: 'NewtonBoundary.rate_small_circ_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rate_small_circ_ge
/-- info: 'NewtonBoundary.side_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms side_small
/-- info: 'NewtonBoundary.critgap_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critgap_small
/-- info: 'NewtonBoundary.critcirc_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critcirc_small
/-- info: 'NewtonBoundary.first_disc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_disc_zero
/-- info: 'NewtonBoundary.MLSpectrumData.abs_rpow_w_zero_sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.abs_rpow_w_zero_sub_lt
/-- info: 'NewtonBoundary.MLSpectrumData.le_rpow_w_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.le_rpow_w_one
/-- info: 'NewtonBoundary.MLSpectrumData.align_base_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_base_one
/-- info: 'NewtonBoundary.MLSpectrumData.align_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_small
/-- info: 'NewtonBoundary.MLSpectrumData.align_holds_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MLSpectrumData.align_holds_of_three_le

end NewtonBoundary
