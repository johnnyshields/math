import EdreiClass.AndreiefRep
import EdreiClass.Approximants
import EdreiClass.Band
import EdreiClass.Base
import EdreiClass.Closures
import EdreiClass.Confluence
import EdreiClass.CrossRank
import EdreiClass.Deformation
import EdreiClass.Duality
import EdreiClass.EdreiDuality
import EdreiClass.Fugacity
import EdreiClass.Hook
import EdreiClass.Increment
import EdreiClass.JacobiTrudi
import EdreiClass.LGV
import EdreiClass.LaplaceSet
import EdreiClass.LocalFactor
import EdreiClass.LogDerivLimit
import EdreiClass.LogKernel
import EdreiClass.MainTheorems
import EdreiClass.ModulusGap
import EdreiClass.BandExtension
import EdreiClass.ModelCharge
import EdreiClass.MobiusInvolution
import EdreiClass.PacketUniform
import EdreiClass.PacketInstance
import EdreiClass.Packing
import EdreiClass.Parity
import EdreiClass.Pencil
import EdreiClass.PickEdrei
import EdreiClass.PickInfinite
import EdreiClass.PickRepresentation
import EdreiClass.PoissonDensity
import EdreiClass.Potential
import EdreiClass.PowerSums
import EdreiClass.QModel
import EdreiClass.RationalOrders
import EdreiClass.SchoenbergSum
import EdreiClass.RationalSturm
import EdreiClass.Rigidity
import EdreiClass.RootConvergence
import EdreiClass.RootCount
import EdreiClass.Schur
import EdreiClass.SincEdge
import EdreiClass.Staircase
import EdreiClass.StaircaseLink
import EdreiClass.SturmArray
import EdreiClass.SuperSchur
import EdreiClass.Switching
import EdreiClass.Symbol
import EdreiClass.Terminal
import EdreiClass.TerminalAnchor
import EdreiClass.TerminalCutoff
import EdreiClass.Transfer
import EdreiClass.TwoCluster
import EdreiClass.WeakLimit
import EdreiClass.ZeroCounting
import EdreiClass.ZeroInflation

/-!
# Axiom-footprint guards

Every headline result of this development depends on exactly Mathlib's ambient footprint
`[propext, Classical.choice, Quot.sound]`, or on a shorter one where the proof needs no
choice.  A `sorry` anywhere in a dependency chain makes `#print axioms` report `sorryAx`,
`#guard_msgs` then errors, and `lake build` fails.  These guards are therefore a regression
test, not documentation: they pin the ACTUAL footprint of each result rather than the
ambient one, so a shorter proof that quietly inflates the axiom set is caught.

The results are grouped by the section of `shields-2026-edrei-spectral-classification.tex`
they discharge.
-/

namespace EdreiClass

/-! ## §2 `sec:setup-main` — staircase minors, the pencil, and the exactness of `eq:Pnk` -/

/-- info: 'EdreiClass.det_dvd_pow_of_forall_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_dvd_pow_of_forall_dvd

/-- info: 'EdreiClass.pencilDual_det_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencilDual_det_dvd

/-- info: 'EdreiClass.pencilDual_index_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pencilDual_index_ge

/-- info: 'EdreiClass.coeff_dvd_of_inv_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_dvd_of_inv_one_sub

/-- info: 'EdreiClass.pdivisible_of_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pdivisible_of_pencil

/-- info: 'EdreiClass.pencilDual_det_dvd_of_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencilDual_det_dvd_of_pencil

/-- info: 'EdreiClass.candMinor_eq_staircaseMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candMinor_eq_staircaseMinor

/-- info: 'EdreiClass.det_pencilDual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_pencilDual_eq

/-- info: 'EdreiClass.pow_dvd_candMinor_of_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pow_dvd_candMinor_of_pencil

/-- info: 'EdreiClass.natDegree_staircaseReduced_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms natDegree_staircaseReduced_le

/-- info: 'EdreiClass.SESymbol.constantCoeff_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.constantCoeff_series

/-- info: 'EdreiClass.SESymbol.coeff_one_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.coeff_one_series

/-- info: 'EdreiClass.SESymbol.dual_series_mul_evalNegHom_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.dual_series_mul_evalNegHom_series

/-- info: 'EdreiClass.SESymbol.pencilInv_mul_hpSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SESymbol.pencilInv_mul_hpSeries

/-- info: 'EdreiClass.FiniteLaw.gpVal_eq_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiniteLaw.gpVal_eq_mixture

/-- info: 'EdreiClass.det_toeplitz_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_toeplitz_scale

/-- info: 'EdreiClass.FiniteLaw.zeroSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiniteLaw.zeroSet_eq

/-! ## §3 `sec:hook` — the hook criterion and hierarchy retention -/

/-- info: 'EdreiClass.det_hookMatrix_eq_zero_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_hookMatrix_eq_zero_of_rational

/-- info: 'EdreiClass.det_hookMatrix_expCoeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_hookMatrix_expCoeff_pos

/-- info: 'EdreiClass.det_hookMatrix_rootProd_one_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_hookMatrix_rootProd_one_pos_iff

/-- info: 'EdreiClass.hook_joint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hook_joint_iff

/-- info: 'EdreiClass.hook_all_iff_not_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hook_all_iff_not_rational

/-- info: 'EdreiClass.hook_joint_all_iff_not_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hook_joint_all_iff_not_rational

/-- info: 'EdreiClass.det_hookMatrix_twoPole_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_hookMatrix_twoPole_eq_zero

/-- info: 'EdreiClass.det_hookMatrix_twoPole_two_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_hookMatrix_twoPole_two_one

/-- info: 'EdreiClass.not_forall_det_hookMatrix_pos_of_lt_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_forall_det_hookMatrix_pos_of_lt_add

/-- info: 'EdreiClass.det_mixedStaircase_mobius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_mixedStaircase_mobius

/-- info: 'EdreiClass.det_mixedStaircase_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_mixedStaircase_two

/-! ## §4 `sec:duality` — exact exterior Edrei duality -/

/-- info: 'EdreiClass.det_rev_rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_rev_rev

/-- info: 'EdreiClass.toeplitz_rev_eq_transpose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms toeplitz_rev_eq_transpose

/-- info: 'EdreiClass.toeplitz_det_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toeplitz_det_transpose

/-- info: 'EdreiClass.coeff_pencil_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_pencil_duality

/-- info: 'EdreiClass.det_staircase_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_dual

/-- info: 'EdreiClass.det_staircase_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_duality

/-- info: 'EdreiClass.det_staircase_P_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_P_duality

/-- info: 'EdreiClass.pPoly_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pPoly_duality

/-- info: 'EdreiClass.roots_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms roots_reflect

/-- info: 'EdreiClass.monicNorm_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms monicNorm_reflect

/-- info: 'EdreiClass.pPoly_selfDual_isRoot_half_of_odd_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pPoly_selfDual_isRoot_half_of_odd_natDegree

/-- info: 'EdreiClass.mobiusT_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mobiusT_involutive

/-- info: 'EdreiClass.X_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms X_duality

/-! ## §5 `sec:sturm` — degree parity, the Toda relation, and the strict Sturm array -/

/-- info: 'EdreiClass.pencilWindow_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pencilWindow_apply

/-- info: 'EdreiClass.toda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toda

/-- info: 'EdreiClass.toda_cand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toda_cand

/-- info: 'EdreiClass.staircaseMinor_eq_pencil_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_eq_pencil_factor

/-- info: 'EdreiClass.staircasePoly_order_exactly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_order_exactly

/-- info: 'EdreiClass.degree_parity_new_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms degree_parity_new_odd

/-- info: 'EdreiClass.degree_parity_new_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms degree_parity_new_even

/-- info: 'Shields.exists_strict_interlacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_strict_interlacing

/-- info: 'Shields.IsSturmFamily.card_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.IsSturmFamily.card_roots

/-- info: 'EdreiClass.SturmArray.sturm_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SturmArray.sturm_roots

/-- info: 'EdreiClass.SturmArray.sturm_interlacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SturmArray.sturm_interlacing

/-- info: 'EdreiClass.SturmArray.sturm_nonrational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SturmArray.sturm_nonrational

/-- info: 'EdreiClass.SturmArray.first_staircase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SturmArray.first_staircase

/-! ## §6 `sec:transfer` — the oscillatory exterior transfer block -/

/-- info: 'Shields.det_one_add_smul_eq_sum_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_one_add_smul_eq_sum_principal

/-- info: 'EdreiClass.det_pencil_eq_transferBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_pencil_eq_transferBlock

/-- info: 'EdreiClass.staircaseMinor_eq_transferBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_eq_transferBlock

/-- info: 'EdreiClass.det_transferBlock_symbolWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_transferBlock_symbolWindow

/-- info: 'EdreiClass.transferBlock_apply_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transferBlock_apply_mul_det

/-- info: 'EdreiClass.oscillatoryCriterion_transferBlock_of_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oscillatoryCriterion_transferBlock_of_minors

/-- info: 'EdreiClass.bijOn_fugacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bijOn_fugacity

/-- info: 'EdreiClass.staircaseMinor_eq_fugacity_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_eq_fugacity_sum

/-- info: 'EdreiClass.transfer_fugacity_coeff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transfer_fugacity_coeff_nonneg

/-- info: 'EdreiClass.multiset_eq_map_inv_of_logistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms multiset_eq_map_inv_of_logistic

/-- info: 'EdreiClass.notHermitianWitness_not_diagSymmetrizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms notHermitianWitness_not_diagSymmetrizable

/-! ## §7 `sec:exterior-asymptotics` — the Andréief representation and the root-subset expansion -/

/-- info: 'EdreiClass.det_alternant_asc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_alternant_asc

/-- info: 'EdreiClass.det_alternant_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_alternant_desc

/-- info: 'EdreiClass.det_staircase_eq_andreief' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_eq_andreief

/-- info: 'EdreiClass.amplitude_eq_residue_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms amplitude_eq_residue_free

/-- info: 'EdreiClass.det_staircase_eq_root_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_eq_root_subset

/-- info: 'EdreiClass.outer_degree_lt_neg_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outer_degree_lt_neg_one_iff

/-- info: 'EdreiClass.hpPoly_eval_of_isRoot_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hpPoly_eval_of_isRoot_C

/-! ## §8 `sec:riesz` — the exterior potential and the duality of the limiting measures -/

/-- info: 'EdreiClass.empirical_eq_map_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empirical_eq_map_reflect

/-- info: 'EdreiClass.measure_duality_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_duality_of_tendsto

/-- info: 'EdreiClass.logPotential_map_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logPotential_map_reflect

/-- info: 'EdreiClass.potential_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potential_duality

/-- info: 'Shields.logPotential_empirical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.logPotential_empirical

/-- info: 'Shields.support_subset_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.support_subset_of_tendsto

/-- info: 'EdreiClass.tendsto_potential_sub_log_norm_cobounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_potential_sub_log_norm_cobounded

/-- info: 'EdreiClass.map_reflect_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_reflect_eq_self

/-! ## §9 `sec:bands` — the sinc edge, the clock law, and the fugacity coordinate -/

/-- info: 'Shields.csinc_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.csinc_neg

/-- info: 'EdreiClass.edge_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edge_zero_iff

/-- info: 'Shields.csinc_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.csinc_eq_zero_iff

/-- info: 'EdreiClass.eventually_exists_root_near_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_exists_root_near_lattice

/-- info: 'EdreiClass.limit_zero_of_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms limit_zero_of_tendstoUniformlyOn

/-- info: 'EdreiClass.fugacity_sub_fugacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fugacity_sub_fugacity

/-! ## §10 `sec:rational` — the terminal rank and the endpoint atoms -/

/-- info: 'EdreiClass.casoratian_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms casoratian_succ

/-- info: 'EdreiClass.terminal_casoratian_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_casoratian_pow

/-- info: 'EdreiClass.terminal_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_factorization

/-- info: 'EdreiClass.terminal_case_numer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_case_numer

/-- info: 'EdreiClass.terminal_case_denom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_case_denom

/-- info: 'EdreiClass.terminal_case_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_case_balanced

/-- info: 'EdreiClass.balanced_odd_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms balanced_odd_collapse

/-- info: 'EdreiClass.pStar_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pStar_mem_Ioo

/-- info: 'EdreiClass.balanced_even_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms balanced_even_pos

/-- info: 'EdreiClass.tendsto_delta_zero_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_delta_zero_density

/-- info: 'EdreiClass.tendsto_fugacity_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_fugacity_nhdsGT_zero

/-- info: 'EdreiClass.map_atomicMix_singleton_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_atomicMix_singleton_zero

/-- info: 'EdreiClass.map_restrict_atomicMix_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_restrict_atomicMix_univ

/-- info: 'EdreiClass.map_restrict_atomicMix_singleton_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_restrict_atomicMix_singleton_zero

/-! ## §11 `sec:increments` — the geometric `q`-Edrei model -/

/-- info: 'EdreiClass.QModel.hasDerivAt_ell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QModel.hasDerivAt_ell

/-- info: 'EdreiClass.QModel.ell_strictConcaveOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QModel.ell_strictConcaveOn

/-- info: 'EdreiClass.QModel.bigL_add_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QModel.bigL_add_two_lt

/-- info: 'EdreiClass.QModel.q_band_ssubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QModel.q_band_ssubset

/-- info: 'EdreiClass.QModel.bigL_isMaxOn_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QModel.bigL_isMaxOn_unique

/-- info: 'EdreiClass.QModel.qDTrunc_selfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QModel.qDTrunc_selfDual

/-! ## Appendix B `app:rational-combinatorics` — the packing minimum and the fixed-sign expansion -/

/-- info: 'EdreiClass.Packing.sum_ceilDiv_eq_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.sum_ceilDiv_eq_packing

/-- info: 'EdreiClass.Packing.card_ge_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.card_ge_of_window

/-- info: 'EdreiClass.Packing.packing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.packing_bound

/-- info: 'EdreiClass.Packing.packing_bound_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.packing_bound_attained

/-- info: 'EdreiClass.Packing.packing_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.packing_isLeast

/-- info: 'EdreiClass.Packing.det_pencil_eq_sum_piecewise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.det_pencil_eq_sum_piecewise

/-- info: 'EdreiClass.Packing.neg_one_pow_sum_sdiff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.neg_one_pow_sum_sdiff_shift

/-- info: 'EdreiClass.Packing.order_eq_min_of_fixed_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.order_eq_min_of_fixed_sign

/-- info: 'EdreiClass.Packing.rawOrder_eq_delta0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.rawOrder_eq_delta0

/-- info: 'EdreiClass.Packing.endpoint_order_of_block_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.endpoint_order_of_block_condition

/-- info: 'EdreiClass.Packing.delta0_delta1_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packing.delta0_delta1_exclusive

/-! ## §10 `sec:rational` — the terminal anchor, the cut-off, and terminality -/

/-- info: 'EdreiClass.staircaseMinor_terminal_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_terminal_anchor

/-- info: 'EdreiClass.casoratian_terminal_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms casoratian_terminal_anchor

/-- info: 'EdreiClass.terminalConst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminalConst_eq

/-- info: 'EdreiClass.terminalConst_eq_prod_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminalConst_eq_prod_eval

/-- info: 'EdreiClass.terminalConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminalConst_pos

/-- info: 'EdreiClass.candMinor_eq_pow_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candMinor_eq_pow_mul_det

/-- info: 'EdreiClass.casoratian_rank_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms casoratian_rank_shift

/-- info: 'EdreiClass.casoratian_ratio_eq_resultant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms casoratian_ratio_eq_resultant

/-- info: 'EdreiClass.terminal_factorization_of_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_factorization_of_roots

/-- info: 'EdreiClass.terminal_case_numer_of_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_case_numer_of_roots

/-- info: 'EdreiClass.terminal_case_denom_of_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_case_denom_of_roots

/-- info: 'EdreiClass.terminal_case_balanced_of_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_case_balanced_of_roots

/-- info: 'EdreiClass.candMatrix_eq_hookMatrix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms candMatrix_eq_hookMatrix

/-- info: 'EdreiClass.candMinor_one_eq_det_hookMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candMinor_one_eq_det_hookMatrix

/-- info: 'EdreiClass.candCoeff_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candCoeff_recurrence

/-- info: 'EdreiClass.candMinor_eq_zero_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candMinor_eq_zero_of_rational

/-- info: 'EdreiClass.staircaseMinor_rational_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_rational_eq_zero

/-- info: 'EdreiClass.denom_lt_of_terminal_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms denom_lt_of_terminal_lt

/-- info: 'EdreiClass.isGreatest_nonvanishing_rank_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isGreatest_nonvanishing_rank_poly

/-! ## Gap closures — Schur polynomials, set-row Laplace, zero counting, weak limits -/

/-- info: 'Shields.schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.schur

/-- info: 'Shields.schur_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.schur_pos_iff

/-- info: 'Shields.schur_pos_iff_rowLens_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.schur_pos_iff_rowLens_length

/-- info: 'Shields.schur_eq_zero_of_lt_colLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.schur_eq_zero_of_lt_colLen

/-- info: 'Shields.schur_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.schur_rect

/-- info: 'EdreiClass.LaplaceSet.det_eq_sum_minor_mul_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LaplaceSet.det_eq_sum_minor_mul_compl

/-- info: 'EdreiClass.LaplaceSet.det_pencil_eq_sum_minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LaplaceSet.det_pencil_eq_sum_minor

/-- info: 'EdreiClass.LaplaceSet.sign_mul_minor_shiftPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LaplaceSet.sign_mul_minor_shiftPow

/-- info: 'EdreiClass.LaplaceSet.shiftPencil_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LaplaceSet.shiftPencil_eq_sum

/-- info: 'EdreiClass.LaplaceSet.order_eq_min_of_shiftPencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LaplaceSet.order_eq_min_of_shiftPencil

/-- info: 'Shields.tendsto_of_tendsto_integral_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.tendsto_of_tendsto_integral_pow

/-- info: 'Shields.tendsto_iff_tendsto_integral_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.tendsto_iff_tendsto_integral_pow

/-- info: 'Shields.eq_of_forall_integral_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eq_of_forall_integral_pow_eq

/-- info: 'Shields.exists_subseq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_subseq_tendsto

/-- info: 'EdreiClass.integral_pow_empirical_eq_psum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_pow_empirical_eq_psum

/-- info: 'EdreiClass.tendsto_empirical_of_tendsto_powerSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_empirical_of_tendsto_powerSum

/-- info: 'EdreiClass.hasDerivAt_edgeProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_edgeProfile

/-- info: 'EdreiClass.eventually_unique_root_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_unique_root_window

/-- info: 'EdreiClass.eventually_no_intruder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_no_intruder

/-- info: 'EdreiClass.eventually_root_near_lattice_indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_root_near_lattice_indexed

/-! ## Appendix A `app:uniform-asymptotics` — log kernel, deformation, confluence, approximants -/

/-- info: 'Shields.integrableOn_log_norm_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.integrableOn_log_norm_sub

/-- info: 'Shields.continuous_logKernelL1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.continuous_logKernelL1

/-- info: 'Shields.isCompact_image_logKernelL1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.isCompact_image_logKernelL1

/-- info: 'Shields.integrableOn_logPotential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.integrableOn_logPotential

/-- info: 'Shields.tendsto_integral_abs_logPotential_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.tendsto_integral_abs_logPotential_sub

/-- info: 'EdreiClass.tendsto_integral_abs_logPotential_empirical_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_integral_abs_logPotential_empirical_sub

/-- info: 'EdreiClass.det_staircase_eq_andreief_of_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_eq_andreief_of_taylor

/-- info: 'EdreiClass.det_staircase_eq_andreief_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_eq_andreief_pencil

/-- info: 'EdreiClass.exists_radius_norm_pencilFun_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_norm_pencilFun_ge

/-- info: 'EdreiClass.exists_radius_norm_pencilFun_ge_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_norm_pencilFun_ge_approx

/-- info: 'Shields.circleIntegral_deform_of_simplePoles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_deform_of_simplePoles

/-- info: 'EdreiClass.residue_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residue_cancellation

/-- info: 'EdreiClass.tendsto_det_staircase_of_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_det_staircase_of_tendstoUniformlyOn

/-- info: 'EdreiClass.local_extraction_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_extraction_rank_one

/-- info: 'EdreiClass.quadratic_cancellation_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quadratic_cancellation_limit

/-- info: 'EdreiClass.amplitude_bounds_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms amplitude_bounds_of_isCompact

/-- info: 'EdreiClass.rootProduct_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rootProduct_linear

/-- info: 'EdreiClass.leadingCoeff_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leadingCoeff_asymptotic

/-- info: 'EdreiClass.det_hankel_poly_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_hankel_poly_grid

/-- info: 'EdreiClass.tendstoUniformlyOn_iteratedDeriv_edreiHApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoUniformlyOn_iteratedDeriv_edreiHApprox

/-- info: 'EdreiClass.tendstoUniformlyOn_edreiFApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoUniformlyOn_edreiFApprox

/-- info: 'EdreiClass.eventually_half_le_norm_edreiHApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_half_le_norm_edreiHApprox

/-- info: 'EdreiClass.tendstoUniformlyOn_linTProdApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoUniformlyOn_linTProdApprox

/-- info: 'EdreiClass.tendstoUniformlyOn_expFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoUniformlyOn_expFactor

/-! ## §7/§10/App. A–B closures — even positivity, switching, packets, rational Sturm -/

/-- info: 'EdreiClass.RationalOrders.candMinor_pos_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalOrders.candMinor_pos_of_even

/-- info: 'EdreiClass.RationalOrders.candMinor_pos_of_even_rootProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalOrders.candMinor_pos_of_even_rootProd

/-- info: 'EdreiClass.RationalOrders.residualDeg_increment_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalOrders.residualDeg_increment_mem

/-- info: 'EdreiClass.RationalOrders.residualDeg_increment_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalOrders.residualDeg_increment_eq_zero_iff

/-- info: 'EdreiClass.RationalOrders.delta0_eq_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalOrders.delta0_eq_packing

/-- info: 'EdreiClass.RationalOrders.tendsto_delta0_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalOrders.tendsto_delta0_density

/-- info: 'EdreiClass.RationalOrders.residualDeg_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalOrders.residualDeg_density

/-- info: 'EdreiClass.RationalOrders.omega_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalOrders.omega_pos

/-- info: 'EdreiClass.sigma_subset_Icc_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sigma_subset_Icc_of_odd

/-- info: 'EdreiClass.sigma_inter_Ioo_eq_empty_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sigma_inter_Ioo_eq_empty_of_even

/-- info: 'EdreiClass.no_escape_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_escape_coefficients

/-- info: 'EdreiClass.not_polynomial_of_esymm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_polynomial_of_esymm_pos

/-- info: 'EdreiClass.exists_critical_point_Ioo_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_critical_point_Ioo_of_eq

/-- info: 'EdreiClass.existsUnique_critical_point_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_critical_point_of_pick

/-- info: 'EdreiClass.RationalSturm.residualDegreeInt_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalSturm.residualDegreeInt_succ

/-- info: 'EdreiClass.RationalSturm.residualDegreeInt_eq_residualDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalSturm.residualDegreeInt_eq_residualDeg

/-- info: 'EdreiClass.RationalSturm.evenRankPositive_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalSturm.evenRankPositive_rank_zero

/-- info: 'EdreiClass.RationalSturm.staircasePoly_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalSturm.staircasePoly_rank_zero

/-- info: 'EdreiClass.RationalSturm.eval_staircasePoly_eq_candMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RationalSturm.eval_staircasePoly_eq_candMinor

/-! ## Appendix B `lem:app-skew-hook` — skew and supersymmetric Schur -/

/-- info: 'Shields.skewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.skewSchur

/-- info: 'Shields.skewSchur_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.skewSchur_pos_iff

/-- info: 'Shields.skewColLen_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.skewColLen_transpose

/-- info: 'Shields.superSkewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.superSkewSchur

/-- info: 'Shields.superSkewSchur_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.superSkewSchur_pos_iff

/-- info: 'Shields.noBigRect_betaDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.noBigRect_betaDiagram

/-- info: 'Shields.indexHook_iff_blockCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.indexHook_iff_blockCondition

/-- info: 'Shields.superSkewSchur_betaDiagram_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.superSkewSchur_betaDiagram_pos_iff

/-- info: 'Shields.adm_iff_blockCondition_of_superSkewSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.adm_iff_blockCondition_of_superSkewSchur

/-! ## Appendix C `app:operators` — the finite cross-rank counterexample -/

/-- info: 'EdreiClass.CrossRank.dMinor_eq_X_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CrossRank.dMinor_eq_X_pow_mul

/-- info: 'EdreiClass.CrossRank.natDegree_pRank3_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CrossRank.natDegree_pRank3_le

/-- info: 'EdreiClass.CrossRank.cross_rank_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CrossRank.cross_rank_counterexample

/-! ## Headlines, band, rigidity, and the closed gaps -/

/-- info: 'EdreiClass.main_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_duality

/-- info: 'EdreiClass.main_duality_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_duality_measure

/-- info: 'EdreiClass.main_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_exterior

/-- info: 'EdreiClass.main_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_classification

/-- info: 'EdreiClass.isStaircaseArray_of_hook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isStaircaseArray_of_hook

/-- info: 'EdreiClass.main_classification_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_classification_rational

/-- info: 'EdreiClass.BandData.sigma_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BandData.sigma_band

/-- info: 'EdreiClass.BandData.Icc_subset_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BandData.Icc_subset_Ioo

/-- info: 'EdreiClass.BandData.pm_lt_pp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BandData.pm_lt_pp

/-- info: 'EdreiClass.dominance_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dominance_exchange

/-- info: 'EdreiClass.bandModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bandModel

/-- info: 'Shields.pick_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.pick_rigidity

/-- info: 'Shields.iteratedDeriv_two_symbolF_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.iteratedDeriv_two_symbolF_ne_zero

/-- info: 'Shields.im_pickR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.im_pickR

/-- info: 'Shields.levelFn_order_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.levelFn_order_two

/-- info: 'EdreiClass.Rigidity.phase_density_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rigidity.phase_density_pos

/-- info: 'EdreiClass.Closures.q_band_ssubset_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Closures.q_band_ssubset_attained

/-- info: 'EdreiClass.Closures.torusIntegral_deform_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Closures.torusIntegral_deform_expansion

/-- info: 'EdreiClass.Closures.circleIntegralPow_deform_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Closures.circleIntegralPow_deform_expansion

/-- info: 'Shields.toeplitzMinor_eq_jacobiTrudiDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.toeplitzMinor_eq_jacobiTrudiDet

/-- info: 'Shields.superSkewSchur_rect_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.superSkewSchur_rect_row

/-! ## Final closures: Pick-Edrei, exact counts, LGV, sinc, Weierstrass -/

/-- info: 'EdreiClass.PickEdrei.mapsUpper_edreiProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.mapsUpper_edreiProduct

/-- info: 'EdreiClass.PickEdrei.im_edreiR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.im_edreiR

/-- info: 'Shields.residue_im_eq_zero_and_re_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.residue_im_eq_zero_and_re_nonpos

/-- info: 'EdreiClass.PickEdrei.pos_of_zero_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.pos_of_zero_of_pick

/-- info: 'EdreiClass.PickEdrei.eqOn_edreiProduct_of_atomicPickData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.eqOn_edreiProduct_of_atomicPickData

/-- info: 'EdreiClass.RootCount.natDegree_pRank3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RootCount.natDegree_pRank3

/-- info: 'EdreiClass.RootCount.natDegree_pRank1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RootCount.natDegree_pRank1

/-- info: 'EdreiClass.RootCount.cross_rank_counterexample_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RootCount.cross_rank_counterexample_exact

/-- info: 'Shields.circular_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circular_rigidity

/-- info: 'EdreiClass.PowerSums.powerSum_eq_coeff_newton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PowerSums.powerSum_eq_coeff_newton

/-- info: 'EdreiClass.PowerSums.tendsto_empirical_dirac_of_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PowerSums.tendsto_empirical_dirac_of_const

/-- info: 'EdreiClass.two_cluster_eq_divSine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_cluster_eq_divSine

/-- info: 'EdreiClass.divSine_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms divSine_neg

/-- info: 'EdreiClass.edgeParam_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edgeParam_level

/-- info: 'EdreiClass.tendsto_edgeRatio_edgeProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_edgeRatio_edgeProfile

/-- info: 'Shields.sum_eq_sum_filter_of_signReversing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_eq_sum_filter_of_signReversing

/-- info: 'Shields.hPaths_sum_eq_completeHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.hPaths_sum_eq_completeHom

/-- info: 'Shields.pathWeight_spliceAt_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.pathWeight_spliceAt_mul

/-- info: 'Shields.jacobiTrudiDet_two_eq_sum_nonCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.jacobiTrudiDet_two_eq_sum_nonCrossing

/-- info: 'EdreiClass.LocalFactor.exists_packetFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalFactor.exists_packetFactor

/-- info: 'EdreiClass.LocalFactor.det_staircase_eq_root_subset_of_deformation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LocalFactor.det_staircase_eq_root_subset_of_deformation

/-- info: 'EdreiClass.LocalFactor.smallCircle_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalFactor.smallCircle_rank_one

/-! ## §11 `sec:increments` — `prop:rank-increment`, the cross-rank increment -/

/-- info: 'EdreiClass.Increment.integrable_cauchyKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.integrable_cauchyKernel

/-- info: 'EdreiClass.Increment.cauchyTransform_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.cauchyTransform_dirac

/-- info: 'EdreiClass.Increment.exteriorProd_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.exteriorProd_add_two

/-- info: 'EdreiClass.Increment.logDeriv_exteriorProd_comp_inv_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.logDeriv_exteriorProd_comp_inv_sub

/-- info: 'EdreiClass.Increment.cauchyTransform_add_two_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.cauchyTransform_add_two_sub

/-- info: 'EdreiClass.Increment.stieltjesLaw_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.stieltjesLaw_nonvacuous

/-- info: 'EdreiClass.Increment.signedIncrement_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.signedIncrement_univ

/-- info: 'EdreiClass.Increment.signedIncrement_eq_zero_of_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.signedIncrement_eq_zero_of_bands

/-- info: 'EdreiClass.Increment.signedIncrement_nonneg_of_disjoint_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Increment.signedIncrement_nonneg_of_disjoint_inner

/-- info: 'EdreiClass.Increment.cdf_lt_and_lt_cdf_of_support_ssubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.cdf_lt_and_lt_cdf_of_support_ssubset

/-- info: 'EdreiClass.Increment.not_stochasticallyLE_and_not_stochasticallyLE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Increment.not_stochasticallyLE_and_not_stochasticallyLE

/-- info: 'EdreiClass.Increment.exists_signedIncrement_pos_and_exists_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Increment.exists_signedIncrement_pos_and_exists_neg

/-- info: 'EdreiClass.Increment.support_cond_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.support_cond_Icc

/-- info: 'EdreiClass.Increment.not_stochasticallyLE_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.not_stochasticallyLE_nonvacuous

/-- info: 'EdreiClass.Increment.q_no_stochastic_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.q_no_stochastic_order

/-- info: 'EdreiClass.Increment.q_no_stochastic_order_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.q_no_stochastic_order_nonvacuous

/-- info: 'EdreiClass.PickEdrei.exists_atomicPickData_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.exists_atomicPickData_of_pick

/-- info: 'EdreiClass.PickEdrei.eqOn_edreiProduct_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.eqOn_edreiProduct_of_pick

/-- info: 'EdreiClass.PickEdrei.edreiR_eq_affine_add_principalParts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.edreiR_eq_affine_add_principalParts

/-- info: 'EdreiClass.PickEdrei.split_edreiProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.split_edreiProduct

/-- info: 'EdreiClass.degree_le_degree_hpPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms degree_le_degree_hpPoly

/-- info: 'EdreiClass.exists_bound_pencilSymbol_on_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_bound_pencilSymbol_on_exterior

/-- info: 'EdreiClass.exists_lower_bound_derivative_hpPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_lower_bound_derivative_hpPoly

/-- info: 'EdreiClass.exists_uniform_norm_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_uniform_norm_ge

/-- info: 'EdreiClass.hasModulusGap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasModulusGap_iff

/-- info: 'EdreiClass.existsUnique_packet_of_hasModulusGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_packet_of_hasModulusGap

/-- info: 'EdreiClass.exists_radius_and_hgap_of_hasModulusGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_and_hgap_of_hasModulusGap

/-- info: 'EdreiClass.not_hasModulusGap_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_hasModulusGap_tie

/-- info: 'EdreiClass.eventually_packet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_packet_eq

/-- info: 'EdreiClass.tendsto_vertical_of_packet_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_vertical_of_packet_branches

/-- info: 'EdreiClass.integral_abs_cos_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_abs_cos_two_pi

/-- info: 'EdreiClass.circleAverage_half_abs_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleAverage_half_abs_linear

/-- info: 'Shields.exists_forall_of_isCompact_of_directedOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_forall_of_isCompact_of_directedOn

/-- info: 'Shields.tendstoUniformlyOn_div_of_local_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.tendstoUniformlyOn_div_of_local_geometric

/-- info: 'EdreiClass.exists_rem_tendstoUniformlyOn_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rem_tendstoUniformlyOn_of_local

/-- info: 'Shields.circleIntegral_deform_double_pole_of_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_deform_double_pole_of_quotient

/-- info: 'EdreiClass.norm_outer_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_outer_error_le

/-- info: 'EdreiClass.local_extraction_rank_one_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_extraction_rank_one_double

/-- info: 'EdreiClass.Increment.hasDerivAt_eq_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.hasDerivAt_eq_logDeriv

/-- info: 'EdreiClass.Increment.tendsto_vertical_of_analytic_nonvanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Increment.tendsto_vertical_of_analytic_nonvanishing

/-- info: 'EdreiClass.Increment.plemeljBoundary_of_analytic_nonvanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Increment.plemeljBoundary_of_analytic_nonvanishing

/-- info: 'EdreiClass.PickEdrei.summable_pickTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.summable_pickTerm

/-- info: 'EdreiClass.PickEdrei.edreiRInf_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.edreiRInf_im

/-- info: 'EdreiClass.PickEdrei.edreiRInf_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.edreiRInf_im_nonneg

/-- info: 'EdreiClass.PickEdrei.edreiRInf_im_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.edreiRInf_im_pos

/-- info: 'EdreiClass.PickEdrei.pickTerm_eq_regularized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.pickTerm_eq_regularized

/-- info: 'EdreiClass.PickEdrei.hasSum_regularized_edreiRInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.hasSum_regularized_edreiRInf

/-- info: 'EdreiClass.PickEdrei.exists_affine_entirePart_of_pick_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.exists_affine_entirePart_of_pick_inf

/-- info: 'EdreiClass.PickEdrei.split_edreiRInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.split_edreiRInf

/-- info: 'EdreiClass.PickEdrei.eqOn_of_neg_mul_logDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.eqOn_of_neg_mul_logDeriv_eq

/-- info: 'EdreiClass.PickEdrei.eqOn_edreiProductInf_of_neg_mul_logDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.eqOn_edreiProductInf_of_neg_mul_logDeriv

/-- info: 'EdreiClass.PickEdrei.edreiRInf_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.edreiRInf_conj

/-- info: 'EdreiClass.PickEdrei.eq_edreiRInf_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.eq_edreiRInf_of_pick

/-- info: 'EdreiClass.PickEdrei.exists_eqOn_edreiProductInf_of_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.exists_eqOn_edreiProductInf_of_pick

/-- info: 'EdreiClass.PickEdrei.exists_eqOn_edreiProductInf_of_pick_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.exists_eqOn_edreiProductInf_of_pick_nonvacuous

/-- info: 'EdreiClass.PickEdrei.norm_edreiProductInf_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.norm_edreiProductInf_lt

/-- info: 'EdreiClass.PickEdrei.eq_or_conj_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.eq_or_conj_of_eq

/-- info: 'EdreiClass.PickEdrei.eq_or_conj_of_norm_eq_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.eq_or_conj_of_norm_eq_sharp

/-- info: 'EdreiClass.PickEdrei.hasDerivAt_edreiRInf_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.hasDerivAt_edreiRInf_zero

/-- info: 'EdreiClass.PickEdrei.exists_deriv_edreiRInf_real_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.exists_deriv_edreiRInf_real_pos

/-- info: 'EdreiClass.summable_of_bounded_prod_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_of_bounded_prod_one_add

/-- info: 'EdreiClass.summable_inv_of_bounded_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_inv_of_bounded_prod

/-- info: 'EdreiClass.PickEdrei.neg_mul_logDeriv_zeroFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.neg_mul_logDeriv_zeroFactor

/-- info: 'EdreiClass.PickEdrei.neg_mul_logDeriv_poleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.neg_mul_logDeriv_poleFactor

/-- info: 'EdreiClass.PickEdrei.neg_mul_logDeriv_canonicalProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.neg_mul_logDeriv_canonicalProduct

/-- info: 'EdreiClass.PickEdrei.neg_mul_logDeriv_edreiProductInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.neg_mul_logDeriv_edreiProductInf

/-- info: 'EdreiClass.PickEdrei.im_neg_mul_logDeriv_edreiProductInf_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.im_neg_mul_logDeriv_edreiProductInf_nonneg

/-- info: 'EdreiClass.PickEdrei.edreiProductInf_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.edreiProductInf_conj

/-- info: 'EdreiClass.PickEdrei.edreiProductInf_converse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PickEdrei.edreiProductInf_converse

/-- info: 'EdreiClass.tendstoLocallyUniformlyOn_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoLocallyUniformlyOn_logDeriv

/-- info: 'EdreiClass.logDeriv_tsum_of_tendstoLocallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logDeriv_tsum_of_tendstoLocallyUniformlyOn

end EdreiClass
