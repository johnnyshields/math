/-
# Axiom regression guard

A build-time check that the development stays sorry-free and axiom-clean.  Each
`#guard_msgs in #print axioms …` pins the axiom footprint of a headline result to
Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.  If a
`sorry` or a stray `axiom` ever creeps into a dependency, the reported footprint
changes and `#guard_msgs` turns the mismatch into a build error — so `lake build`
fails rather than silently degrading the "axiom-free" claim.

Because the §3–§7 analytic inputs are bundled as the `SincInputs` hypothesis
(`Bridge`) rather than posited as global axioms, even the `main_*` results report
only the standard three: the analytic dependence is in their *type*, not the
ambient axiom set.
-/
import ExtSinc.Main
import ExtSinc.ScalarRankOne
import ExtSinc.PencilRecurrence
import ExtSinc.Andreief
import ExtSinc.ContourAndreief
import ExtSinc.ContourTail
import ExtSinc.ContourFubini
import ExtSinc.ClusterResidue
import ExtSinc.ResidueDeform
import ExtSinc.RankOneExterior
import ExtSinc.Morse
import ExtSinc.MorseShift
import ExtSinc.Condensation
import ExtSinc.PacketSum
import ExtSinc.Stieltjes
import ExtSinc.ExpVandermonde
import ExtSinc.Bidiagonal
import ExtSinc.ArgumentPrinciple
import ExtSinc.Hurwitz
import ExtSinc.ClusterUniform
import ExtSinc.SincComplex
import ExtSinc.ToeplitzMul
import ExtSinc.GenVandermonde
import ExtSinc.GantmacherKrein
import ExtSinc.StaircaseFactor
import ExtSinc.TotallyNonneg
import ExtSinc.PerronFrobenius
import ExtSinc.FinitePF
import ExtSinc.Sinhc
import ExtSinc.SplitLimit
import ExtSinc.Smoothing
import ExtSinc.MathlibGaps
import ExtSinc.EdgePerturbation
import ExtSinc.TrueProfile
import ExtSinc.BlockPerm
import ExtSinc.JacobiMinor
import ExtSinc.DualJT
import ExtSinc.PencilSpectrum
import ExtSinc.StaircaseLink
import ExtSinc.Parity
import ExtSinc.SturmArray
import ExtSinc.StaircaseSturm
import ExtSinc.SturmEdge
import ExtSinc.ScalarLimit
import ExtSinc.ScalarDilation
import ExtSinc.EdgePacketRatio
import ExtSinc.EdgeProfile
import ExtSinc.PacketSelection
import ExtSinc.VitaliConvergence
import ExtSinc.AnnulusPolar

open ExtSinc

-- §5 `sec:edge`, `thm:double-pole` — the sinc profile and its zero lattice.
/-- info: 'ExtSinc.sinc_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sinc_eq_zero_iff

/-- info: 'ExtSinc.edge_zero_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edge_zero_at

/-- info: 'ExtSinc.edge_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edge_zero_iff

-- §5 `thm:double-pole`, §2 `sec:main` — the edge-scale and shift constants.
/-- info: 'ExtSinc.scaleConst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scaleConst_eq

/-- info: 'ExtSinc.betaWeighted_H_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms betaWeighted_H_one

/-- info: 'ExtSinc.betaStaircase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms betaStaircase_eq

-- §11 `sec:0f1`, `cor:neutral-staircase-global` — the harmonic identity.
/-- info: 'ExtSinc.neutralPFSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neutralPFSum_eq

-- §11 `cor:0f1-hierarchy` — the Bessel constant reductions from the ODE.
/-- info: 'ExtSinc.bessel_f2_of_ODE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bessel_f2_of_ODE

/-- info: 'ExtSinc.bessel_f3_of_ODE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bessel_f3_of_ODE

/-- info: 'ExtSinc.scaleConst_bessel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scaleConst_bessel

/-- info: 'ExtSinc.beta1_bessel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms beta1_bessel

-- §11 `cor:neutral-staircase-global` — the neutral cosine model closed forms.
/-- info: 'ExtSinc.neutralA_sq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neutralA_sq_sub

/-- info: 'ExtSinc.neutral_scaleConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neutral_scaleConst

/-- info: 'ExtSinc.neutral_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neutral_beta

-- Analytic bundle: consistency witness (Bridge).
/-- info: 'ExtSinc.sincInputsWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sincInputsWitness

/-- info: 'ExtSinc.sincInputsWitnessSinhc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sincInputsWitnessSinhc

/-- info: 'ExtSinc.sincInputs_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sincInputs_nonempty

-- The bundle's endpoint-positivity field, derived at an arbitrary bundle.
/-- info: 'ExtSinc.SincInputs.Dpr_pos_of_edge_above_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SincInputs.Dpr_pos_of_edge_above_roots

-- §2 `sec:main`, `thm:main-hierarchy` — the headline results, no custom axioms.
/-- info: 'ExtSinc.main_scale_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_scale_eq

/-- info: 'ExtSinc.main_edge_sinc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_edge_sinc

/-- info: 'ExtSinc.main_edge_zero_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_edge_zero_lattice

/-- info: 'ExtSinc.main_endpoint_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_endpoint_pos

/-- info: 'ExtSinc.main_first_edge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_first_edge_zero

-- The symbol on which every hypothesis of `main_endpoint_pos` holds outright.
/-- info: 'ExtSinc.main_endpoint_pos_oneRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_endpoint_pos_oneRoot

-- The same reduction on a symbol in the paper's class: at `e^t` only the §7 edge
-- confinement is left, the two window hypotheses being theorems.
/--
info: 'ExtSinc.main_endpoint_pos_expSymbol' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms main_endpoint_pos_expSymbol

/--
info: 'ExtSinc.SincInputs.Dpr_pos_of_expSymbol' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SincInputs.Dpr_pos_of_expSymbol

-- §5 `eq:weighted-sinc` at the `main_*` level, on explicit analytic hypotheses
-- rather than a bundle, and the `ε_n = id` instantiation of those hypotheses.
/-- info: 'ExtSinc.main_edge_sinc_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_edge_sinc_of_profile

/-- info: 'ExtSinc.main_edge_sinc_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_edge_sinc_nonvacuous

-- The same limit from a quadratic critical point of `f`, with the Morse coordinate
-- and the `ε_n` presentation both constructed rather than assumed.
/-- info: 'ExtSinc.main_edge_sinc_of_critical_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_edge_sinc_of_critical_point

/-- info: 'ExtSinc.main_edge_sinc_of_critical_point_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_edge_sinc_of_critical_point_nonvacuous

-- §10 `sec:scalar`, `cor:exact-centroid` — the rank-one exact identities.
/-- info: 'ExtSinc.chi_coeff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chi_coeff_two

/-- info: 'ExtSinc.scalarGamma1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalarGamma1_eq

/-- info: 'ExtSinc.exact_centroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_centroid

/-- info: 'ExtSinc.exact_centroid_of_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_centroid_of_chi

/-- info: 'ExtSinc.exists_power_sum_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_power_sum_one

-- §1 `eq:GF-intro`, §3 `sec:toeplitz`, §10 — the pencil coefficient recurrence.
/-- info: 'ExtSinc.pencil_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencil_recurrence

/-- info: 'ExtSinc.pencil_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencil_geometric

/-- info: 'ExtSinc.pencil_recurrence_eq_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencil_recurrence_eq_geometric

/-- info: 'ExtSinc.pencilPoly_leadingCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencilPoly_leadingCoeff

-- §3 `lem:strict-pf`, §6 `eq:andreief-staircase` — Cauchy-Binet and Andreief.
/-- info: 'Shields.det_mul_eq_sum_increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_mul_eq_sum_increasing

/-- info: 'Shields.det_gram_eq_sum_increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_gram_eq_sum_increasing

/-- info: 'Shields.factorial_mul_det_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.factorial_mul_det_gram

-- §5 `thm:double-pole` — the analytic Morse lemma and its two steps.
/-- info: 'Shields.exists_quadratic_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_quadratic_factor

/-- info: 'Shields.exists_morse_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_morse_square

/-- info: 'Shields.exists_morse_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_morse_inverse

-- §3 `eq:Toda` — Desnanot-Jacobi condensation and the rank-two staircase minor.
/-- info: 'ExtSinc.det_condensation_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_condensation_three

/-- info: 'ExtSinc.staircaseMinor_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_two

/-- info: 'ExtSinc.toda_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toda_rank_one

-- §6 `eq:packet-omit-one` — the one-packet divided difference.
/-- info: 'ExtSinc.packet_omit_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packet_omit_one

/-- info: 'ExtSinc.packet_omit_one_eq_dslope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packet_omit_one_eq_dslope

-- §8 `eq:staircase-Stieltjes` — the empirical transform as a log-derivative.
/-- info: 'ExtSinc.logDeriv_prod_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logDeriv_prod_sub

/-- info: 'ExtSinc.neg_logDeriv_prod_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_logDeriv_prod_sub

-- §3 `eq:exp-vandermonde` — the exponential Toeplitz determinant, small cases.
/-- info: 'Shields.expVandermonde_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.expVandermonde_two

/-- info: 'Shields.expCoeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.expCoeff_pos

-- §3 `lem:strict-pf` — total nonnegativity of a single root factor.
/-- info: 'Shields.det_rootFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_rootFactor

/-- info: 'Shields.rootFactor_two_minor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.rootFactor_two_minor_nonneg

-- §3 `lem:strict-pf` — Toeplitz of a product is the product of Toeplitz matrices.
/-- info: 'Shields.toeplitzLower_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.toeplitzLower_mul

/-- info: 'Shields.toeplitzLower_rootFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.toeplitzLower_rootFactor

-- §3 `lem:strict-pf` — the finite-ASWE factorization and Cauchy-Binet closure.
/-- info: 'Shields.toeplitzLower_rootProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.toeplitzLower_rootProd

/-- info: 'Shields.MinorsNonneg.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.MinorsNonneg.mul

-- §3 — the finite-ASWE base case.
/-- info: 'Shields.minorsNonneg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.minorsNonneg_one

-- §3 `lem:strict-pf` — the finite Aissen-Schoenberg-Whitney-Edrei statement.
/-- info: 'Shields.rootFactor_minor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.rootFactor_minor_nonneg

/-- info: 'Shields.minorsNonneg_rootProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.minorsNonneg_rootProd

-- §3 `eq:exp-vandermonde` — the Vandermonde value at consecutive nodes.
/-- info: 'Shields.prod_gaps_eq_prod_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.prod_gaps_eq_prod_factorial

-- §3 `eq:Toda` at k = 2, via the 3x3 condensation.
/-- info: 'ExtSinc.staircaseMinor_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_three

/-- info: 'ExtSinc.toda_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toda_rank_two

-- §6 `lem:packet-regularization` — the packet pair from the Morse coordinate.
/-- info: 'ExtSinc.exists_packet_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_packet_pair

-- §3 `eq:exp-vandermonde` — the general-case steps.
/-- info: 'Shields.det_monic_eval_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_monic_eval_eq_pow

-- §3 `eq:exp-vandermonde` at general n.
/-- info: 'Shields.expVandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.expVandermonde

/-- info: 'Shields.det_descFactorial_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_descFactorial_matrix

-- §3 — the auxiliary construction toward Jacobi's 2x2 minor identity.
/-- info: 'Shields.mul_auxN_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mul_auxN_apply

-- §3 — the first determinant reduction of Jacobi's construction.
/-- info: 'Shields.det_of_basis_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_of_basis_column

/-- info: 'Shields.det_mul_auxN_eq_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_mul_auxN_eq_interior

-- §3 — general Desnanot-Jacobi condensation.
/-- info: 'Shields.det_auxN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_auxN

/-- info: 'Shields.desnanot_jacobi_adjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.desnanot_jacobi_adjugate

/-- info: 'Shields.desnanot_jacobi_adjugate_mul_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.desnanot_jacobi_adjugate_mul_det

-- §4 — the argument principle, the primitive Rouche is built on.
/-- info: 'Shields.circleIntegral_sum_sub_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_sum_sub_inv

/-- info: 'Shields.circleIntegral_logDeriv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_logDeriv_eq_zero

/-- info: 'Shields.argumentPrinciple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.argumentPrinciple

-- §4 — the factored presentation the argument principle consumes, for every
-- function analytic on the closed disk and nonvanishing on its circle.
/-- info: 'Shields.exists_pow_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_pow_factor

/-- info: 'Shields.finite_zeros_of_ne_zero_on_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.finite_zeros_of_ne_zero_on_sphere

/-- info: 'Shields.exists_factoredOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_factoredOn

/-- info: 'Shields.circleIntegral_logDeriv_eq_of_factoredOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_logDeriv_eq_of_factoredOn

-- §4 — the four steps of the deformation argument.
/-- info: 'Shields.add_smul_ne_zero_of_norm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.add_smul_ne_zero_of_norm_lt

/-- info: 'Shields.count_eq_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.count_eq_of_continuous

/-- info: 'Shields.continuous_circleIntegral_param_uncurry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.continuous_circleIntegral_param_uncurry

-- §4 — Rouche's theorem: equality of zero counts under `‖g‖ < ‖f‖`.
/-- info: 'Shields.rouche_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.rouche_integral

/-- info: 'Shields.rouche' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.rouche

/-- info: 'Shields.rouche_of_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.rouche_of_analytic

-- §4 — the worked instance: the count is the number of zeros with multiplicity.
/-- info: 'Shields.not_factoredOn_sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.not_factoredOn_sq_zero

/-- info: 'Shields.exists_factoredOn_sq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_factoredOn_sq_sub

-- §3 `prop:degree-parity` — the factorization `D_{n,k} = p^k P_{n,k}`.
/-- info: 'ExtSinc.coeff_pencilInv_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_pencilInv_eq_mul

/-- info: 'ExtSinc.staircaseMinor_eq_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_eq_pow_mul

/-- info: 'ExtSinc.pencilInv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencilInv_map

/-- info: 'ExtSinc.staircasePoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_eval

/-- info: 'ExtSinc.staircasePoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_eq

/-- info: 'ExtSinc.staircaseMinor_eq_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_eq_eval


-- §7 `cor:staircase-critical-positive` — positivity above the largest root.
/-- info: 'ExtSinc.eval_pos_of_roots_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_pos_of_roots_lt

/-- info: 'ExtSinc.staircaseMinor_pos_of_roots_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_pos_of_roots_lt


-- §1 `eq:product-intro` — the finite Pólya-frequency class, and its refutation.
/-- info: 'ExtSinc.IsFinitePF.d_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsFinitePF.d_zero

/-- info: 'ExtSinc.IsFinitePF.d_one_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsFinitePF.d_one_nonneg

/-- info: 'ExtSinc.isFinitePF_doubleZeroSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isFinitePF_doubleZeroSymbol

/-- info: 'ExtSinc.Fex_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fex_four

/-- info: 'ExtSinc.not_staircase_pos_of_isFinitePF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_staircase_pos_of_isFinitePF


-- §5 `lem:weighted-divdiff` — the hyperbolic cardinal sine.
/-- info: 'ExtSinc.sinhc_mul_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sinhc_mul_I

/-- info: 'ExtSinc.continuous_sinhc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuous_sinhc


-- §5 `lem:weighted-divdiff` — the exponential divided difference.
/-- info: 'ExtSinc.oddPart_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oddPart_exp

/-- info: 'ExtSinc.weightedQuot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weightedQuot_eq

/-- info: 'ExtSinc.weightedQuot_div_crit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weightedQuot_div_crit


-- §5 `eq:weighted-sinc` — the chart, its inversion, and the sinc limit.
/-- info: 'ExtSinc.paramChartIm_edgeHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paramChartIm_edgeHeight

/-- info: 'ExtSinc.tendsto_lam_div_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_lam_div_sq

/-- info: 'ExtSinc.tendsto_edgeHeight_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_edgeHeight_scaled

/-- info: 'ExtSinc.tendsto_sinhc_edgeHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_sinhc_edgeHeight

/-- info: 'ExtSinc.tendsto_edgeRatio_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_edgeRatio_exact

/-- info: 'ExtSinc.tendsto_edgeRatioExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_edgeRatioExp

-- §7 `cor:staircase-critical-positive` — positivity without real-rootedness.
/-- info: 'ExtSinc.eval_pos_of_no_root_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_pos_of_no_root_ge

/-- info: 'ExtSinc.staircaseMinor_pos_of_no_root_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_pos_of_no_root_ge


-- §3 `prop:degree-parity` — spectra of totally nonnegative matrices.
/-- info: 'Shields.principal_det_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.principal_det_nonneg

/-- info: 'Shields.princPoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.princPoly_eval

/-- info: 'Shields.princPoly_coeff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.princPoly_coeff_nonneg

/-- info: 'Shields.princPoly_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.princPoly_coeff_zero

/-- info: 'Shields.one_le_det_one_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.one_le_det_one_add_smul

/-- info: 'Shields.det_smul_one_add_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_smul_one_add_pos

/-- info: 'Shields.charpoly_roots_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_roots_nonneg

/-- info: 'Shields.compound_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.compound_mul

/-- info: 'Shields.compound_entry_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.compound_entry_nonneg

/-- info: 'Shields.charpoly_roots_card_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_roots_card_two

-- §3 `prop:degree-parity` — Perron–Frobenius, built from Collatz–Wielandt.
/-- info: 'Shields.isClosed_cwPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.isClosed_cwPairs

/-- info: 'Shields.isCompact_cwPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.isCompact_cwPairs

/-- info: 'Shields.isCompact_cwSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.isCompact_cwSet

/-- info: 'Shields.cw_le_entrySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.cw_le_entrySum

/-- info: 'Shields.mulVec_pos_of_stdSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mulVec_pos_of_stdSimplex

/-- info: 'Shields.exists_perron_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_perron_eigenvector

/-- info: 'Shields.increasingSelections_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.increasingSelections_nonempty

/-- info: 'Shields.exists_perron_compound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_perron_compound

/-- info: 'Shields.mulVec_pos_of_nonneg_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mulVec_pos_of_nonneg_ne_zero

/-- info: 'Shields.le_perronRoot_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.le_perronRoot_of_le

/-- info: 'Shields.norm_le_perronRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.norm_le_perronRoot

/-- info: 'Shields.perron_eigenvector_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.perron_eigenvector_unique

/-- info: 'Shields.mulVec_eq_perronRoot_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.mulVec_eq_perronRoot_smul

/-- info: 'Shields.norm_smul_eq_of_norm_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.norm_smul_eq_of_norm_sum_eq

/-- info: 'Shields.eq_perronRoot_of_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eq_perronRoot_of_norm_eq

/-- info: 'Shields.det_submatrix_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_submatrix_eq_zero_of_lt

/-- info: 'Shields.det_submatrix_diag_of_upperTriangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_submatrix_diag_of_upperTriangular

/-- info: 'Shields.compound_upperTriangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.compound_upperTriangular

/-- info: 'Shields.compound_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.compound_diag

/-- info: 'Shields.det_eq_prod_diag_of_selection_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_eq_prod_diag_of_selection_triangular

/-- info: 'Shields.charpoly_of_selection_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_of_selection_triangular

/-- info: 'Shields.charpoly_compound_of_upperTriangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_compound_of_upperTriangular

/-- info: 'Shields.det_submatrix_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_submatrix_one

/-- info: 'Shields.compound_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.compound_one

/-- info: 'Shields.charpoly_compound_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_compound_conj

/-- info: 'Shields.charpoly_compound_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_compound_complex

-- §3, toward Whitney: the Chebyshev half of generalized Vandermonde.
/-- info: 'Shields.signVariations_lt_card_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.signVariations_lt_card_support

/-- info: 'Shields.expPoly_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.expPoly_coeff

/-- info: 'Shields.expPoly_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.expPoly_support

/-- info: 'Shields.expPoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.expPoly_eval

/-- info: 'Shields.det_genVandermonde_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_genVandermonde_ne_zero

/-- info: 'Shields.convex_incCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.convex_incCone

/-- info: 'Shields.continuous_det_genVandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.continuous_det_genVandermonde

/-- info: 'Shields.det_genVandermonde_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_genVandermonde_pos_iff

/-- info: 'Shields.det_genVandermonde_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_genVandermonde_pos

/-- info: 'Shields.submatrix_genVandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.submatrix_genVandermonde

/-- info: 'Shields.minorsPos_genVandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.minorsPos_genVandermonde

/-- info: 'Shields.minorsNonneg_genVandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.minorsNonneg_genVandermonde

/-- info: 'Shields.genVandermonde_perron_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.genVandermonde_perron_nonvacuous

-- §3, toward Gantmacher-Krein: Perron root to eigenvalues.
/-- info: 'Shields.charpoly_eval_eq_zero_of_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_eval_eq_zero_of_mulVec

/-- info: 'Shields.charpoly_eval_perronRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_eval_perronRoot

/-- info: 'Shields.compound_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.compound_map

/-- info: 'Shields.charpoly_eq_prod_diag_of_upperTriangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_eq_prod_diag_of_upperTriangular
/-- info: 'Shields.perronRoot_compound_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.perronRoot_compound_eq_prod


-- §3, reality of totally nonnegative spectra: the limiting step.
/-- info: 'Shields.coeffContinuous_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.coeffContinuous_charpoly

/-- info: 'Shields.card_roots_of_tendsto_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.card_roots_of_tendsto_coeff

-- §3, reality of totally nonnegative spectra: the Gaussian smoothing kernel.
/-- info: 'Shields.minorsPos_gaussKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.minorsPos_gaussKernel

/-- info: 'Shields.tendsto_gaussKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.tendsto_gaussKernel

/-- info: 'Shields.compound_smoothed_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.compound_smoothed_pos

-- §3, reality of totally nonnegative spectra: the ordering argument.

/-- info: 'Shields.prod_le_prod_topSel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.prod_le_prod_topSel

/-- info: 'Shields.exists_charpoly_eq_prod_of_compound_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_charpoly_eq_prod_of_compound_pos

-- §3 `prop:degree-parity`: Gantmacher-Krein reality, and the full Pinkus Cor. 5.5.
/-- info: 'Shields.charpoly_roots_card_of_minorsNonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.charpoly_roots_card_of_minorsNonneg

/-- info: 'ExtSinc.MathlibGaps.eigenvalues_real_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExtSinc.MathlibGaps.eigenvalues_real_nonneg

/-- info: 'Shields.genVandermonde_charpoly_roots_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.genVandermonde_charpoly_roots_card

-- §6 `eq:andreief-staircase`: the staircase minor as a `k`-fold contour integral.
/-- info: 'Shields.det_staircase_eq_circleIntegralPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.det_staircase_eq_circleIntegralPow

/-- info: 'Shields.circleIntegralPow_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegralPow_prod

-- §6, peeling one of the `k` contours: Fubini for the polycircle.
/-- info: 'ExtSinc.circleIntegralPow_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegralPow_succ

-- §6, the `k`-fold residue decomposition: `Δ(t)^2` expanded, and the term in
-- which every slot takes a residue.
/-- info: 'ExtSinc.circleIntegralPow_vandermondeSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegralPow_vandermondeSq

/-- info: 'ExtSinc.permPairSum_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permPairSum_residue

/-- info: 'ExtSinc.circleIntegral_zpow_deform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_zpow_deform

/-- info: 'ExtSinc.circleIntegralPow_cluster_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegralPow_cluster_split

/-- info: 'ExtSinc.det_staircase_cluster_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_cluster_split

/-- info: 'ExtSinc.norm_permPairSum_outer_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_permPairSum_outer_sum_le

/-- info: 'ExtSinc.cluster_split_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cluster_split_rankOne

-- §6 `eq:exterior-amplitude`: the residues of the pencil symbol, and the leading
-- term in the paper's own form.
/-- info: 'ExtSinc.tendsto_sub_mul_pencilSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_sub_mul_pencilSymbol

/-- info: 'ExtSinc.det_staircase_cluster_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_cluster_amplitude

-- §6, the tail's constants: the exponent window, the two slot bounds, and the
-- geometric ratio between them.
/-- info: 'ExtSinc.zpow_le_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zpow_le_window

/-- info: 'ExtSinc.norm_cluster_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_cluster_tail_le

/-- info: 'ExtSinc.norm_cluster_tail_geom_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_cluster_tail_geom_of_order

-- §6, the pole-resolved form: the mixed point set `Δ(S ∪ {u})²`, the collision
-- cancellation it restores, and the comparison at each variable's own pole.
/-- info: 'ExtSinc.permPairSum_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permPairSum_atoms

/-- info: 'ExtSinc.tail_term_eq_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tail_term_eq_mixed

/-- info: 'ExtSinc.vandermondeProd_mixPoint_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vandermondeProd_mixPoint_eq_zero

/-- info: 'ExtSinc.prod_norm_mixPoint_zpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_norm_mixPoint_zpow_le

/-- info: 'ExtSinc.norm_mixed_term_le_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_mixed_term_le_order

-- §6 `eq:exterior-determinant-asymptotic` at the `z` where the data is given.
/-- info: 'Shields.sum_card_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sum_card_Ioi

/-- info: 'ExtSinc.norm_tail_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_tail_sum_le

/-- info: 'ExtSinc.relative_error_le_geom_fixed_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relative_error_le_geom_fixed_z

/-- info: 'ExtSinc.relative_error_amplitude_le_geom_fixed_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relative_error_amplitude_le_geom_fixed_z

/-- info: 'Shields.sign_finRevPerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.sign_finRevPerm

-- §6, the contour deformation past the selected cluster.
/-- info: 'Shields.circleIntegral_deform_simple_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_deform_simple_poles

-- §6, the geometric tail left on the outer contour.
/-- info: 'Shields.norm_circleIntegralPow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.norm_circleIntegralPow_le

/-- info: 'Shields.tendsto_circleIntegralPow_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.tendsto_circleIntegralPow_outer

-- §3, the sign of a block-monotone permutation: Jacobi's checkerboard.
/-- info: 'Shields.BlockMono.sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.BlockMono.sign

/-- info: 'Shields.exists_blockMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_blockMono

-- §3, proof of `prop:degree-parity` — Jacobi's complementary-minor identity and
-- the total nonnegativity of the sign-conjugated inverse.
/-- info: 'Shields.jacobi_minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.jacobi_minor

/-- info: 'Shields.minorsNonneg_sigmaConj_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.minorsNonneg_sigmaConj_inv

-- §3 `eq:dual-JT` and `eq:pencil-general`.
/-- info: 'ExtSinc.staircaseMinor_mul_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_mul_sign

/-- info: 'ExtSinc.staircaseMinor_eq_det_pencilWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_eq_det_pencilWindow

-- §3 `prop:degree-parity` — real-rootedness, confinement, leading coefficient.
/-- info: 'ExtSinc.staircasePoly_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_eq_prod

/-- info: 'ExtSinc.card_roots_staircaseReduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_roots_staircaseReduced

/-- info: 'ExtSinc.roots_staircaseReduced_mem_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms roots_staircaseReduced_mem_Ico

/-- info: 'ExtSinc.leadingCoeff_staircaseReduced_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leadingCoeff_staircaseReduced_pos

/-- info: 'ExtSinc.staircaseMinor_pos_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseMinor_pos_of_one_le

-- §7 `cor:staircase-critical-positive`, reduced to the edge location alone.
/-- info: 'ExtSinc.Dpr_pos_of_edge_above_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dpr_pos_of_edge_above_roots

-- The same shape with no edge hypothesis, on the ray `p_r ≥ 1`.
/-- info: 'ExtSinc.Dpr_pos_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dpr_pos_of_one_le

/-- info: 'ExtSinc.minorsNonneg_symbolWindow_rootProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minorsNonneg_symbolWindow_rootProd

-- §6 `eq:exterior-determinant-asymptotic` at rank one, assembled end to end.
/-- info: 'ExtSinc.rankOne_residue_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rankOne_residue_bound

/-- info: 'ExtSinc.rankOne_relative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rankOne_relative_bound

-- §3 `eq:Pk-endpoints`, and the smallest symbol on which the whole scope holds.
/-- info: 'ExtSinc.det_symbolWindow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_symbolWindow_eq

/-- info: 'ExtSinc.oneRoot_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oneRoot_splits

/-- info: 'ExtSinc.oneRoot_roots_mem_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oneRoot_roots_mem_Ico

/-- info: 'ExtSinc.oneRoot_leadingCoeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oneRoot_leadingCoeff_pos

-- §3 `prop:degree-parity` computed on that symbol, and §7 `thm:hierarchy`'s edge
-- separation as a consequence: `P_{n,1} = y^n X^{n-1}`, so every zero is at `0`.
/-- info: 'ExtSinc.staircaseReduced_oneRootSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseReduced_oneRootSymbol

/-- info: 'ExtSinc.oneRoot_roots_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oneRoot_roots_lt

-- §6, the regular part built from punctured regularity plus simple poles.
/-- info: 'Shields.differentiableOn_update_sub_principalPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.differentiableOn_update_sub_principalPart

/-- info: 'Shields.differentiableAt_regularPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.differentiableAt_regularPart

/-- info: 'Shields.circleIntegral_deform_of_simplePoles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_deform_of_simplePoles

-- §5 `eq:weighted-sinc`, §7 `thm:hierarchy` — the Cauchy-estimate perturbation.
/-- info: 'ExtSinc.norm_deriv_le_of_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_deriv_le_of_closedBall

/-- info: 'ExtSinc.oddQuot_ratio_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oddQuot_ratio_eq

/-- info: 'ExtSinc.tendsto_perturbedEdgeRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_perturbedEdgeRatio

/-- info: 'ExtSinc.tendsto_perturbedEdgeRatio_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_perturbedEdgeRatio_id

-- §5 `lem:weighted-divdiff` — the same perturbation supplied for the paper's own
-- profile `Φ_n(w) = ψ'(w)ψ(w)^{-N_n}H(ψ(w),p(w))`, so `eq:weighted-sinc` holds
-- for the real object rather than for a hypothesized presentation of one.
/-- info: 'ExtSinc.exists_profileEps_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_profileEps_bound

/-- info: 'ExtSinc.tendsto_trueProfileEdgeRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_trueProfileEdgeRatio

/-- info: 'ExtSinc.tendsto_morseProfileEdgeRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_morseProfileEdgeRatio

/-- info: 'ExtSinc.tendsto_trueProfileEdgeRatio_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_trueProfileEdgeRatio_linear

/-- info: 'ExtSinc.hasDerivAt_trueProfile_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_trueProfile_zero

/-- info: 'ExtSinc.oddQuot_trueProfile_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oddQuot_trueProfile_zero

-- §5 `eq:weighted-beta` — the two forms of the phase shift agree, through
-- `ψ''(0) = −f'''(τ)/(3f''(τ))` on the Morse coordinate.
/-- info: 'ExtSinc.morse_deriv3_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms morse_deriv3_relation

/-- info: 'ExtSinc.betaWeighted_eq_of_morse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms betaWeighted_eq_of_morse

-- §3 `lem:jt-toda`, `eq:Toda` — the Toda identity at every rank, over any commutative
-- ring, and the corner-minor condensation it runs on.
/-- info: 'ExtSinc.desnanot_jacobi_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms desnanot_jacobi_submatrix

/-- info: 'ExtSinc.toda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toda

-- §3 `prop:degree-parity` — the degree bound, the exact odd-rank degree, the endpoint
-- value at `p = 0`, and the even-rank positivity on `(0,1)`.
/-- info: 'ExtSinc.natDegree_staircaseReduced_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms natDegree_staircaseReduced_le

/-- info: 'ExtSinc.natDegree_staircaseReduced_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms natDegree_staircaseReduced_odd

/-- info: 'ExtSinc.staircaseReduced_eval_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircaseReduced_eval_zero

/-- info: 'ExtSinc.degree_parity_new_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms degree_parity_new_even

-- §3 `thm:odd-staircase` — the abstract strict Sturm array, and its instantiation at the
-- staircase minor itself.
/-- info: 'Shields.exists_isSturmRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_isSturmRoots

/-- info: 'Shields.exists_strict_interlacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_strict_interlacing

/-- info: 'ExtSinc.isStaircaseArray_of_staircase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isStaircaseArray_of_staircase

/-- info: 'ExtSinc.odd_staircase_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms odd_staircase_roots

/-- info: 'ExtSinc.odd_staircase_interlacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms odd_staircase_interlacing

-- §7 `cor:staircase-critical-positive` — the edge confinement and the endpoint positivity
-- are the same statement on a strict Sturm array.
/-- info: 'ExtSinc.SturmArray.roots_lt_of_eval_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SturmArray.roots_lt_of_eval_pos

/-- info: 'ExtSinc.staircase_edge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircase_edge_iff

-- §7 `thm:hierarchy` — the zero localization of `eq:staircase-shifted-edge`: Hurwitz on the
-- lattice disks, uniform zero-freeness on the compact complement, and the Rouche corollary
-- both rest on.
/-- info: 'Shields.factoredOn_of_norm_sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.factoredOn_of_norm_sub_lt

/-- info: 'Shields.eventually_factoredOn_of_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eventually_factoredOn_of_tendstoUniformlyOn

/-- info: 'Shields.eventually_existsUnique_zero_of_simple_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eventually_existsUnique_zero_of_simple_zero

/-- info: 'Shields.eventually_zero_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eventually_zero_count

/-- info: 'Shields.eventually_existsUnique_zero_natCast_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eventually_existsUnique_zero_natCast_shift

-- §6 `thm:exterior-cluster` (i) — the root count of `h(t) = w` is locally constant in `w`,
-- which is the Rouche input to the continuity of the ordered moduli.
/-- info: 'Shields.eventually_factoredOn_sub_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eventually_factoredOn_sub_const

-- §6 `thm:exterior-cluster` (iii) — the uniformity clause of
-- `eq:exterior-determinant-asymptotic`: one constant and one rate `q_K < 1` for a whole
-- compact set, given the common annulus.
/-- info: 'ExtSinc.relative_error_le_geom_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relative_error_le_geom_uniform

/-- info: 'ExtSinc.exists_uniform_cluster_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_uniform_cluster_radius

/-- info: 'ExtSinc.relative_error_le_geom_uniform_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relative_error_le_geom_uniform_singleton

-- §7 `thm:hierarchy` — the limiting profile of `eq:staircase-sinc` itself: entire, with
-- simple zeros on the lattice, and the two halves of the paper's zero count over it.
/-- info: 'Shields.deriv_csinc_intCast_mul_pi_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.deriv_csinc_intCast_mul_pi_ne_zero

/-- info: 'ExtSinc.eventually_existsUnique_zero_csinc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_existsUnique_zero_csinc

/-- info: 'ExtSinc.eventually_zero_count_csinc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_zero_count_csinc

/-- info: 'ExtSinc.existsUnique_zero_csinc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_zero_csinc

-- §8 at rank one, and §10 `cor:scalar-rigidity` — the limit measure over the exact power sums,
-- the identification of `Ξ` from its log-moment series, and the dilation equivalence.
/-- info: 'ExtSinc.SturmArray.exists_scalarLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SturmArray.exists_scalarLimit

/-- info: 'ExtSinc.eq_xiTransform_of_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_xiTransform_of_hasSum

/-- info: 'ExtSinc.ScalarDilation.moment_eq_iff_exists_dilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScalarDilation.moment_eq_iff_exists_dilation

-- §7 `thm:hierarchy` — `eq:staircase-sinc` from the edge packet, and the phase count in the
-- parameter rather than in the profile's own variable.
/-- info: 'ExtSinc.tendsto_edgePacketRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_edgePacketRatio

/-- info: 'ExtSinc.eventually_zero_count_edgeProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_zero_count_edgeProfile

-- §6 `thm:exterior-cluster` (iii) — the packet's residue selection, with no distinctness.
/-- info: 'ExtSinc.packetSelection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packetSelection

-- §7 `thm:hierarchy` — Vitali, and the phase count assembled over a pointwise limit and a bound.
/-- info: 'Shields.tendstoUniformlyOn_of_bddOn_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.tendstoUniformlyOn_of_bddOn_of_tendsto

/-- info: 'ExtSinc.eventually_zero_count_edgeProfile_of_bddOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_zero_count_edgeProfile_of_bddOn

-- The polar Laplacian, Green's identity on an annulus and the delta at the pole of the
-- logarithmic kernel, now shared.
/-- info: 'Shields.polar_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.polar_laplacian

/-- info: 'Shields.green_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.green_annulus

/-- info: 'Shields.green_annulus_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.green_annulus_log

/-- info: 'Shields.riesz_delta_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.riesz_delta_polar

/-- info: 'Shields.integral_annulus_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.integral_annulus_polar

/-- info: 'Shields.riesz_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.riesz_delta
