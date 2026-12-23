/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.ArgumentPrinciple.Weighted
import NewtonBoundary.RoucheAnalytic

/-!
# Analytic packets: power sums, symmetric functions, and preparation

The content of this module now lives in `Shields.Analysis.Complex.ArgumentPrinciple.Weighted`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the
re-export, so that every reference in this development resolves exactly as before.

What it supplies, and what `RoucheAnalytic` and `Weierstrass` do not, is a **weighted** argument
principle with an arbitrary analytic weight, together with the Newton-identity machinery in the
tuple-indexed form `Fin k → ℂ` with convergence along a filter.  `SymmetricBounds` consumes the
weight `s^m`, which turns the contour integral into the `m`-th power sum of the enclosed zeros.
-/

namespace NewtonBoundary

export Shields (differentiable_iteratedDeriv eventually_half_le_norm tendstoUniformlyOn_div
  PacketFactor PacketFactor.differentiable PacketFactor.differentiable_deriv_cofactor
  PacketFactor.sub_root_ne_zero PacketFactor.ne_zero_of_norm_eq PacketFactor.logDeriv_eq
  PacketFactor.weighted_argumentPrinciple PacketFactor.circleIntegral_logDeriv
  PacketFactor.circleIntegral_pow_logDeriv norm_two_pi_I card_eq_of_norm_circleIntegral_sub_lt
  tendstoUniformlyOn_pow_mul tendstoUniformlyOn_logDeriv eventually_card_eq esymmC esymmC_zero
  eval_psum mul_esymmC_eq_sum tendsto_esymmC_of_tendsto_psum packetPoly packetPoly_monic
  packetPoly_natDegree packetPoly_coeff packetPoly_coeff_of_lt
  neg_one_pow_mul_packetPoly_coeff_zero tendsto_psum_root tendsto_packetPoly_coeff
  tendsto_root_prod zeroFactor_map_univ eval_packetPoly roots_packetPoly
  PacketFactor.zeroCount_eq PacketFactor.circleIntegral_logDeriv_via_zeroCount AnalyticPacket
  PacketFactor.toAnalyticPacket AnalyticPacket.rootMultiset AnalyticPacket.card_rootMultiset
  AnalyticPacket.rootMultiset_mem_ball AnalyticPacket.eq_zeroFactor_mul
  AnalyticPacket.analyticOnNhd AnalyticPacket.sub_root_ne_zero
  AnalyticPacket.ne_zero_of_norm_eq AnalyticPacket.logDeriv_eq
  AnalyticPacket.weighted_argumentPrinciple AnalyticPacket.circleIntegral_logDeriv
  AnalyticPacket.circleIntegral_pow_logDeriv AnalyticPacket.zeroCount_eq
  exists_fin_card_map_univ exists_analyticPacket exists_monic_analytic_preparation_packet
  analyticOrderNatAt_eq_count rootMultiplicity_packetPoly_eq_analyticOrderNatAt
  AnalyticPacket.eventually_card_eq)

end NewtonBoundary
