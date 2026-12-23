/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.ArgumentPrinciple.Polynomial

/-!
# The argument principle and Rouché's theorem for polynomials

The content of this module now lives in `Shields.Analysis.Complex.ArgumentPrinciple.Polynomial`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the
re-export, so that every reference in this development resolves exactly as before.
-/

namespace NewtonBoundary

export Shields (circleIntegral_sub_inv_of_lt add_smul_ne_zero_of_norm_lt
  int_eq_of_continuousOn_Icc continuous_int_of_continuous_cast continuous_circleIntegral_param
  circleIntegrable_multiset_sum_sub_inv circleIntegral_multiset_sum_sub_inv rootsIn mem_rootsIn
  rootsIn_eq_filter_mem_ball circleIntegral_logDeriv_polynomial clamp01 clamp01_mem
  continuous_clamp01 clamp01_zero clamp01_one rouchePoly eval_rouchePoly
  derivative_eval_rouchePoly rouchePoly_zero rouchePoly_one card_rootsIn_add_eq
  card_rootsIn_add_eq_natDegree eventually_card_rootsIn_eq)

end NewtonBoundary
