/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.WeierstrassPreparation
import NewtonBoundary.Rouche
import NewtonBoundary.RoucheAnalytic

/-!
# Weierstrass preparation in one variable

The content of this module now lives in `Shields.Analysis.Complex.WeierstrassPreparation`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the
re-export, so that every reference in this development resolves exactly as before.
-/

namespace NewtonBoundary

export Shields (circleIntegrable_pow_div_sub circleIntegral_pow_div_sub_of_mem_ball
  circleIntegral_pow_div_sub_of_lt circleIntegrable_multiset_sum_pow_div_sub
  circleIntegral_multiset_sum_pow_div_sub powerSum powerSum_zero
  circleIntegral_pow_mul_logDeriv_polynomial aeval_psum_eq_powerSum exists_fintype_map_univ
  mul_esymm_eq_sum_powerSum insideFactor monic_insideFactor natDegree_insideFactor
  roots_insideFactor insideFactor_ne_zero insideFactor_dvd coeff_insideFactor
  exists_preparation exists_monic_preparation
  ne_zero_of_ne_zero_on_sphere continuous_powerSum_rootsIn
  continuous_esymm_of_continuous_powerSum continuous_esymm_rootsIn
  continuous_coeff_insideFactor intervalIntegral_swap_of_continuous
  wedgeIntegral_circleIntegral differentiableOn_circleIntegral_param
  differentiableOn_powerSum_rootsIn differentiableOn_esymm_of_differentiableOn_powerSum
  differentiableOn_esymm_rootsIn differentiableOn_coeff_insideFactor eval_multisetProd_X_sub_C
  circleIntegral_pow_mul_logDeriv_of_zeroFactor exists_analytic_preparation
  coeff_eq_esymm_roots_of_monic exists_continuous_analytic_preparation
  exists_differentiableOn_analytic_preparation eq_X_pow_of_monic_of_roots_eq_zero
  coeff_eq_zero_of_monic_of_roots_eq_zero eq_X_pow_of_preparation)

end NewtonBoundary
