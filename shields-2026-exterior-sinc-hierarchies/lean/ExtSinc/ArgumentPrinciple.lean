/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib
import Shields.Analysis.Complex.Rouche

/-!
# The argument principle, analytic factorization, and Rouché

The content of this module now lives in `Shields.Analysis.Complex.Rouche`, shared across the papers
in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.  The blanket `import Mathlib` is
kept so that the module graph is unchanged for consumers that reached Mathlib through it.
-/

namespace ExtSinc

export Shields (FactoredOn FactoredOn.eq_zero_iff analyticAt_dslope analyticOnNhd_iterate_dslope
  argumentPrinciple circleIntegral_eq_of_int_count circleIntegral_logDeriv_eq_of_count
  circleIntegral_logDeriv_eq_of_factoredOn circleIntegral_logDeriv_eq_zero
  circleIntegral_sum_sub_inv continuous_circleIntegral_param_uncurry count_eq_of_continuous
  exists_factoredOn exists_factoredOn_aux exists_factoredOn_sq_sub exists_pow_factor
  factoredOn_sq finite_zeros_of_ne_zero_on_sphere mem_ball_of_eq_zero
  not_eventually_eq_zero_of_ne_zero_on_sphere not_factoredOn_sq_zero prod_range_add_pow rouche
  rouche_integral rouche_of_analytic)

end ExtSinc
